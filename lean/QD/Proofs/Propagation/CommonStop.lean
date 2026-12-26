module

public import QD.Proofs.Propagation.State

/-!
# Proposition 11.1: the regularized input and the common stop

Source: (the common stop `σ`) The Brownian family is
replaced by the regularized family `W' = 1_{Nᶜ} W` (continuous paths for every `ω`, Brownian for `ℱ₂ = (ℱᴺ)₊`, equal to `W` off
the null set `N`), and the input by `H''_t = H'_{s_J} + ∑_ι V_ι (W'_ι(t) - W'_ι(s_J))`, a Brownian interval for `ℱ₂` equal to `H'`
on `[s_J, s_fin]` off `N`, continuous for every `ω`. The common stop is the exit time of the state `(t, H''_t, H''_{s_J})` from a
closed set `F`, replaced by `s_J` on `K = {state at s_J ∉ F} ∪ N` (known at `s_J` in `ℱ₂`): an `ℱ₂`-stopping time in
`[s_J, s_fin]`, and off `K` the state is in `F` up to and including the stop.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The regularized input: the start value continued by the Brownian formula with the family `W'` at every time. -/
noncomputable def regInput (S : Matrix Λ Λ ℝ) (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sJ : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  H' sJ ω + ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sJ ω : ℝ) : ℂ) • direction S ι

lemma regInput_start (S : Matrix Λ Λ ℝ) (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sJ : ℝ≥0) : regInput S W' H' sJ sJ = H' sJ := by
  funext ω
  simp [regInput]

lemma measurable_regInput {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ : ℝ≥0} (hH₀ : Measurable[ℱ sJ] (H' sJ))
    (hW : ∀ i t, Measurable[ℱ t] (W' i t)) {t : ℝ≥0} (ht : sJ ≤ t) : Measurable[ℱ t] (regInput S W' H' sJ t) := by
  have h0 : Measurable[ℱ t] (H' sJ) := hH₀.mono (ℱ.mono ht) le_rfl
  refine @Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ t) _ fun a b => ?_
  have e : (fun ω => regInput S W' H' sJ t ω a b) = fun ω => H' sJ ω a b +
      ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sJ ω : ℝ) : ℂ) * direction S ι a b :=
    funext fun ω => by simp only [regInput, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  refine (@Measurable.eval_matrix _ _ ℂ _ Ω (ℱ t) a b _ h0).add (Finset.measurable_sum _ fun ι _ => ?_)
  have hw : Measurable[ℱ t] fun ω => W' ι.toLattice t ω - W' ι.toLattice sJ ω :=
    (hW _ t).sub ((hW _ sJ).mono (ℱ.mono ht) le_rfl)
  exact (Complex.measurable_ofReal.comp hw).mul_const _

lemma continuous_regInput {S : Matrix Λ Λ ℝ} {W' : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ : ℝ≥0} {ω : Ω} (hW : ∀ i, Continuous fun t => W' i t ω) :
    Continuous fun t => regInput S W' H' sJ t ω := by
  refine continuous_const.add (continuous_finsetSum _ fun ι _ => ?_)
  exact (Complex.continuous_ofReal.comp ((hW _).sub continuous_const)).smul continuous_const

/-- The state space is a Borel space (stated for a general finite index: the instance search fails at `Λ × Fin M`). -/
lemma borelSpace_state {ι : Type} [Fintype ι] : BorelSpace (State ι) := inferInstance

/-- **The regularized family, the regularized input and the common stop.** -/
theorem exists_commonStop (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hex : QD.ExitStopping.Stmt) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) {S : Matrix Λ Λ ℝ} {sJ sF : ℝ≥0} (hs : sJ ≤ sF)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsBrownianInterval ℱ S W H' sJ sF)
    {F : Set (State (Λ × Fin M))} (hF : IsClosed F) :
    ∃ (N : Set Ω) (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0),
      MeasurableSet N ∧ P N = 0 ∧ IsBrownianFamily P (filt₂ P ℱ) W' ∧ (∀ ω, ω ∉ N → ∀ i t, W' i t ω = W i t ω) ∧
      IsBrownianInterval (filt₂ P ℱ) S W' (regInput S W' H' sJ) sJ sF ∧
      (∀ ω, ω ∉ N → ∀ t, sJ ≤ t → t ≤ sF → regInput S W' H' sJ t ω = H' t ω) ∧
      (∀ ω, Continuous fun t => regInput S W' H' sJ t ω) ∧
      IsStoppingTime (filt₂ P ℱ) (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) ∧
      (∀ ω, (ω ∈ N ∨ state sJ (regInput S W' H' sJ) sJ ω ∉ F) → σ ω = sJ) ∧
      (∀ ω, ω ∉ N → state sJ (regInput S W' H' sJ) sJ ω ∈ F →
        σ ω = exitNN sJ sF (stateFrom sJ (regInput S W' H' sJ)) F ω) ∧
      (∀ ω, state sJ (regInput S W' H' sJ) sJ ω ∈ F → ∀ t, sJ ≤ t → t ≤ σ ω →
        state sJ (regInput S W' H' sJ) t ω ∈ F) := by
  classical
  obtain ⟨N, hNm, hN0, hW₂, hWc, hoff⟩ := exists_regular haug hrc hW
  set W' : LatticeDirection M → ℝ≥0 → Ω → ℝ := fun i t => Nᶜ.indicator (W i t)
  set H₂ := regInput S W' H' sJ
  have hH₀ : Measurable[filt₂ P ℱ sJ] (H' sJ) := hH.1.mono (le_filt₂ P ℱ sJ) le_rfl
  have hstart : regInput S W' H' sJ sJ = H' sJ := regInput_start S W' H' sJ
  have hmeas : ∀ t, sJ ≤ t → Measurable[filt₂ P ℱ t] (H₂ t) := fun t ht =>
    measurable_regInput hH₀ hW₂.2.2.2.1 ht
  have hcont : ∀ ω, Continuous fun t => H₂ t ω := fun ω => continuous_regInput (hWc ω)
  set X := stateFrom sJ H₂
  set K : Set Ω := {ω | X sJ ω ∉ F} ∪ N
  have hK : MeasurableSet[filt₂ P ℱ sJ] K := measurableSet_patch (by simp only [H₂]; rw [hstart]; exact hH₀) hF hNm hN0
  have hXr : ∀ ω (t : ℝ≥0), sJ ≤ t → t < sF → ContinuousWithinAt (fun u => X u ω) (Ici t) t :=
    fun ω t ht _ => continuousWithinAt_stateFrom (hcont ω) ht
  have : BorelSpace (State (Λ × Fin M)) := borelSpace_state
  refine ⟨N, W', stopAt sJ sF X F K, hNm, hN0, hW₂, hoff, ⟨by rw [hstart]; exact hH₀, fun ω => by
    rw [hstart]; exact hH.2.1 ω, fun t _ _ ω => by rw [hstart]; rfl⟩, fun ω hω t ht1 ht2 => ?_, hcont,
    isStoppingTime_stopAt hex hs X (measurable_stateFrom hmeas) hXr hF hK, stopAt_mem hs X F K, fun ω h => ?_,
    fun ω hω hF' => ?_, fun ω hF' t ht1 ht2 => ?_⟩
  · rw [hH.2.2 t ht1 ht2 ω]
    simp only [regInput]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [show W' ι.toLattice t ω = W ι.toLattice t ω from hoff ω hω _ _,
      show W' ι.toLattice sJ ω = W ι.toLattice sJ ω from hoff ω hω _ _]
  · refine stopAt_of_mem ?_
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by simp only [mem_ofPred_eq, X, stateFrom_of_le le_rfl]; exact h)
  · refine stopAt_of_notMem ?_
    rintro (h | h)
    · exact h (by simp only [X, stateFrom_of_le le_rfl]; exact hF')
    · exact hω h
  · rcases ht1.eq_or_lt with rfl | hlt
    · exact hF'
    have hm := mem_of_le_stopAt (K := K) hs hF (X := X) (by simp only [X, stateFrom_of_le le_rfl]; exact hF') ht1 ht2
      ((continuousAt_stateFrom (hcont ω) hlt).continuousWithinAt)
    rwa [show X t ω = state sJ H₂ t ω from stateFrom_of_le ht1 ω] at hm

end QD.Propagation
