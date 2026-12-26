module

public import QD.Lib.M8Stretch.ItoMeas
public import QD.Defs.M4.Setting
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.Direction

/-!
# `QD.Lib.M8Stretch`: the setting of the Itô objects on one stretch

`QD.Lib.M8Stretch.ItoSetup` collects what the stop (part (B), `exists_stretchStop`, `branchProc_facts`) provides on a stretch
`[s_in, s_fin]`: a Brownian family with continuous paths for every `ω`, a stopping time `σ ∈ [s_in, s_fin]`, the patched input
`H'` (Hermitian and known at `s_in`, the Brownian formula from `s_in`), and an adapted branch process `g`, continuous on
`[s_in, σ]` and on the branch there. Consequences: the input is Hermitian and known at every time `≥ s_in`, the state `(H', g)` is
known at every time `≥ s_in` and continuous on `[s_in, σ]`, and the branch in the form of Lemma 6.1.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The hypotheses provided by the stop on one stretch (see the module docstring and `Ito.lean`). -/
structure ItoSetup (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ)
    (z : ℂ) (sIn sFin : ℝ≥0) (σ : Ω → ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) :
    Prop where
  brownian : IsBrownianFamily P ℱ W
  continuous_W : ∀ ω i, Continuous fun t => W i t ω
  start_le_fin : sIn ≤ sFin
  fin_le_one : (sFin : ℝ) ≤ 1
  isStopping : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)
  start_le : ∀ ω, sIn ≤ σ ω
  le_fin : ∀ ω, σ ω ≤ sFin
  measurable_start : Measurable[ℱ sIn] (H' sIn)
  hermitian_start : ∀ ω, (H' sIn ω).IsHermitian
  input : ∀ t ω, sIn ≤ t →
    H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι
  adapted_g : StronglyAdapted ℱ g
  continuousOn_g : ∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (σ ω))
  branch : ∀ t ω, sIn ≤ t → t ≤ σ ω → M4.IsStabilityBranch (H' t ω) S t z (g t ω) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) S t z (g t ω))
      (shiftedResolvent (H' t ω) S t z (g t ω)) * cplx S))

namespace ItoSetup

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- The cube's family `W_ι = W ι.toLattice` is Brownian. -/
lemma brownian_cube (h : ItoSetup P ℱ W S z sIn sFin σ H' g) :
    IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
  QD.Lib.ItoTools.brownian_subfamily h.brownian QD.Lib.toLattice_injective

lemma le_sFin (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {t : ℝ≥0} {ω : Ω} (ht : t ≤ σ ω) : t ≤ sFin :=
  ht.trans (h.le_fin ω)

/-- The input is Hermitian at every time `≥ s_in`. -/
lemma hermitian (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {t : ℝ≥0} (ω : Ω) (ht : sIn ≤ t) : (H' t ω).IsHermitian := by
  rw [h.input t ω ht]
  refine (h.hermitian_start ω).add ?_
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
    fun ι _ => ?_
  change (_ • direction S ι)ᴴ = _ • direction S ι
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def, Complex.conj_ofReal]

/-- The state `(H', g)` of the input and the trace field, the input as a plain function. -/
def state (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : InState Λ M :=
  (Matrix.of.symm (H' t ω), g t ω)

/-- The state is known at every time `≥ s_in`. -/
lemma measurable_state (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {t : ℝ≥0} (ht : sIn ≤ t) :
    Measurable[ℱ t] (state H' g t) := by
  have hW : ∀ ι : CubeDirection Λ M, Measurable[ℱ t] fun ω => W ι.toLattice t ω - W ι.toLattice sIn ω := fun ι =>
    (h.brownian.2.2.2.1 _ t).sub ((h.brownian.2.2.2.1 _ sIn).mono (ℱ.mono ht) le_rfl)
  have h0 : Measurable[ℱ t] (H' sIn) := h.measurable_start.mono (ℱ.mono ht) le_rfl
  have hg : Measurable[ℱ t] (g t) := (h.adapted_g t).measurable
  let := ℱ t
  have hH : Measurable fun ω => Matrix.of.symm (H' t ω) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have e : (fun ω => Matrix.of.symm (H' t ω) a b) = fun ω => H' sIn ω a b +
        ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) * direction S ι a b := by
      funext ω
      change H' t ω a b = _
      rw [h.input t ω ht]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    exact (h0.eval_matrix (i := a) (j := b)).add (Finset.measurable_sum _ fun ι _ =>
      (Complex.measurable_ofReal.comp (hW ι)).mul_const _)
  exact hH.prodMk hg

/-- The state has continuous paths on `[s_in, σ]`. -/
lemma continuousOn_state (h : ItoSetup P ℱ W S z sIn sFin σ H' g) (ω : Ω) :
    ContinuousOn (fun t => state H' g t ω) (Set.Icc sIn (σ ω)) := by
  have hc : Continuous fun t => H' sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι := by
    refine continuous_const.add (continuous_finsetSum _ fun ι _ => ?_)
    exact (Complex.continuous_ofReal.comp ((h.continuous_W ω _).sub continuous_const)).smul continuous_const
  have hH : ContinuousOn (fun t => H' t ω) (Set.Icc sIn (σ ω)) :=
    hc.continuousOn.congr fun t ht => h.input t ω ht.1
  exact ContinuousOn.prodMk hH (h.continuousOn_g ω)

/-- The branch in the form of Lemma 6.1. -/
lemma branch_ito (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {t : ℝ≥0} {ω : Ω} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) :
    (if 0 < z.im then IsUpperSolution (H' t ω) S t z (g t ω) else IsPositiveBranch (H' t ω) S t z.re (g t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) S t z (g t ω))
        (shiftedResolvent (H' t ω) S t z (g t ω)) * cplx S)) := by
  obtain ⟨hb, hu⟩ := h.branch t ω h1 h2
  refine ⟨?_, hu⟩
  rcases hb with hb | ⟨h0, hb⟩
  · rw [ite_eq_left hb.1]
    exact hb
  · rw [ite_eq_right (by rw [h0]; exact lt_irrefl 0)]
    exact hb

end ItoSetup

end QD.Lib.M8Stretch
