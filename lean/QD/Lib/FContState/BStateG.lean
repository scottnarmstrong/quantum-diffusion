module

public import QD.Statements.M2.M2Ito
public import QD.Lib.Ito
public import QD.Lib.M6Path
public import QD.Lib.FContState.BStatePath

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: one trace field along the path (Lemma 6.1)

§11.2. For one parameter `z` with its trace field `g` on the branch up to `σ` (`ParamHyp`, a part of
`StateHyp`), Lemma 6.1 with no input drift gives `g_t - g_{s_in}` as the Itô integral of the coefficients
`f_ι = traceCoeff` plus the time integral of the root drifts `rootTraceDrift`, and the same for `ḡ`; the integrand is replaced by
the coefficients themselves on `(s_in, σ]` (`exists_cut`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The hypotheses of `StateHyp` for one parameter. -/
structure ParamHyp (ℱ : Filtration ℝ≥0 mΩ) (c : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (z : ℂ)
    (sIn s' : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) : Prop where
  stopT : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))
  le_stop : ∀ ω, sIn ≤ σ ω
  stop_le : ∀ ω, σ ω ≤ s'
  in_le : sIn ≤ s'
  le_one : (s' : ℝ) ≤ 1
  meas : ∀ t, sIn ≤ t → Measurable[ℱ t] (H t)
  herm : ∀ t ω, (H t ω).IsHermitian
  formula : ∀ t ω, sIn ≤ t → H t ω = H sIn ω +
    ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι
  cont : ∀ ω, Continuous fun t => H t ω
  adapt : StronglyAdapted ℱ g
  contg : ∀ ω, ContinuousOn (fun t => g t ω) (Icc sIn (σ ω))
  branch : ∀ ω t, sIn ≤ t → t ≤ σ ω →
    (if 0 < z.im then IsUpperSolution (H t ω) (walkMatrix c Λ) t z (g t ω)
      else IsPositiveBranch (H t ω) (walkMatrix c Λ) t z.re (g t ω)) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω))
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω)) * cplx (walkMatrix c Λ)))

variable {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

lemma StateHyp.param₁ (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) : ParamHyp ℱ c W z₁ sIn s' σ H g₁ :=
  ⟨h.stopT, h.le_stop, h.stop_le, h.in_le, h.le_one, h.meas, h.herm, h.formula, h.cont, h.adapt₁, h.cont₁,
    fun ω t h1 h2 => h.branch ω t h1 h2 (z₁, g₁) (by simp)⟩

lemma StateHyp.param₂ (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) : ParamHyp ℱ c W z₂ sIn s' σ H g₂ :=
  ⟨h.stopT, h.le_stop, h.stop_le, h.in_le, h.le_one, h.meas, h.herm, h.formula, h.cont, h.adapt₂, h.cont₂,
    fun ω t h1 h2 => h.branch ω t h1 h2 (z₂, g₂) (by simp)⟩

variable {z : ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- The input and the trace field from `s_in` on, zero before. -/
noncomputable def pData (sIn : ℝ≥0) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
    (t : ℝ≥0) (ω : Ω) : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) :=
  if sIn ≤ t then (Matrix.of.symm (H t ω), g t ω) else 0

lemma ParamHyp.progressive (h : ParamHyp ℱ c W z sIn s' σ H g) (ι : CubeDirection Λ M) :
    IsStronglyProgressive ℱ (fun s ω => if sIn < s ∧ s ≤ σ ω then
      traceCoeff (walkMatrix c Λ) s (shiftedResolvent (H s ω) (walkMatrix c Λ) s z (g s ω))
        (direction (walkMatrix c Λ) ι) else 0) := by
  have had : StronglyAdapted ℱ (pData sIn H g) := by
    intro t
    by_cases ht : sIn ≤ t
    · have e : pData sIn H g t = fun ω => (Matrix.of.symm (H t ω), g t ω) := funext fun ω => ite_eq_left ht
      rw [e]
      have hH : Measurable[ℱ t] fun ω => Matrix.of.symm (H t ω) := h.meas t ht
      exact (hH.prodMk (h.adapt t).measurable).stronglyMeasurable
    · have e : pData sIn H g t = fun _ => 0 := funext fun ω => ite_eq_right ht
      rw [e]
      exact stronglyMeasurable_const
  have hcd : ∀ ω, ContinuousOn (fun t => pData sIn H g t ω) (Icc sIn (σ ω)) := fun ω => by
    have hH : Continuous fun t => Matrix.of.symm (H t ω) := h.cont ω
    exact (hH.continuousOn.prodMk (h.contg ω)).congr fun t ht => ite_eq_left ht.1
  have hHm : MeasM fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) => Matrix.of a.2.1 :=
    fun i j => ((measurable_fst.comp measurable_snd).eval (a := i)).eval (a := j)
  have hs : Measurable fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) => ((a.1 : ℝ≥0) : ℝ) :=
    measurable_fst.coe_nnreal_real
  have hG := measM_shiftedResolvent (walkMatrix c Λ) hHm hs z (measurable_snd.comp measurable_snd)
  have hΨ : Measurable (Function.uncurry fun (t : ℝ≥0) (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) =>
      traceCoeff (walkMatrix c Λ) t (shiftedResolvent (Matrix.of D.1) (walkMatrix c Λ) t z D.2)
        (direction (walkMatrix c Λ) ι)) :=
    measurable_traceCoeff' hs hG (direction (walkMatrix c Λ) ι)
  have hp := progressive_cut had h.stopT h.le_stop hcd hΨ
  refine (congrArg (IsStronglyProgressive ℱ) (funext fun s => funext fun ω => ?_)).mp hp
  by_cases hl : sIn < s ∧ s ≤ σ ω
  · rw [ite_eq_left hl, ite_eq_left hl]
    simp only [pData, ite_eq_left hl.1.le]
    rfl
  · rw [ite_eq_right hl, ite_eq_right hl]

lemma ParamHyp.continuousOn (h : ParamHyp ℱ c W z sIn s' σ H g) (hz : 0 ≤ z.im) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 => shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω)) (Icc sIn (σ ω)) :=
  QD.Lib.CoeffContinuity.continuousOn_shiftedResolvent (walkMatrix c Λ) z (h.cont ω).continuousOn (h.contg ω)
    NNReal.continuous_coe.continuousOn fun t ht => (branch_facts hz (h.branch ω t ht.1 ht.2).1).1

/-- **Lemma 6.1 along the path**, for one parameter. -/
theorem ParamHyp.exists_g (hito : QD.M2Ito.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz : z.re ∈ Icc a b) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 1) {P : Measure Ω} (hW : IsBrownianFamily P ℱ W)
    (h : ParamHyp ℱ c W z sIn s' σ H g) :
    let S := walkMatrix c Λ
    ∃ Ng : ℝ≥0 → Ω → Λ → ℂ,
      IsItoIntegral P ℱ (fun ι => W ι.toLattice) (fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        traceCoeff S s (shiftedResolvent (H s ω) S s z (g s ω)) (direction S ι) else 0) Ng ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        IntervalIntegrable (fun r : ℝ => ∑ q : Root Λ, rootTraceDrift S r.toNNReal
          (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)) q) volume sIn t ∧
        g t ω = g sIn ω + (Ng t ω - Ng sIn ω) +
          timeIntegral (fun s => ∑ q : Root Λ, rootTraceDrift S s (shiftedResolvent (H s ω) S s z (g s ω)) q) sIn t := by
  intro S
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hform : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → H t ω = H sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) sIn t) := by
    refine ae_of_all _ fun ω t ht _ => ?_
    have e : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) sIn t = 0 :=
      intervalIntegral.integral_zero
    rw [e]
    change H t ω = _ + 0
    rw [add_zero]
    exact h.formula t ω ht
  obtain ⟨H₀, g₀, -, -, hag, NG, Ng, -, hNg, hdec⟩ := hito cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM z hz h0 h1
    Ω mΩ P ℱ W hW sIn s' (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) h.in_le h.le_one h.stopT H (fun _ _ => 0) g
    (h.meas sIn le_rfl) (ae_of_all _ fun ω => h.herm sIn ω) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hform
    (ae_of_all _ fun ω t ht => h.branch ω t ht.1 (WithTop.coe_le_coe.1 ht.2.2))
  have hsq : ∀ᵐ ω ∂P, ∀ (ι : CubeDirection Λ M) (t : ℝ≥0), IntervalIntegrable (fun r : ℝ =>
      ‖(fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        traceCoeff S s (shiftedResolvent (H s ω) S s z (g s ω)) (direction S ι) else 0) ι r.toNNReal ω‖ ^ 2)
        volume 0 t := by
    refine ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq (T := σ ω)
      (f := fun s : ℝ≥0 => traceCoeff S s (shiftedResolvent (H s ω) S s z (g s ω)) (direction S ι)) ?_ 0 t
    exact QD.Lib.CoeffContinuity.continuousOn_traceCoeff NNReal.continuous_coe.continuousOn (h.continuousOn h0 ω)
      (fun t ht => (h.branch ω t ht.1 ht.2).2) _
  obtain ⟨Ngc, hNgc, heq⟩ := exists_cut hIE hWc sIn hNg h.progressive hsq (by
    filter_upwards [hag] with ω hω ι s hs
    by_cases hl : sIn < s ∧ s ≤ σ ω
    · have hlive : sIn ≤ s ∧ s ≤ s' ∧ (s : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
        ⟨hl.1.le, hl.2.trans (h.stop_le ω), WithTop.coe_le_coe.2 hl.2⟩
      obtain ⟨e1, e2⟩ := hω s hlive
      rw [ite_eq_left hl, Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ s' ∧
        (s : WithTop ℝ≥0) ≤ ((σ ω' : ℝ≥0) : WithTop ℝ≥0)}) hlive]
      simp only [e1, e2]
    · have hlive : ¬ (sIn ≤ s ∧ s ≤ s' ∧ (s : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) := fun hh =>
        hl ⟨lt_of_le_of_ne hh.1 (Ne.symm hs), WithTop.coe_le_coe.1 hh.2.2⟩
      rw [ite_eq_right hl, Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ s' ∧
        (s : WithTop ℝ≥0) ≤ ((σ ω' : ℝ≥0) : WithTop ℝ≥0)}) hlive])
  refine ⟨Ngc, hNgc, ?_⟩
  filter_upwards [hdec, heq] with ω hd he t h1 h2
  have hlive : sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
    ⟨h1, h2.trans (h.stop_le ω), WithTop.coe_le_coe.2 h2⟩
  obtain ⟨-, hi, -, hg, -⟩ := hd t hlive
  have e0 : ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), inputTraceDrift (walkMatrix c Λ) s G 0 = 0 := fun s G => by
    have e : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
      funext x
      simp [siteTraces, siteTrace]
    simp [inputTraceDrift, e]
  simp only [e0, add_zero] at hi hg
  refine ⟨hi, ?_⟩
  rw [← he t, ← he sIn]
  exact hg

end QD.Lib.FContState
