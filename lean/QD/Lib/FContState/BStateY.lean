module

public import QD.Statements.M2.M2Continuation
public import QD.Lib.Ito
public import QD.Lib.M6Path
public import QD.Lib.FContState.BStatePath

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the continuation `𝒴` along the path (Lemma 6.2)

§11.2 ("form `C°_{τ'}` and, at a real parameter, `𝒞_{τ'}` from `v_s, 𝒴`"). Under `StateHyp`, with no
input drift, Lemma 6.2 ((6.9)) gives `𝒴_t - 𝒴_{s_in}` as the Itô integral of `QD.M7.contNoise` plus
the time integral of the root drifts `QD.M7.contRootDrift`, up to `σ`; its integrand, read on progressive versions and on the
closed live interval, is replaced by the coefficients themselves on `(s_in, σ]` (`exists_cut`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- The input of the interval has no drift. -/
lemma StateHyp.formula_ae (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (P : Measure Ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → H t ω = H sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) sIn t) := by
  refine ae_of_all _ fun ω t ht _ => ?_
  have e : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) sIn t = 0 :=
    intervalIntegral.integral_zero
  rw [e]
  change H t ω = _ + 0
  rw [add_zero]
  exact h.formula t ω ht

/-- The continued matrix along the path. -/
noncomputable def contY (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) (s' : ℝ≥0)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (continuation S ((s' : ℝ) - t) (twoRes (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
    (sideRes (H t ω) S t l z₂ (g₂ t ω))))

/-- **Lemma 6.2 along the path.** -/
theorem StateHyp.exists_Y (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz₁ : z₁.re ∈ Icc a b) (hz₂ : z₂.re ∈ Icc a b) (h0 : 0 ≤ z₁.im) (h1 : z₁.im ≤ 1) (him : z₂.im = z₁.im)
    {P : Measure Ω} (hW : IsBrownianFamily P ℱ W) (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) :
    let S := walkMatrix c Λ
    ∃ NY : ℝ≥0 → Ω → (Λ → Λ → ℂ),
      IsItoIntegral P ℱ (fun ι => W ι.toLattice) (fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι).2
          else 0) NY ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        contY S z₁ z₂ l s' H g₁ g₂ t ω = contY S z₁ z₂ l s' H g₁ g₂ sIn ω + (NY t ω - NY sIn ω) +
          timeIntegral (fun s => Matrix.of.symm (∑ r : Root Λ, M7.contRootDrift S s s'
            (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) r)) sIn t := by
  intro S
  have hz2 : 0 ≤ z₂.im := him ▸ h0
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hbr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) →
      ∀ zg ∈ [(z₁, g₁), (z₂, g₂)],
      (if 0 < zg.1.im then IsUpperSolution (H t ω) S t zg.1 (zg.2 t ω) else IsPositiveBranch (H t ω) S t zg.1.re (zg.2 t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t zg.1 (zg.2 t ω))
        (shiftedResolvent (H t ω) S t zg.1 (zg.2 t ω)) * cplx S)) :=
    ae_of_all _ fun ω t ht => h.branch ω t ht.1 (WithTop.coe_le_coe.1 ht.2.2)
  obtain ⟨H₀, g₁₀, g₂₀, -, -, -, hag, -, hcontd⟩ := hcont cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM z₁ z₂ false
    l hz₁ hz₂ h0 h1 him Ω mΩ P ℱ W hW sIn s' (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) h.in_le h.le_one h.stopT H
    (fun _ _ => 0) g₁ g₂ (h.meas sIn le_rfl) (ae_of_all _ fun ω => h.herm sIn ω) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) (h.formula_ae P) hbr
  have hU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) →
      IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
        (sideRes (H t ω) S t l z₂ (g₂ t ω)) * cplx S)) :=
    ae_of_all _ fun ω t ht => h.unit ω t ht.1 (WithTop.coe_le_coe.1 ht.2.2)
  obtain ⟨NY, hNY, hdecY⟩ := hcontd s' le_rfl h.le_one hU
  simp only [QD.Lib.M6Path.inputDrift_zero_right, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hdecY
  -- the integral on the entries, and the cut integrand
  have hNY' := QD.Lib.Ito.isItoIntegral_linearMap hNY (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  have hsq : ∀ᵐ ω ∂P, ∀ (ι : CubeDirection Λ M) (t : ℝ≥0), IntervalIntegrable (fun r : ℝ => ‖(fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι).2
          else 0) ι r.toNNReal ω‖ ^ 2) volume 0 t :=
    ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq ((h.continuousOn_coeffs h0 hz2 ω).2.1 ι).snd 0 t
  have hprog : ∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω => if sIn < s ∧ s ≤ σ ω then
        (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι).2
          else 0) := by
    intro ι t
    have hp := (h.progressive_noise ι) t
    have e : (fun p : Set.Iic t × Ω => (if sIn < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then
        (M7.contPointNoise S p.1 s' (shiftedResolvent (H p.1 p.2) S p.1 z₁ (g₁ p.1 p.2))
          (sideRes (H p.1 p.2) S p.1 l z₂ (g₂ p.1 p.2)) ι).2 else 0)) =
        Prod.snd ∘ (fun p : Set.Iic t × Ω => if sIn < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then
        M7.contPointNoise S p.1 s' (shiftedResolvent (H p.1 p.2) S p.1 z₁ (g₁ p.1 p.2))
          (sideRes (H p.1 p.2) S p.1 l z₂ (g₂ p.1 p.2)) ι else 0) := by
      funext p
      simp only [Function.comp_apply]
      split_ifs
      · rfl
      · rfl
    rw [e]
    exact continuous_snd.comp_stronglyMeasurable hp
  have hNY' := QD.Lib.Ito.isItoIntegral_linearMap hNY (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  obtain ⟨NYc, hNYc, hYeq⟩ := exists_cut hIE hWc sIn hNY' hprog hsq (by
    filter_upwards [hag] with ω hω ι s hs
    by_cases hl : sIn < s ∧ s ≤ σ ω
    · have hlive : sIn ≤ s ∧ s ≤ s' ∧ (s : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
        ⟨hl.1.le, hl.2.trans (h.stop_le ω), WithTop.coe_le_coe.2 hl.2⟩
      obtain ⟨e1, e2, e3⟩ := hω s hlive
      rw [ite_eq_left hl, Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ s' ∧
        (s : WithTop ℝ≥0) ≤ ((σ ω' : ℝ≥0) : WithTop ℝ≥0)}) hlive]
      simp only [Bool.false_eq_true, ↓reduceIte, e1, e2, e3]
      rfl
    · have hlive : ¬ (sIn ≤ s ∧ s ≤ s' ∧ (s : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0)) := fun hh =>
        hl ⟨lt_of_le_of_ne hh.1 (Ne.symm hs), WithTop.coe_le_coe.1 hh.2.2⟩
      rw [ite_eq_right hl, Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ s' ∧
        (s : WithTop ℝ≥0) ≤ ((σ ω' : ℝ≥0) : WithTop ℝ≥0)}) hlive]
      exact map_zero _)
  refine ⟨NYc, hNYc, ?_⟩
  filter_upwards [hdecY, hYeq] with ω hd he t h1 h2
  have hlive : sIn ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
    ⟨h1, h2.trans (h.stop_le ω), WithTop.coe_le_coe.2 h2⟩
  have hY := congrArg Matrix.of.symm (hd t hlive).2
  rw [← he t, ← he sIn]
  refine hY.trans ?_
  rfl

end QD.Lib.FContState
