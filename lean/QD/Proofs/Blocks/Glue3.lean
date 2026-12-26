module

public import QD.Proofs.Blocks.Glue2
public import QD.Proofs.Blocks.Targ
public import QD.Lib.VStarQuad

/-!
# Proposition 21.1, glue: integrability of the conclusion's integrand

The integrand `F₁F₂ e^{-|t| q·𝒟q} [Im G]_{xy}` of (21.1) is integrable entrywise: it vanishes off `[a, b]`
(admissibility), its weight is measurable on `[a, b]` because there `𝒟 = (2v_*/ρ) a` with `a, ρ` continuous (the Hölder pair
of Proposition 17.2), it is bounded by `Cχ²` (`q·𝒟q ≥ 0`), and the entries of `[Im G]_{xy}` are bounded on `[a, b]`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral QD.Lib.VStarQuad
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

open QD.Lib.DMGoodQuad

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The weight `F₁F₂ e^{-|t| q·𝒟q}` is measurable on `[a, b]` when `𝒟 = (2v_*/ρ) a` there with `a, ρ` continuous. -/
lemma aesm_weight {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {E δ t a b : ℝ} {q : R3}
    {DM aH : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρH : ℝ → ℝ}
    (haH : ContinuousOn aH (Set.Icc a b)) (hρH : ContinuousOn ρH (Set.Icc a b))
    (hDM : ∀ s ∈ Set.Icc a b, DM s = diffusionMatrixOf (vStarReal s) (ρH s) (aH s)) :
    AEStronglyMeasurable
      (fun s => ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ))
      (volume.restrict (Set.Icc a b)) := by
  have h1 : AEMeasurable ρH (volume.restrict (Set.Icc a b)) := hρH.aemeasurable measurableSet_Icc
  have h2 : AEMeasurable (fun s => quadForm (aH s) q) (volume.restrict (Set.Icc a b)) :=
    ((continuous_quadForm q).comp_continuousOn haH).aemeasurable measurableSet_Icc
  have h3 : Measurable fun s : ℝ => χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) :=
    ((hχ₁.comp (by fun_prop)).mul (hχ₂.comp (by fun_prop))).measurable
  have hv : Measurable fun s : ℝ => 2 * vStarReal s := measurable_const.mul continuous_vStarReal.measurable
  have hm : AEMeasurable (fun s => χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) *
      Real.exp (-(|t| * (2 * vStarReal s / ρH s * quadForm (aH s) q)))) (volume.restrict (Set.Icc a b)) :=
    h3.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
      (((hv.aemeasurable.div h1).mul h2).const_mul |t|).neg)
  refine (Complex.measurable_ofReal.comp_aemeasurable hm).aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => ?_)
  simp only [Function.comp_apply, hDM s hs, diffusionMatrixOf, quadForm_smul]

/-- **Integrability of the integrand of (21.1)**, entrywise. -/
lemma integrable_g (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {χ₁ χ₂ : ℝ → ℝ}
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {Cχ : ℝ} (hC₁ : ∀ θ, |χ₁ θ| ≤ Cχ) (hC₂ : ∀ θ, |χ₂ θ| ≤ Cχ)
    {E δ t a b : ℝ} (hδ : 0 < δ) (hadm : ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ Set.Icc a b) {q : R3}
    {DM aH : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρH : ℝ → ℝ}
    (haH : ContinuousOn aH (Set.Icc a b)) (hρH : ContinuousOn ρH (Set.Icc a b))
    (hDM : ∀ s ∈ Set.Icc a b, DM s = diffusionMatrixOf (vStarReal s) (ρH s) (aH s))
    (hgood : ∀ s ∈ Set.Icc a b, QD.Lib.DMGood.GoodDM (DM s))
    {x y : Site} {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ s ∈ Set.Icc a b, IsBoundaryBlock Φ s x y (Gb s x y) ∧ IsBoundaryBlock Φ s y x (Gb s y x)) {CB : ℝ}
    (hbd : ∀ s ∈ Set.Icc a b, ∀ o o', ‖((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ)) o o'‖ ≤ CB) (o o' : Fin M) :
    Integrable fun s => (((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
      ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))) o o' := by
  have hc0 : ∀ s ∉ Set.Icc a b, χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) = 0 := by
    intro s hs
    have h : ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ) = 0 := by
      by_contra hne
      exact hs (mem_of_filter_prod_ne hδ hadm hne)
    rw [Complex.ofReal_eq_zero] at h
    rw [h, zero_mul]
  have hCχ : 0 ≤ Cχ := (abs_nonneg _).trans (hC₁ 0)
  refine integrable_target hAlg hΦ hc0 (aesm_weight hχ₁ hχ₂ haH hρH hDM) (Cc := Cχ * Cχ) (fun s => ?_) hG hbd o o'
  by_cases hs : s ∈ Set.Icc a b
  · have hq := quadForm_nonneg (hgood s hs) q
    have he : Real.exp (-(|t| * quadForm (DM s) q)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (abs_nonneg _) hq))
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |χ₁ ((s - E) / δ)| * |χ₂ ((s - E) / δ)| * Real.exp (-(|t| * quadForm (DM s) q))
        ≤ Cχ * Cχ * 1 := by gcongr; exacts [hC₁ _, hC₂ _]
      _ = Cχ * Cχ := mul_one _
  · rw [hc0 s hs, abs_zero]
    positivity

end QD.Blocks
