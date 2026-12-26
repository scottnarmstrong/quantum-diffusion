module

public import QD.Proofs.PResponse.PairLines
public import QD.Proofs.PResponse.Lipschitz
public import QD.Proofs.PResponse.NetStep

/-!
# Proposition 17.1, Step 5: from a net pair to a nearby pair

"To pass from the net to all triples we differentiate at time one. … the changes of the two continuum expressions over a mesh
cube are at most `CJ^{Cν+ν₀/2}r^{-8}`, and those of the time-one expressions at most `CJ^{Cν}r^{-6}`."

* `x1_shift`: `Lines` for `X_1(z')` give `Lines` for `X_1(z)` (`|z_i - z_i'| ≤ ε`, `|Im| ≥ η₀`), at the cost
  `r^{-2}(2εη₀^{-3})F²`, `2r^{-2}(2εη₀^{-3})F` (`Lipschitz.norm_twoRes_res_sub_le`).
* `mixed_shift`: the same with the targets moved from `ū'` to `ū` (`|ū' - ū| ≤ c` pointwise, `|υ| ≤ Υ`):
  extra `|ρ|K c|B_K|` (`NetStep.norm_integral_mul_le`) and `2r^{-3/2}√|Λ| Υ c` (a crude sum, enough since `r ≥ J^{200}`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A pointwise bound gives a crude bound in `‖·‖_{(r)}`. -/
lemma scaledNorm_le_of_le {ι : Type*} [Fintype ι] {r a : ℝ} (hr : 0 ≤ r) {φ : ι → ℂ} (h : ∀ i, ‖φ i‖ ≤ a) :
    scaledNorm r φ ≤ r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card ι) * a) := by
  unfold scaledNorm
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr _)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have ha : 0 ≤ a := (norm_nonneg _).trans (h i₀)
  have hs : ∑ i, ‖φ i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * a ^ 2 := by
    calc ∑ i, ‖φ i‖ ^ 2 ≤ ∑ _i : ι, a ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = (Fintype.card ι : ℝ) * a ^ 2 := by simp
  calc √(∑ i, ‖φ i‖ ^ 2) ≤ √((Fintype.card ι : ℝ) * a ^ 2) := Real.sqrt_le_sqrt hs
    _ = √(Fintype.card ι) * a := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

/-- `∫ f g' - ∫ f g = ∫ f (g' - g)` for a continuous `f` of compact support and continuous `g, g'`. -/
lemma integral_mul_sub {K : ℝ} {f g g' : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f)
    (hsupp : tsupport f ⊆ Metric.closedBall 0 K) (hg : Continuous g) (hg' : Continuous g') :
    (∫ x, f x * g' x) - ∫ x, f x * g x = ∫ x, f x * (g' x - g x) := by
  have hcs : HasCompactSupport f := IsCompact.of_isClosed_subset (isCompact_closedBall 0 K)
    (isClosed_tsupport f) hsupp
  have i1 : Integrable (fun x => f x * g' x) := (hf.mul hg').integrable_of_hasCompactSupport (hcs.mul_right)
  have i2 : Integrable (fun x => f x * g x) := (hf.mul hg).integrable_of_hasCompactSupport (hcs.mul_right)
  rw [← integral_sub i1 i2]
  congr 1
  ext x
  ring

/-- **The time-one side of Step 5** (proof of Proposition 17.1). -/
theorem x1_shift (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {η₀ ε : ℝ} (hη₀ : 0 < η₀)
    {z₁ z₂ z₁' z₂' : ℂ} (h₁ : η₀ ≤ |z₁.im|) (h₂ : η₀ ≤ |z₂.im|) (h₁' : η₀ ≤ |z₁'.im|) (h₂' : η₀ ≤ |z₂'.im|)
    (hε₁ : ‖z₁ - z₁'‖ ≤ ε) (hε₂ : ‖z₂ - z₂'‖ ≤ ε) {r P V F : ℝ} (hr : 0 < r) {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {target : ℂ} {w : Λ → ℂ}
    (h : Lines r f₁ f₂ (twoRes (matResolvent H z₁') (matResolvent H z₂')) target w P V)
    (hf₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hf₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ (twoRes (matResolvent H z₁) (matResolvent H z₂)) target w
      (P + r ^ (-2 : ℤ) * (2 * ε * (η₀⁻¹ * η₀⁻¹ * η₀⁻¹)) * F * F)
      (V + 2 * (r ^ (-2 : ℤ) * (2 * ε * (η₀⁻¹ * η₀⁻¹ * η₀⁻¹)) * F)) := by
  have hL := norm_twoRes_res_sub_le hM hH hη₀ h₁ h₂ h₁' h₂'
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε₁
  have hδ : matOpNorm (twoRes (matResolvent H z₁) (matResolvent H z₂) -
      twoRes (matResolvent H z₁') (matResolvent H z₂')) ≤ 2 * ε * (η₀⁻¹ * η₀⁻¹ * η₀⁻¹) := by
    change ‖twoRes (res H z₁) (res H z₂) - twoRes (res H z₁') (res H z₂')‖ ≤ _
    refine hL.trans ?_
    have : 0 ≤ η₀⁻¹ * η₀⁻¹ * η₀⁻¹ := by positivity
    nlinarith
  exact lines_of_near hr (by positivity) hδ h hf₁ hf₂

/-- **Both sides of Step 5 at opposite signs** (proof of Proposition 17.1). -/
theorem mixed_shift (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {η₀ ε : ℝ}
    (hη₀ : 0 < η₀) {z₁ z₂ z₁' z₂' : ℂ} (h₁ : η₀ ≤ |z₁.im|) (h₂ : η₀ ≤ |z₂.im|) (h₁' : η₀ ≤ |z₁'.im|)
    (h₂' : η₀ ≤ |z₂'.im|) (hε₁ : ‖z₁ - z₁'‖ ≤ ε) (hε₂ : ‖z₂ - z₂'‖ ≤ ε) {r P V F K c Υ ρ : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) {f₁ f₂ ubar ubar' : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₂ : IsTestFunctionWithin K f₂)
    (hu : Continuous ubar) (hu' : Continuous ubar') (hc : ∀ y, ‖ubar' y - ubar y‖ ≤ c) {υ : Λ → ℝ}
    (hΥ : ∀ x, |υ x| ≤ Υ)
    (h : Lines r f₁ f₂ (twoRes (matResolvent H z₁') (matResolvent H z₂')) ((ρ : ℂ) * ∫ y, f₂ y * ubar' y)
      (fun x => (υ x : ℂ) * sampleScaled r ubar' x.1) P V)
    (hF₁ : scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ≤ F)
    (hF₂ : scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) ≤ F) :
    Lines r f₁ f₂ (twoRes (matResolvent H z₁) (matResolvent H z₂)) ((ρ : ℂ) * ∫ y, f₂ y * ubar y)
      (fun x => (υ x : ℂ) * sampleScaled r ubar x.1)
      (P + r ^ (-2 : ℤ) * (2 * ε * (η₀⁻¹ * η₀⁻¹ * η₀⁻¹)) * F * F +
        |ρ| * (K * c * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) K)).toReal))
      (V + 2 * (r ^ (-2 : ℤ) * (2 * ε * (η₀⁻¹ * η₀⁻¹ * η₀⁻¹)) * F) +
        2 * (r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ) * (Υ * c)))) := by
  have h1 := x1_shift hM hH hη₀ h₁ h₂ h₁' h₂' hε₁ hε₂ hr h hF₁ hF₂
  refine lines_target_shift hr h1.1 h1.2 ?_ ?_
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      integral_mul_sub hf₂.1.continuous hf₂.2.1 hu hu']
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact norm_integral_mul_le hK hf₂.2.1 (fun x => by simpa using hf₂.2.2 0 (by norm_num) x) hc
  · refine scaledNorm_le_of_le hr.le fun x => ?_
    simp only [Pi.sub_apply, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hΥ x) (hc _) (norm_nonneg _) ((abs_nonneg _).trans (hΥ x))

end QD.PResponse
