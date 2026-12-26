module

public import QD.Lib.WalkKernelSame
public import QD.Lib.ResidualBox.Basic
public import QD.Defs.M1.Transforms
public import QD.Defs.M8.Setup

/-!
# Library: `‖τX⁺⁺S‖ ≤ 1/2` on the bulk (proof of Lemma 13.7)

"Thus `‖K_s⁺⁺‖ ≤ C` and `‖τX⁺⁺S‖ ≤ μ + Cτ ≤ 1/2`." Two lemmas:
* `tau_twoRes_le_half`: `‖τ X S‖ ≤ μ + τ‖K‖ ≤ 1/2` from the distance `(τ + η)‖X - K‖ ≤ μ ≤ 1/4`, `τ‖K‖ ≤ 1/4` and `‖S‖ ≤ 1`;
* `tau_walkKernel_le`: `(1 - t)‖K⁺⁺_t‖ ≤ 1/4` on the bulk once `1 - t ≤ ℓ_in^{-2}` and `ℓ_in ≥ 1024/(4 - A²)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BulkHalf

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `‖τ X⁺⁺ S‖ ≤ μ + τ ‖K⁺⁺‖ ≤ 1/2` from the distance `(τ + η)‖X⁺⁺ - K⁺⁺‖ ≤ μ` (proof of Lemma
13.7). -/
lemma tau_twoRes_le_half {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ η μ : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    {X K : Matrix Λ Λ ℂ} (hd : distSame τ η X K ≤ μ) (hK : τ * ‖K‖ ≤ 1 / 4) (hμ : μ ≤ 1 / 4) :
    ‖(τ : ℂ) • (X * cplx S)‖ ≤ 1 / 2 := by
  rw [distSame, QD.Lib.ResidualBox.matOpNorm_eq] at hd
  have h1 : ‖X * cplx S‖ ≤ ‖X‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hS)
  have h2 : ‖X‖ ≤ ‖X - K‖ + ‖K‖ := by
    calc ‖X‖ = ‖(X - K) + K‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h3 : τ * ‖X - K‖ ≤ (τ + η) * ‖X - K‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  nlinarith [mul_le_mul_of_nonneg_left h1 hτ, mul_le_mul_of_nonneg_left h2 hτ]

/-- `τ‖K⁺⁺‖ ≤ 1/4` on the bulk once `τ = 1 - t ≤ ℓ_in^{-2}` and `ℓ_in ≥ 1024/(4 - A²)` (proof of Lemma
13.7). -/
lemma tau_walkKernel_le {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1)
    {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {ℓin t : ℝ}
    (hL : 1024 / (4 - A ^ 2) ≤ ℓin) (hs : M8.startTime ℓin ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * ‖walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)‖ ≤ 1 / 4 := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hD : 0 < 4 - A ^ 2 := by nlinarith
  have hD4 : 4 - A ^ 2 ≤ 4 := by nlinarith
  have hC : 256 ≤ 1024 / (4 - A ^ 2) := by rw [le_div_iff₀ hD]; linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  have hτ : 1 - t ≤ ℓin⁻¹ := by
    have e : ℓin ^ (-2 : ℝ) = (ℓin ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
    have h1 : (ℓin ^ 2)⁻¹ ≤ ℓin⁻¹ := inv_anti₀ hL0 (le_self_pow₀ hL1 two_ne_zero)
    rw [M8.startTime, e] at hs
    linarith
  have hhalf : 1 / 2 ≤ t := by
    have : ℓin⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hL0 (by norm_num)]; linarith
    linarith
  have hK := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA hre him him1 hc hdeg hhalf ht1
  calc (1 - t) * ‖walkKernel (walkMatrix c Λ) t (scStieltjes z) (scStieltjes z)‖
      ≤ ℓin⁻¹ * (256 / (4 - A ^ 2)) := mul_le_mul hτ hK (norm_nonneg _) (inv_nonneg.2 hL0.le)
    _ ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hL0, div_le_iff₀ hD]
      rw [div_le_iff₀ hD] at hL
      nlinarith

end QD.Lib.BulkHalf
