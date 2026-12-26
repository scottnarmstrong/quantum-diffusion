module

public import QD.Proofs.M5Directions.CoreLin
public import QD.Lib.CompressResolvent

/-!
# The deterministic part of a one- or two-direction test

proof of Proposition 9.2. For the tested coordinates `𝓘 = {c₁, c₂}`, the column `u = 𝒴_{𝓘 c₂}` satisfies
`𝒦 u = e_{c₂}`, so the imaginary part of its quadratic form gives `Im z ‖u‖² + Im z ‖𝒴° 𝒲° u‖² = Im 𝒴_{c₂c₂}`. If
`|𝒴_{c₁c₂}| > T`, the column of `𝒴° 𝒲°` with the larger coefficient is within `(Im z T)^{-1/2}` of the span of the other
column (of zero if `c₁ = c₂`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Directions

open QD.Lib.SchurComplement QD.Lib.CompressResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exposed column `H'_{·c}` off `𝓘`. -/
def expCol (H : Matrix ι ι ℂ) (I : Finset ι) (c : ι) : ι → ℂ := fun a => if a ∈ I then 0 else H a c

omit [Fintype ι] in
lemma colVec_eq_sum (H : Matrix ι ι ℂ) (I : Finset ι) (u : I → ℂ) :
    colVec H I u = ∑ b : I, u b • expCol H I b := by
  funext a
  simp only [colVec, expCol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp
  · exact Finset.sum_congr rfl fun b _ => mul_comm _ _

omit [DecidableEq ι] in
lemma distSq_le_div {γ : ℂ} (hγ : γ ≠ 0) (δ : ℂ) (y w : ι → ℂ) :
    distSq y w ≤ nsq (γ • y + δ • w) / ‖γ‖ ^ 2 := by
  have h : γ • y + δ • w = γ • (y + (δ / γ) • w) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hγ]
  rw [h, nsq_smul, mul_div_cancel_left₀ _ (by positivity)]
  exact distSq_le y w _

/-- (9.7) applied to the column `𝒴_{𝓘c₂}`. -/
lemma test_identity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (I : Finset ι) {c₂ : ι}
    (hc₂ : c₂ ∈ I) :
    z.im * ∑ b : I, ‖matResolvent H z b c₂‖ ^ 2 +
        z.im * nsq (matResolvent (decouple H I) z *ᵥ colVec H I fun b => matResolvent H z b c₂) =
      (matResolvent H z c₂ c₂).im := by
  set u : I → ℂ := fun b => matResolvent H z b c₂ with hu
  have hK : compressionInverse H z I *ᵥ u = Pi.single ⟨c₂, hc₂⟩ 1 := by
    have hu' : u = compressedResolvent H z I *ᵥ Pi.single ⟨c₂, hc₂⟩ 1 := by
      funext i
      simp [hu, compressedResolvent, compress, rectBlock, Matrix.mulVec_single]
    rw [hu', Matrix.mulVec_mulVec, compressionInverse, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_compress_resolvent I hH hz)), Matrix.one_mulVec]
  have h := neg_im_form_compressionInverse hH hz I u
  rw [hK, dotProduct_single, mul_one, Pi.star_apply] at h
  rw [nsq, ← h, hu]
  simp

/-- proof of Proposition 9.2: if `|𝒴_{c₁c₂}| > T`, one exposed column is within `(Im z T)^{-1/2}` of the span of the
other one (of zero if `c₁ = c₂`), after applying `𝒴°`. -/
lemma test_det {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) {c₁ c₂ : ι} {T : ℝ} (hT : 0 < T)
    (hY : T < ‖matResolvent H z c₁ c₂‖) :
    let G := matResolvent (decouple H {c₁, c₂}) z
    let v := fun c => if c₁ = c₂ then (0 : ι → ℂ) else G *ᵥ expCol H {c₁, c₂} c
    distSq (G *ᵥ expCol H {c₁, c₂} c₁) (v c₂) < 1 / (z.im * T) ∨
      distSq (G *ᵥ expCol H {c₁, c₂} c₂) (v c₁) < 1 / (z.im * T) := by
  intro G v
  set I : Finset ι := {c₁, c₂} with hI
  have hc₂ : c₂ ∈ I := by simp [hI]
  have hid := test_identity hH hz I hc₂
  rw [colVec_eq_sum] at hid
  set Y := matResolvent H z
  set a := ‖Y c₁ c₂‖ with ha
  set b := ‖Y c₂ c₂‖ with hb
  have him : (Y c₂ c₂).im ≤ b := Complex.im_le_norm _
  have hTa : 0 < a := hT.trans hY
  have hzT : 0 < z.im * T := mul_pos hz hT
  by_cases h12 : c₁ = c₂
  · subst h12
    left
    have hI1 : I = {c₁} := by simp [hI]
    have hsum : ∀ (F : ι → ℝ), ∑ x : I, F x = F c₁ := fun F => by
      rw [Finset.sum_coe_sort I F, hI1, Finset.sum_singleton]
    have hsumv : ∀ (F : ι → ι → ℂ), ∑ x : I, F x = F c₁ := fun F => by
      rw [Finset.sum_coe_sort I F, hI1, Finset.sum_singleton]
    rw [hsum fun x => ‖Y x c₁‖ ^ 2, hsumv fun x => Y x c₁ • expCol H I x, Matrix.mulVec_smul, nsq_smul] at hid
    have hv : v c₁ = 0 := by simp [v]
    rw [hv, distSq]
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero]
    change nsq (G *ᵥ expCol H I c₁) < _
    have hn := nsq_nonneg (G *ᵥ expCol H I c₁)
    rw [← ha] at hid
    rw [lt_div_iff₀ hzT]
    have h1 : z.im * a ^ 2 * nsq (G *ᵥ expCol H I c₁) ≤ a := by nlinarith
    have h2 : nsq (G *ᵥ expCol H I c₁) * (z.im * a) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hTa.le)
      rw [inv_mul_cancel₀ hTa.ne'] at this
      calc _ = a⁻¹ * (z.im * a ^ 2 * nsq (G *ᵥ expCol H I c₁)) := by field_simp
        _ ≤ 1 := this
    nlinarith [mul_le_mul_of_nonneg_left hY.le (mul_nonneg hn hz.le)]
  · have hsum : ∀ (F : ι → ℝ), ∑ x : I, F x = F c₁ + F c₂ := fun F => by
      rw [Finset.sum_coe_sort I F, hI, Finset.sum_pair h12]
    have hsumv : ∀ (F : ι → ι → ℂ), ∑ x : I, F x = F c₁ + F c₂ := fun F => by
      rw [Finset.sum_coe_sort I F, hI, Finset.sum_pair h12]
    rw [hsum fun x => ‖Y x c₂‖ ^ 2, hsumv fun x => Y x c₂ • expCol H I x, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ← ha, ← hb] at hid
    set n := nsq (Y c₁ c₂ • (G *ᵥ expCol H I c₁) + Y c₂ c₂ • (G *ᵥ expCol H I c₂))
    have hn : z.im * n ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hv₁ : v c₁ = G *ᵥ expCol H I c₁ := by simp only [v, h12, ↓reduceIte, hI]
    have hv₂ : v c₂ = G *ᵥ expCol H I c₂ := by simp only [v, h12, ↓reduceIte, hI]
    rw [hv₁, hv₂]
    by_cases hab : b ≤ a
    · left
      have hα : Y c₁ c₂ ≠ 0 := fun h0 => by rw [ha, h0, norm_zero] at hTa; exact lt_irrefl _ hTa
      refine (distSq_le_div hα (Y c₂ c₂) _ _).trans_lt ?_
      rw [← ha, div_lt_div_iff₀ (by positivity) hzT]
      nlinarith [mul_le_mul_of_nonneg_right (hn.trans hab) hT.le, mul_lt_mul_of_pos_left hY hTa]
    · right
      push Not at hab
      have hβ : Y c₂ c₂ ≠ 0 := fun h0 => by
        rw [hb, h0, norm_zero] at hab; exact lt_irrefl _ (hTa.trans hab)
      refine (distSq_le_div hβ (Y c₁ c₂) _ _).trans_lt ?_
      rw [add_comm (Y c₂ c₂ • _), ← hb, div_lt_div_iff₀ (by positivity) hzT]
      have hTb : T < b := hY.trans hab
      nlinarith [mul_le_mul_of_nonneg_right hn hT.le, mul_lt_mul_of_pos_left hTb (hTa.trans hab)]

end QD.M5Directions
