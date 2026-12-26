module

public import QD.Defs.M11.Response
public import QD.Proofs.RowsLeading.Estimates

/-!
# Lemma 18.7: the estimate at one prescribed datum

From (18.12) (`htst`), (18.11) (`hrs`) and the line of (17.4) with `ū = v_*Ψ_f` (`hresp`): for a zero
solution (equal signs) the row against the test is small; otherwise it is the pairing `P` times `Ψ_f(x₀/r)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.RowsLeading

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **(18.18)** after `τ Y S` (proof of Lemma 18.7): replacing `r^{-2}X̄₁f_r` by the field `φ`. -/
lemma response_term_le {J r ν₁ ν₂ cr CR Cr CL η τ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₁ : 0 < ν₁)
    (h20 : 20 * ν₁ < ν₂ / 10) (hν₂ : ν₂ < 0.001) (hcr : 10 * ν₂ ≤ cr) (hCR : 0 ≤ CR) (hCr : 0 ≤ Cr) (hCL : 0 ≤ CL)
    (hη : 0 < η) (hηlo : J ^ (-ν₁) ≤ r ^ 2 * η) (hτ0 : 0 ≤ τ) (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ))
    {S : Matrix Λ Λ ℂ} (hS : ‖S‖ ≤ 1) (Y fr φ : Λ → ℂ) (X1 Xbar : Matrix Λ Λ ℂ)
    (hfr : ∑ x, ‖fr x‖ ^ 2 ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3)
    (hY : √(∑ x, ‖Y x‖ ^ 2) ≤ CR * √(r * J ^ (-ν₂)))
    (hrs : ‖X1 - Xbar‖ ≤ CL * (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) * heightLength 0 η ^ 2)
    (hresp : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr) - φ) ≤ Cr * J ^ (-cr)) :
    ‖(τ : ℂ) * (M13.rowPair Y (S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr))) - M13.rowPair Y (S *ᵥ φ))‖ ≤
      CR * (Cr + 6 * CL) * J ^ (-(ν₂ / 5)) := by
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ (by norm_num)).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hν₂0 : 0 < ν₂ := by linarith
  set u : Λ → ℂ := ((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr) with hudef
  have hr2 : ((r ^ (-2 : ℤ) : ℝ) : ℂ) = ((r ^ 2)⁻¹ : ℂ) := by
    rw [zpow_neg]
    push_cast
    rfl
  rw [hr2] at hresp
  have h1 : √(∑ x, ‖(((r ^ 2)⁻¹ : ℂ) • (X1 *ᵥ fr) - φ) x‖ ^ 2) ≤ r ^ (3 / 2 : ℝ) * (Cr * J ^ (-cr)) := by
    have h := mul_le_mul_of_nonneg_left hresp (Real.rpow_nonneg hr0.le (3 / 2))
    unfold scaledNorm at h
    rwa [← mul_assoc, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul] at h
  have h2 := restart_le (CL := CL) (ν₂ := ν₂) hJ hr hν₁.le (by linarith) (by linarith) hCL hη hηlo (X1 - Xbar) hrs
    fr hfr
  have hsplit : (((r ^ 2)⁻¹ : ℂ) • (X1 *ᵥ fr) - φ) - ((r ^ 2)⁻¹ : ℂ) • ((X1 - Xbar) *ᵥ fr) = u - φ := by
    rw [hudef, Matrix.sub_mulVec, smul_sub]
    abel
  have h3 : √(∑ x, ‖(u - φ) x‖ ^ 2) ≤ r ^ (3 / 2 : ℝ) * (Cr * J ^ (-cr) + 6 * CL * J ^ (-1 : ℝ)) := by
    have h := norm_sub_le (WithLp.toLp 2 (((r ^ 2)⁻¹ : ℂ) • (X1 *ᵥ fr) - φ))
      (WithLp.toLp 2 (((r ^ 2)⁻¹ : ℂ) • ((X1 - Xbar) *ᵥ fr)))
    rw [← WithLp.toLp_sub, hsplit, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    rw [mul_add]
    exact h.trans (add_le_add h1 h2)
  have e : M13.rowPair Y (S *ᵥ u) - M13.rowPair Y (S *ᵥ φ) = M13.rowPair Y (S *ᵥ (u - φ)) := by
    simp only [M13.rowPair, Matrix.mulVec_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact field_term_le (cr := cr) hJ hr0 hCR hCr hCL hτ0 hτ (by linarith) (by linarith) hS Y (u - φ) hY h3

/-- **Equal signs** (proof of Lemma 18.7 "This proves the assertion for equal signs"). -/
lemma equal_signs_le {J r ν₁ ν₂ cr Ct CR Cr CL η τ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₁ : 0 < ν₁)
    (h20 : 20 * ν₁ < ν₂ / 10) (hν₂ : ν₂ < 0.001) (hcr : 10 * ν₂ ≤ cr) (hCt : 0 ≤ Ct) (hCR : 0 ≤ CR) (hCr : 0 ≤ Cr)
    (hCL : 0 ≤ CL) (hη : 0 < η) (hηlo : J ^ (-ν₁) ≤ r ^ 2 * η) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ)) {S : Matrix Λ Λ ℂ} (hS : ‖S‖ ≤ 1) (Y fr : Λ → ℂ) (X1 Xbar : Matrix Λ Λ ℂ)
    (lhs : ℂ) (hfrK : ∀ x, ‖fr x‖ ≤ J ^ ν₁)
    (hfr : ∑ x, ‖fr x‖ ^ 2 ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3)
    (hY2 : √(∑ x, ‖Y x‖ ^ 2) ≤ CR * √(r * J ^ (-ν₂))) (hY1 : ∑ x, ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2)
    (htst : ‖lhs - ((r ^ 2)⁻¹ : ℂ) * M13.rowPair Y fr -
      (τ : ℂ) * M13.rowPair Y (S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr)))‖ ≤ Ct * J ^ (-0.1 : ℝ))
    (hrs : ‖X1 - Xbar‖ ≤ CL * (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) * heightLength 0 η ^ 2)
    (hresp : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr)) ≤ Cr * J ^ (-cr)) :
    ‖lhs‖ ≤ (Ct + CR + CR * (Cr + 6 * CL)) * J ^ (-(ν₂ / 5)) := by
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ (by norm_num)).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hν₂0 : 0 < ν₂ := by linarith
  have htst' := htst.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num; linarith : (-0.1 : ℝ) ≤ -(ν₂ / 5))) hCt)
  have h1 := first_term_le (ν₂ := ν₂) hJ hr0 hCR (by linarith : ν₁ - 2 * ν₂ ≤ -(ν₂ / 5)) Y fr hfrK hY1
  have h2 := response_term_le hJ hr hν₁ h20 hν₂ hcr hCR hCr hCL hη hηlo hτ0 hτ hS Y fr 0 X1 Xbar hfr hY2 hrs
    (by rwa [sub_zero])
  have e0 : M13.rowPair Y (S *ᵥ (0 : Λ → ℂ)) = 0 := by simp [M13.rowPair]
  rw [e0, sub_zero] at h2
  set T := (τ : ℂ) * M13.rowPair Y (S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr))) with hT
  set B := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair Y fr with hB
  have e : lhs = (lhs - B - T) + B + T := by ring
  rw [e, add_mul, add_mul]
  exact norm_add_le_of_le (norm_add_le_of_le htst' h1) h2

/-- **Opposite signs** (proof of Lemma 18.7): the replacements of `Ψ_f(x/r)` by `Ψ_f(x₀/r)` and of `Im g_{s_J}(E)` by
`v_b`, and the
identity `τ Y S v_b = P - Δ Y𝟙`. -/
lemma opposite_signs_le {J r ν₁ ν₂ cr Ct CR Cr CL Ci C4 η τ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r)
    (hν₁ : 0 < ν₁) (h20 : 20 * ν₁ < ν₂ / 10) (hν₂ : ν₂ < 0.001) (hcr : 10 * ν₂ ≤ cr) (hCt : 0 ≤ Ct) (hCR : 0 ≤ CR)
    (hCr : 0 ≤ Cr) (hCL : 0 ≤ CL) (hCi : 0 ≤ Ci) (hC4 : 0 ≤ C4) (hη : 0 < η) (hηlo : J ^ (-ν₁) ≤ r ^ 2 * η)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ)) (hh : 1 ≤ r * J ^ (-ν₂))
    {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (hS : ‖cplx S‖ ≤ 1)
    (Y fr Ψ vb : Λ → ℂ) (I d w : Λ → ℝ) (Ψ₀ Δ P lhs : ℂ) (X1 Xbar : Matrix Λ Λ ℂ) (hfrK : ∀ x, ‖fr x‖ ≤ J ^ ν₁)
    (hfr : ∑ x, ‖fr x‖ ^ 2 ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3)
    (hY2 : √(∑ x, ‖Y x‖ ^ 2) ≤ CR * √(r * J ^ (-ν₂))) (hY1 : ∑ x, ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2)
    (hYw : ∑ x, w x * (1 + d x / (r * J ^ (-ν₂))) ^ 1 * ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2)
    (hd : ∀ x, 0 ≤ d x) (hw : ∀ x, ∑ y, S x y * |I y| ≤ w x) (hw0 : ∀ x, 0 ≤ w x)
    (hΨ₀ : ‖Ψ₀‖ ≤ C4 * J ^ (6 * ν₁))
    (hΨ : ∀ x y, S x y ≠ 0 → ‖Ψ y - Ψ₀‖ ≤ C4 * J ^ (6 * ν₁) * (2 * (1 + d x) / r))
    (huv : ∀ y, ‖((I y : ℝ) : ℂ) - vb y‖ ≤ Ci * J ^ (-(1 / 4 : ℝ))) (hΔ : ‖Δ‖ ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹)
    (htst : ‖lhs - ((r ^ 2)⁻¹ : ℂ) * M13.rowPair Y fr -
      (τ : ℂ) * M13.rowPair Y (cplx S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr)))‖ ≤ Ct * J ^ (-0.1 : ℝ))
    (hrs : ‖X1 - Xbar‖ ≤ CL * (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) * heightLength 0 η ^ 2)
    (hresp : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr) - fun x => ((I x : ℝ) : ℂ) * Ψ x) ≤
      Cr * J ^ (-cr))
    (hid : P = Δ * ∑ x, Y x + (τ : ℂ) * M13.rowPair Y (cplx S *ᵥ vb)) :
    ‖lhs - P * Ψ₀‖ ≤
      (Ct + CR + CR * (Cr + 6 * CL) + 2 * C4 * CR + C4 * Ci * CR + 2 * C4 * CR) * J ^ (-(ν₂ / 5)) := by
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ (by norm_num)).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hν₂0 : 0 < ν₂ := by linarith
  have htst' := htst.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num; linarith : (-0.1 : ℝ) ≤ -(ν₂ / 5))) hCt)
  have h1 := first_term_le (ν₂ := ν₂) hJ hr0 hCR (by linarith : ν₁ - 2 * ν₂ ≤ -(ν₂ / 5)) Y fr hfrK hY1
  have h2 := response_term_le hJ hr hν₁ h20 hν₂ hcr hCR hCr hCL hη hηlo hτ0 hτ hS Y fr _ X1 Xbar hfr hY2 hrs hresp
  have h3 := position_term_le (ν₁ := ν₁) (ν₂ := ν₂) hJ hr0 hCR hC4 hτ0 hτ hh (by linarith) hS0 Y Ψ I d w Ψ₀ hd hΨ
    hw hw0 hYw
  have h4 := field_value_term_le (ν₁ := ν₁) (ν₂ := ν₂) hJ hr0 hCR hC4 hCi hτ0 hτ (by linarith) hS0 hrow Y
    (fun y => ((I y : ℝ) : ℂ)) vb Ψ₀ hΨ₀ huv hY1
  have h5 := gap_term_le (ν₁ := ν₁) (ν₂ := ν₂) hJ hr0 hC4 (by linarith) hCR Y Ψ₀ Δ hΨ₀ hΔ hY1
  refine (sum_errors_le htst' h1 h2 h3 h4 h5 hid).trans_eq ?_
  ring

end QD.RowsLeading
