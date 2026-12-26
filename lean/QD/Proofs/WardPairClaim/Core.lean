module

public import QD.Statements.M1.WardPairClaim
public import QD.Lib.Walk
public import QD.Lib.SiteTrace

/-!
# The two Ward identities of the data and of the reference pair

§5.4. The data: `G_s(z₂)⁻¹ - G_s(z₁)⁻¹ = 2i diag(Δ𝟙 + τSv)` and the two orders of the resolvent
identity. The reference pair: `λ = 1 + Δ/v_*` from the semicircle equation.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open QD.Lib

namespace QD.WardPairClaim

section Data

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ} {s : ℝ}
  {z₁ z₂ : ℂ} {g₁ g₂ : σ → ℂ}

/-- `G_s(z₂)⁻¹ - G_s(z₁)⁻¹ = 2i diag(Δ𝟙 + τSv)`. -/
theorem shiftedArg_sub_shiftedArg :
    shiftedArg H' S s z₂ g₂ - shiftedArg H' S s z₁ g₁ = (2 * Complex.I) •
      orbDiag (fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x) := by
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hv : traceGap g₁ g₂ = (2 * Complex.I)⁻¹ • (g₁ - g₂) := by
    ext x
    simp [traceGap, div_eq_inv_mul]
  have hd : (2 * Complex.I) • (orbDiag (fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x) :
        Matrix (σ × Fin M) (σ × Fin M) ℂ) =
      (z₁ - z₂) • 1 + ((1 - s : ℝ) : ℂ) • (orbDiag (cplx S *ᵥ g₁) - orbDiag (cplx S *ᵥ g₂)) := by
    ext p q
    rcases eq_or_ne p q with rfl | hne
    · simp only [orbDiag, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, specGap, hv, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply,
        Pi.sub_apply]
      field_simp
    · simp [orbDiag, hne]
  rw [hd, shiftedArg, shiftedArg]
  module

/-- The Ward identities of the data: the two orders of the resolvent identity, traced at each site. -/
theorem data_pair
    (h₁ : SolvesShifted H' S s z₁ g₁) (h₂ : SolvesShifted H' S s z₂ g₂) :
    let G₁ := shiftedResolvent H' S s z₁ g₁
    let G₂ := shiftedResolvent H' S s z₂ g₂
    WardPair S (1 - s) (specGap z₁ z₂) (traceGap g₁ g₂) (twoRes G₁ G₂) ∧ twoRes G₂ G₁ = (twoRes G₁ G₂)ᵀ := by
  intro G₁ G₂
  refine ⟨?_, twoRes_swap G₁ G₂⟩
  set w : σ → ℂ := fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x with hw
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hiff : IsUnit (shiftedArg H' S s z₁ g₁) ↔ IsUnit (shiftedArg H' S s z₂ g₂) := iff_of_true h₁.1 h₂.1
  have e₁ : G₁ - G₂ = (2 * Complex.I) • (G₁ * orbDiag w * G₂) := by
    simp only [G₁, G₂, shiftedResolvent]
    rw [Matrix.inv_sub_inv hiff, shiftedArg_sub_shiftedArg, ← hw, Matrix.mul_smul, Matrix.smul_mul]
  have e₂ : G₁ - G₂ = (2 * Complex.I) • (G₂ * orbDiag w * G₁) := by
    simp only [G₁, G₂, shiftedResolvent]
    rw [← neg_sub, Matrix.inv_sub_inv hiff.symm, ← neg_sub (shiftedArg H' S s z₂ g₂), Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, shiftedArg_sub_shiftedArg, ← hw, Matrix.mul_smul, Matrix.smul_mul]
  have key : ∀ Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ, G₁ - G₂ = (2 * Complex.I) • (Z * orbDiag w * Z') →
      twoRes Z Z' *ᵥ w = traceGap g₁ g₂ := by
    intro Z Z' h
    ext x
    have hx : siteTrace (G₁ - G₂) x = g₁ x - g₂ x := by
      rw [h₁.2 x, h₂.2 x]
      simp only [G₁, G₂, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have hy : siteTrace (G₁ - G₂) x = (2 * Complex.I) * siteTrace (Z * orbDiag w * Z') x := by
      rw [h]
      simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← siteTrace_mul_orbDiag_mul, traceGap, ← hx, hy, mul_div_cancel_left₀ _ h2]
  refine ⟨key _ _ e₁, ?_⟩
  rw [← twoRes_swap]
  exact key _ _ e₂

end Data

section Reference

/-- A root `m` of `m² + z m + 1 = 0` with `Im z Im m ≥ 0` and `Im m ≠ 0` lies in the closed unit disc. -/
theorem norm_le_one_of_root {z m : ℂ} (hm : m * m + z * m + 1 = 0) (h0 : m.im ≠ 0) (h : 0 ≤ z.im * m.im) : ‖m‖ ≤ 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at h0
  have hn : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm0
  have hz : z = -(m + m⁻¹) := by
    field_simp
    linear_combination hm
  have him : z.im * m.im * Complex.normSq m = m.im ^ 2 * (1 - Complex.normSq m) := by
    rw [hz, Complex.neg_im, Complex.add_im, Complex.inv_im]
    field_simp
    ring
  have hle : Complex.normSq m ≤ 1 := by
    have h1 : 0 ≤ m.im ^ 2 * (1 - Complex.normSq m) := him ▸ mul_nonneg h hn.le
    have h2 := nonneg_of_mul_nonneg_right h1 (by positivity)
    linarith
  rw [Complex.normSq_eq_norm_sq] at hle
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hle

variable {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {s : ℝ} {z₁ z₂ m₁ m₂ : ℂ}

/-- The reference pair, from the semicircle equation at the two parameters and the signs of the imaginary parts. -/
theorem reference_pair (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h₁ : m₁ * m₁ + z₁ * m₁ + 1 = 0) (hm₁ : 0 < m₁.im) (hz₁ : 0 ≤ z₁.im)
    (h₂ : m₂ * m₂ + z₂ * m₂ + 1 = 0) (hm₂ : m₂.im < 0) (hz₂ : z₂.im ≤ 0)
    (hpos : 0 < ‖specGap z₁ z₂‖ + (1 - s)) :
    vStarPair m₁ m₂ ≠ 0 ∧ walkLambda m₁ m₂ = 1 + specGap z₁ z₂ / vStarPair m₁ m₂ ∧
      IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ)) ∧
      WardPair (walkMatrix c Λ) (1 - s) (specGap z₁ z₂) (fun _ => vStarPair m₁ m₂)
        (walkKernel (walkMatrix c Λ) s m₁ m₂) := by
  set S := walkMatrix c Λ with hS
  set Δ := specGap z₁ z₂ with hΔ
  set vs := vStarPair m₁ m₂ with hvs
  set l := walkLambda m₁ m₂ with hl
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h10 : m₁ ≠ 0 := by
    rintro rfl
    simp at hm₁
  have h20 : m₂ ≠ 0 := by
    rintro rfl
    simp at hm₂
  have hsub : m₁ - m₂ ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hm₁
    linarith
  have hvs0 : vs ≠ 0 := div_ne_zero hsub h2
  have hlam : l = 1 + Δ / vs := by
    have e : Δ / vs = (z₁ - z₂) / (m₁ - m₂) := by
      rw [hΔ, hvs, specGap, vStarPair, div_div_div_cancel_right₀ h2]
    rw [e, hl, walkLambda]
    field_simp
    linear_combination m₁ * h₂ - m₂ * h₁
  have hn₁ : ‖m₁‖ ≤ 1 := norm_le_one_of_root h₁ hm₁.ne' (mul_nonneg hz₁ hm₁.le)
  have hn₂ : ‖m₂‖ ≤ 1 := norm_le_one_of_root h₂ hm₂.ne (mul_nonneg_of_nonpos_of_nonpos hz₂ hm₂.le)
  have hl1 : 1 ≤ ‖l‖ := by
    rw [hl, walkLambda, norm_inv, norm_mul]
    exact (one_le_inv₀ (mul_pos (norm_pos_iff.mpr h10) (norm_pos_iff.mpr h20))).mpr
      ((mul_le_mul hn₁ hn₂ (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  have hgap : s / 2 < ‖l - ((s / 2 : ℝ) : ℂ)‖ := by
    by_contra h
    push Not at h
    have hhalf : ‖((s / 2 : ℝ) : ℂ)‖ = s / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have htri := norm_le_norm_sub_add l ((s / 2 : ℝ) : ℂ)
    have hs : s = 1 := by linarith
    have hnl : ‖l‖ = 1 := by linarith
    have hnh : ‖l - ((s / 2 : ℝ) : ℂ)‖ = 1 / 2 := by linarith
    have hl_one : l = 1 := by
      have a : Complex.normSq l = 1 := by rw [Complex.normSq_eq_norm_sq, hnl, one_pow]
      have b : Complex.normSq (l - ((s / 2 : ℝ) : ℂ)) = 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq, hnh]
        norm_num
      rw [Complex.normSq_apply] at a b
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hs] at b
      have hre : l.re = 1 := by nlinarith
      have him : l.im = 0 := by
        rw [hre] at a
        exact mul_self_eq_zero.mp (by linarith)
      exact Complex.ext hre him
    have hΔ0 : Δ = 0 := by
      rw [hl_one, left_eq_add, div_eq_zero_iff] at hlam
      exact hlam.resolve_right hvs0
    rw [hΔ0, norm_zero, hs] at hpos
    linarith
  obtain ⟨B, hSB, hB, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hsplit : l • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S =
      (l - ((s / 2 : ℝ) : ℂ)) • (1 : Matrix Λ Λ ℂ) - ((s / 2 : ℝ) : ℂ) • B := by
    rw [hS, hSB]
    push_cast
    module
  have hunit : IsUnit (l • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) := by
    rw [hsplit]
    refine (QD.Lib.Walk.isUnit_and_norm_inv_le (q := s / 2) ?_ hgap).1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hB
  refine ⟨hvs0, hlam, hunit, ?_⟩
  have hSv : cplx S *ᵥ (fun _ => vs) = fun _ => vs := by
    ext x
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hS, QD.Lib.Walk.walkMatrix_row_sum, Complex.ofReal_one, one_mul]
  have hrhs : (fun x => Δ + ((((1 - s : ℝ)) : ℂ) • (cplx S *ᵥ fun _ => vs)) x) =
      (l • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) *ᵥ fun _ => vs := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSv]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hlam]
    push_cast
    field_simp
    ring
  have hK : walkKernel S s m₁ m₂ *ᵥ ((l • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) *ᵥ fun _ => vs) = fun _ => vs := by
    rw [walkKernel, ← hl, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have hT : (walkKernel S s m₁ m₂)ᵀ = walkKernel S s m₁ m₂ := by
    have hSt : (cplx S)ᵀ = cplx S := by
      ext x y
      simp only [cplx, Matrix.transpose_apply, Matrix.map_apply, hS, QD.Lib.Walk.walkMatrix_symm y x]
    rw [walkKernel, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, hSt]
  unfold WardPair
  rw [hT, hrhs]
  exact ⟨hK, hK⟩

end Reference

end QD.WardPairClaim
