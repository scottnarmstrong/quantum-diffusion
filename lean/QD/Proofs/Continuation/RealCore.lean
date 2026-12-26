module

public import QD.Proofs.Continuation.Basic

/-!
# The fractional map does not increase the relative error (proof of Proposition 5.9)

In an eigenbasis of the reference `𝓕_{*,τ} = U diag(φ) U^*`, with `Δ = 𝓕_τ - 𝓕_{*,τ}` of relative norm at most `ε ≤ 1` and
`D = ι + (1 - ι)𝓕_τ` invertible, the difference `𝓕_τ D⁻¹ - 𝓕_{*,τ} D_*⁻¹` has relative norm at most `ε` against
`𝓕_{*,τ} D_*⁻¹`. The paper's normalized vectors `w` and `(1 - Ψ)^{1/2} f - Ψ w` become the coordinates below; the row operator
identity is the square `(1 - ι)(φ |b| - ι |z|)² ≥ 0`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar core of the estimate, in coordinates where the reference is diagonal. -/
lemma fraction_core {φ : n → ℝ} (hφ : ∀ k, 0 ≤ φ k) {ι ε : ℝ} (hι0 : 0 < ι) (hι1 : ι ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {z w b : n → ℂ}
    (hΔ : ∀ a : n → ℂ, ‖∑ k, star (a k) * z k‖ ≤ ε * √(∑ k, φ k * ‖a k‖ ^ 2) * √(∑ k, φ k * ‖w k‖ ^ 2))
    (hb : ∀ k, b k = ((ι + (1 - ι) * φ k : ℝ) : ℂ) * w k + ((1 - ι : ℝ) : ℂ) * z k) (a : n → ℂ) :
    ‖∑ k, star (a k) * (((ι / (ι + (1 - ι) * φ k) : ℝ) : ℂ) * z k)‖ ≤
      ε * √(∑ k, φ k / (ι + (1 - ι) * φ k) * ‖a k‖ ^ 2) *
        √(∑ k, φ k / (ι + (1 - ι) * φ k) * ‖b k‖ ^ 2) := by
  set d : n → ℝ := fun k => ι + (1 - ι) * φ k with hd_def
  have hd : ∀ k, 0 < d k := fun k => by
    have : 0 ≤ (1 - ι) * φ k := mul_nonneg (by linarith) (hφ k)
    simp only [hd_def]
    linarith
  set Wn := ∑ k, φ k * ‖w k‖ ^ 2 with hWn
  have hWn0 : 0 ≤ Wn := Finset.sum_nonneg fun k _ => mul_nonneg (hφ k) (sq_nonneg _)
  -- `z` vanishes on the kernel of the reference
  have h0 : ∀ k, φ k = 0 → z k = 0 := by
    intro k hk
    have := hΔ (Pi.single k 1)
    have e1 : ∑ j, star ((Pi.single k (1 : ℂ) : n → ℂ) j) * z j = z k := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have e2 : ∑ j, φ j * ‖(Pi.single k (1 : ℂ) : n → ℂ) j‖ ^ 2 = 0 := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp [hk]
    rw [e1, e2, Real.sqrt_zero, mul_zero, zero_mul] at this
    exact norm_le_zero_iff.1 this
  -- the dual bound `∑ |z|²/φ ≤ ε² ∑ φ |w|²`
  set Z := ∑ k, ‖z k‖ ^ 2 / φ k with hZ_def
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hφ k)
  have hZ : Z ≤ ε ^ 2 * Wn := by
    have := hΔ fun k => z k / (φ k : ℂ)
    have e1 : ∑ k, star (z k / (φ k : ℂ)) * z k = (Z : ℂ) := by
      rw [hZ_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast
      rfl
    have e2 : ∑ k, φ k * ‖z k / (φ k : ℂ)‖ ^ 2 = Z := by
      rw [hZ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases (hφ k).eq_or_lt with hk | hk
      · rw [← hk]
        simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
        field_simp
    rw [e1, e2, Complex.norm_real, Real.norm_of_nonneg hZ0] at this
    rcases hZ0.eq_or_lt with h | h
    · rw [← h]
      positivity
    · have hs : 0 < √Z := Real.sqrt_pos.2 h
      have h1 : √Z * √Z ≤ ε * √Z * √Wn := by rw [Real.mul_self_sqrt hZ0]; exact this
      have h2 : √Z ≤ ε * √Wn := by nlinarith
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt hZ0, mul_pow, Real.sq_sqrt hWn0] at h3
  -- `ι ∑ φ |w|² ≤ ∑ φ/d |b|² + P`
  set B := ∑ k, φ k / d k * ‖b k‖ ^ 2 with hB_def
  set P := ∑ k, ι * (1 - ι) * ‖z k‖ ^ 2 / d k with hP_def
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ =>
    div_nonneg (mul_nonneg (mul_nonneg hι0.le (by linarith)) (sq_nonneg _)) (hd k).le
  have hw : ι * Wn ≤ B + P := by
    rw [hWn, Finset.mul_sum, hB_def, hP_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hbk : ‖(d k : ℂ) * w k‖ ≤ ‖b k‖ + (1 - ι) * ‖z k‖ := by
      have : (d k : ℂ) * w k = b k - ((1 - ι : ℝ) : ℂ) * z k := by rw [hb k]; ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd k).le] at hbk
    have key : φ k * d k * ‖b k‖ ^ 2 + ι * (1 - ι) * d k * ‖z k‖ ^ 2 -
        ι * φ k * (‖b k‖ + (1 - ι) * ‖z k‖) ^ 2 = (1 - ι) * (φ k * ‖b k‖ - ι * ‖z k‖) ^ 2 := by
      simp only [hd_def]
      ring
    have hsq : 0 ≤ (1 - ι) * (φ k * ‖b k‖ - ι * ‖z k‖) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h1 : ι * φ k * (d k * ‖w k‖) ^ 2 ≤ ι * φ k * (‖b k‖ + (1 - ι) * ‖z k‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (hd k).le (norm_nonneg _)) hbk 2) (mul_nonneg hι0.le (hφ k))
    have h2 : ι * (φ k * ‖w k‖ ^ 2) * d k ^ 2 ≤ (φ k / d k * ‖b k‖ ^ 2 + ι * (1 - ι) * ‖z k‖ ^ 2 / d k) * d k ^ 2 := by
      have e : (φ k / d k * ‖b k‖ ^ 2 + ι * (1 - ι) * ‖z k‖ ^ 2 / d k) * d k ^ 2 =
          (φ k * d k * ‖b k‖ ^ 2 + ι * (1 - ι) * d k * ‖z k‖ ^ 2) := by
        field_simp [(hd k).ne']
      rw [e]
      nlinarith
    exact le_of_mul_le_mul_right h2 (pow_pos (hd k) 2)
  -- the weights of the Cauchy–Schwarz inequality
  set q : n → ℝ := fun k => ι ^ 2 * ‖z k‖ ^ 2 / (φ k * d k) with hq_def
  have hq0 : ∀ k, 0 ≤ q k := fun k => div_nonneg (by positivity) (mul_nonneg (hφ k) (hd k).le)
  have hsumq : ∑ k, q k = ι * Z - P := by
    rw [hZ_def, hP_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hφ k).eq_or_lt with hk | hk
    · simp [hq_def, h0 k hk.symm]
    · simp only [hq_def]
      have hD : d k ≠ 0 := (hd k).ne'
      rw [← mul_div_assoc, div_sub_div _ _ hk.ne' hD,
        div_eq_div_iff (mul_ne_zero hk.ne' hD) (mul_ne_zero hk.ne' hD)]
      simp only [hd_def]
      ring
  have hQ : ∑ k, q k ≤ ε ^ 2 * B := by
    rw [hsumq]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set A := ∑ k, φ k / d k * ‖a k‖ ^ 2 with hA_def
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hφ k) (hd k).le) (sq_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hφ k) (hd k).le) (sq_nonneg _)
  have hterm : ∀ k, ‖star (a k) * (((ι / d k : ℝ) : ℂ) * z k)‖ ≤ √(φ k / d k * ‖a k‖ ^ 2) * √(q k) := by
    intro k
    rcases (hφ k).eq_or_lt with hk | hk
    · simp only [h0 k hk.symm, mul_zero, norm_zero]
      positivity
    · rw [← Real.sqrt_mul (mul_nonneg (div_nonneg (hφ k) (hd k).le) (sq_nonneg _))]
      have e : φ k / d k * ‖a k‖ ^ 2 * q k = (‖a k‖ * (ι / d k * ‖z k‖)) ^ 2 := by
        simp only [hq_def]
        field_simp [hk.ne', (hd k).ne']
      rw [e, Real.sqrt_sq (by positivity), norm_mul, norm_star, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hι0.le (hd k).le)]
  calc ‖∑ k, star (a k) * (((ι / d k : ℝ) : ℂ) * z k)‖
      ≤ ∑ k, √(φ k / d k * ‖a k‖ ^ 2) * √(q k) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
    _ ≤ √(∑ k, √(φ k / d k * ‖a k‖ ^ 2) ^ 2) * √(∑ k, √(q k) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √A * √(∑ k, q k) := by
        congr 2
        · exact Finset.sum_congr rfl fun k _ =>
            Real.sq_sqrt (mul_nonneg (div_nonneg (hφ k) (hd k).le) (sq_nonneg _))
        · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hq0 k)
    _ ≤ √A * √(ε ^ 2 * B) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
    _ = ε * √A * √B := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
        ring

omit [DecidableEq n] in
/-- `(U x)^* y = x^* (U^* y)`. -/
lemma star_mulVec_dot_star (U : Matrix n n ℂ) (x y : n → ℂ) : star (U *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (star U *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose]

/-- The operator form of `fraction_core`: the fractional map `𝓕 ↦ 𝓕 (ι + (1 - ι)𝓕)⁻¹` does not increase the relative
error against the reference `U diag(φ) U^*` (proof of Proposition 5.9). -/
lemma fraction_le {U : Matrix n n ℂ} (hU1 : star U * U = 1) (hU2 : U * star U = 1) {φ : n → ℝ}
    (hφ : ∀ k, 0 ≤ φ k) {ι ε : ℝ} (hι0 : 0 < ι) (hι1 : ι ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {F : Matrix n n ℂ}
    (hΔ : ∀ a b : n → ℂ, ‖star a ⬝ᵥ ((F - fc U fun k => (φ k : ℂ)) *ᵥ b)‖ ≤
      ε * √((star a ⬝ᵥ ((fc U fun k => (φ k : ℂ)) *ᵥ a)).re) *
        √((star b ⬝ᵥ ((fc U fun k => (φ k : ℂ)) *ᵥ b)).re))
    (hD : IsUnit ((ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • F)) (a b : n → ℂ) :
    ‖star a ⬝ᵥ ((F * ((ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • F)⁻¹ -
        fc U fun k => ((φ k / (ι + (1 - ι) * φ k) : ℝ) : ℂ)) *ᵥ b)‖ ≤
      ε * √((star a ⬝ᵥ ((fc U fun k => ((φ k / (ι + (1 - ι) * φ k) : ℝ) : ℂ)) *ᵥ a)).re) *
        √((star b ⬝ᵥ ((fc U fun k => ((φ k / (ι + (1 - ι) * φ k) : ℝ) : ℂ)) *ᵥ b)).re) := by
  set Fs := fc U fun k => (φ k : ℂ) with hFs
  set d : n → ℝ := fun k => ι + (1 - ι) * φ k with hd_def
  have hd : ∀ k, 0 < d k := fun k => by
    have : 0 ≤ (1 - ι) * φ k := mul_nonneg (by linarith) (hφ k)
    simp only [hd_def]
    linarith
  set D := (ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • F with hD_def
  set gφ : n → ℂ := fun k => ((φ k / d k : ℝ) : ℂ) with hgφ
  set gι : n → ℂ := fun k => ((ι / d k : ℝ) : ℂ) with hgι
  -- `F D⁻¹ - F_* D_*⁻¹ = ι D_*⁻¹ (F - F_*) D⁻¹`
  have hone : ((1 - ι : ℝ) : ℂ) • fc U gφ + fc U gι = 1 := by
    rw [fc_smul, fc_add, ← fc_one hU2]
    congr 1
    funext k
    simp only [hgφ, hgι, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have := (hd k).ne'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    field_simp
    simp only [hd_def]
    ring
  have hιφ : (ι : ℂ) • fc U gφ = fc U gι * Fs := by
    rw [fc_smul, hFs, fc_mul hU1]
    congr 1
    funext k
    simp only [hgφ, hgι, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hid : F * D⁻¹ - fc U gφ = fc U gι * (F - Fs) * D⁻¹ := by
    have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).1 hD
    calc F * D⁻¹ - fc U gφ = (F - fc U gφ * D) * D⁻¹ := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
      _ = fc U gι * (F - Fs) * D⁻¹ := by
          congr 1
          have hgιF : fc U gι * F = F - ((1 - ι : ℝ) : ℂ) • (fc U gφ * F) := by
            rw [eq_sub_of_add_eq' hone, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
          rw [hD_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hιφ, Matrix.mul_sub, hgιF]
          abel
  rw [hid]
  -- coordinates in the eigenbasis
  set w := D⁻¹ *ᵥ b with hw
  set z := (F - Fs) *ᵥ w with hz
  have hdot : star a ⬝ᵥ ((fc U gι * (F - Fs) * D⁻¹) *ᵥ b) =
      ∑ k, star ((star U *ᵥ a) k) * (((ι / (ι + (1 - ι) * φ k) : ℝ) : ℂ) * (star U *ᵥ z) k) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_fc]
  rw [hdot, re_dot_fc_real, re_dot_fc_real]
  refine fraction_core hφ hι0 hι1 hε0 hε1 (w := star U *ᵥ w) (fun a' => ?_) (fun k => ?_) _
  · have h1 := hΔ (U *ᵥ a') w
    have hUa : star U *ᵥ (U *ᵥ a') = a' := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    rw [star_mulVec_dot_star, ← hz, re_dot_fc_real, re_dot_fc_real, hUa] at h1
    simpa only [dotProduct, Pi.star_apply] using h1
  · have hb : b = D *ᵥ w := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hD),
        Matrix.one_mulVec]
    have hFw : F *ᵥ w = Fs *ᵥ w + z := by rw [hz, Matrix.sub_mulVec]; abel
    have hUF : star U *ᵥ (Fs *ᵥ w) = fun k => (φ k : ℂ) * (star U *ᵥ w) k := by
      rw [hFs, fc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
        ← Matrix.mulVec_mulVec]
      funext k
      rw [Matrix.mulVec_diagonal]
    have : star U *ᵥ b = fun k => (ι : ℂ) * (star U *ᵥ w) k +
        ((1 - ι : ℝ) : ℂ) * ((φ k : ℂ) * (star U *ᵥ w) k + (star U *ᵥ z) k) := by
      rw [hb, hD_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hFw,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add, hUF]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]
    push_cast
    ring

end QD.Continuation
