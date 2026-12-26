module

public import QD.Proofs.M3Boxdrift.Quad
public import QD.Defs.M3.Drift
public import QD.Lib.Walk
public import QD.Lib.MatrixBasics

/-!
# The deterministic estimates of Lemma 7.9 at one time

With `u₁ = X f`, `u₂ = Xᵀ f`, the drift `D = X S X + X_res` and the noise coefficients
`N_ι` of `X = X⁺`, and `c = h⁻²`:
* `‖X^{⟨j⟩} S u_j‖₂ ≤ h²/16 ‖u_j‖₂ + C_P √h ‖u_j‖₁` (the reference is symmetric, `‖S‖ ≤ 1`, `‖S u‖₁ ≤ ‖u‖₁`,
  `‖K v‖₂ ≤ C_P √h ‖v‖₁`), and `‖u_j‖₁ ≤ R⁴h²|𝒜|` ((7.6));
* Young's inequality and the two box estimates of Lemma 7.8 give the drift bound (`drift_le`);
* Cauchy–Schwarz and the noise box estimate give the bracket bound (`bracket_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3Boxdrift

variable {ι : Type*} [Fintype ι]

lemma sqrtE_eq (v : ι → ℂ) : √(M3.euclidNormSq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma E_nonneg (v : ι → ℂ) : 0 ≤ M3.euclidNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqrtE_add_le (v w : ι → ℂ) : √(M3.euclidNormSq (v + w)) ≤ √(M3.euclidNormSq v) + √(M3.euclidNormSq w) := by
  rw [sqrtE_eq, sqrtE_eq, sqrtE_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma sqrtE_mulVec_le [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : √(M3.euclidNormSq (A *ᵥ v)) ≤ matOpNorm A * √(M3.euclidNormSq v) := by
  rw [sqrtE_eq, sqrtE_eq, ← Matrix.toEuclideanCLM_toLp]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

/-- A column bound gives the bound `‖K v‖₂ ≤ C ‖v‖₁`. -/
lemma sqrtE_mulVec_le_l1 (K : Matrix ι ι ℂ) {C : ℝ} (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ C) (v : ι → ℂ) :
    √(M3.euclidNormSq (K *ᵥ v)) ≤ C * ∑ y, ‖v y‖ := by
  have hsum : K *ᵥ v = ∑ y, v y • fun x => K x y := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hcol' : ∀ y, ‖WithLp.toLp 2 (fun x => K x y)‖ ≤ C := fun y => by
    rw [← sqrtE_eq]
    exact hcol y
  rw [sqrtE_eq, hsum, WithLp.toLp_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [WithLp.toLp_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hcol' y) (norm_nonneg _)

/-- `‖S u‖₁ ≤ ‖u‖₁` for a nonnegative matrix with column sums one. -/
lemma l1_walk (S : Matrix ι ι ℝ) (hnn : ∀ x y, 0 ≤ S x y) (hcol : ∀ y, ∑ x, S x y = 1) (u : ι → ℂ) :
    ∑ x, ‖(cplx S *ᵥ u) x‖ ≤ ∑ y, ‖u y‖ := by
  calc ∑ x, ‖(cplx S *ᵥ u) x‖ ≤ ∑ x, ∑ y, S x y * ‖u y‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x y), le_refl]
    _ = ∑ y, (∑ x, S x y) * ‖u y‖ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ y, ‖u y‖ := by simp only [hcol, one_mul]

/-- `‖A f‖₁ ≤ ‖f‖₁ max_y ∑ₓ |A_{xy}|`. -/
lemma l1_image (A : Matrix ι ι ℂ) {T : ℝ} (hT : ∀ y, ∑ x, ‖A x y‖ ≤ T) (f : ι → ℂ) :
    ∑ x, ‖(A *ᵥ f) x‖ ≤ (∑ y, ‖f y‖) * T := by
  calc ∑ x, ‖(A *ᵥ f) x‖ ≤ ∑ x, ∑ y, ‖A x y‖ * ‖f y‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
    _ = ∑ y, (∑ x, ‖A x y‖) * ‖f y‖ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ ∑ y, T * ‖f y‖ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hT y) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

omit [Fintype ι] in
lemma cplx_transpose (S : Matrix ι ι ℝ) (hsymm : ∀ x y, S x y = S y x) : (cplx S)ᵀ = cplx S := by
  ext x y
  simp only [Matrix.transpose_apply, cplx, Matrix.map_apply, hsymm]

/-- `‖A S u‖₂ ≤ e ‖u‖₂ + C ‖u‖₁` from `‖A - K‖ ≤ e`, `‖K v‖₂ ≤ C ‖v‖₁`, `‖S‖ ≤ 1`, `‖S u‖₁ ≤ ‖u‖₁`. -/
lemma sqrtE_walk_le [DecidableEq ι] (A K : Matrix ι ι ℂ) (S : Matrix ι ι ℝ) {e C : ℝ} (hAK : matOpNorm (A - K) ≤ e)
    (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ C) (hC : 0 ≤ C) (hS : matOpNorm (cplx S) ≤ 1)
    (hS1 : ∀ u : ι → ℂ, ∑ x, ‖(cplx S *ᵥ u) x‖ ≤ ∑ y, ‖u y‖) (u : ι → ℂ) :
    √(M3.euclidNormSq (A *ᵥ (cplx S *ᵥ u))) ≤ e * √(M3.euclidNormSq u) + C * ∑ y, ‖u y‖ := by
  have hsplit : A *ᵥ (cplx S *ᵥ u) = (A - K) *ᵥ (cplx S *ᵥ u) + K *ᵥ (cplx S *ᵥ u) := by
    rw [Matrix.sub_mulVec, sub_add_cancel]
  rw [hsplit]
  refine (sqrtE_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (sqrtE_mulVec_le _ _).trans ?_
    have h1 := sqrtE_mulVec_le (cplx S) u
    have he : 0 ≤ e := (norm_nonneg _).trans hAK
    calc matOpNorm (A - K) * √(M3.euclidNormSq (cplx S *ᵥ u)) ≤ e * (1 * √(M3.euclidNormSq u)) :=
          mul_le_mul hAK (h1.trans (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) he
      _ = e * √(M3.euclidNormSq u) := by rw [one_mul]
  · exact (sqrtE_mulVec_le_l1 K hcol _).trans (mul_le_mul_of_nonneg_left (hS1 u) hC)

lemma abs_boxForm_le (f : ι → ℂ) (A A' : Matrix ι ι ℂ) :
    |boxForm f (Matrix.of.symm A) (Matrix.of.symm A')| ≤
      √(M3.euclidNormSq (A *ᵥ f)) * √(M3.euclidNormSq (A' *ᵥ f)) + √(M3.euclidNormSq (Aᵀ *ᵥ f)) * √(M3.euclidNormSq (A'ᵀ *ᵥ f)) := by
  rw [boxForm_apply, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_inner_le _ _) (abs_sum_inner_le _ _))

lemma boxForm_self' (f : ι → ℂ) (A : Matrix ι ι ℂ) :
    boxForm f (Matrix.of.symm A) (Matrix.of.symm A) = M3.euclidNormSq (A *ᵥ f) + M3.euclidNormSq (Aᵀ *ᵥ f) :=
  boxForm_self f _

lemma sqrt_mul_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * √y ≤ (x + y) / 2 := by
  nlinarith [sq_nonneg (√x - √y), Real.sq_sqrt hx, Real.sq_sqrt hy]

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The form against the drift `X S X + X_res`. -/
lemma boxForm_drift_le (f : Λ → ℂ) (X K Xres : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) {h CP R a : ℝ} (hh : 0 < h)
    (hCP : 0 < CP) (hR : 1 ≤ R) (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hK : Kᵀ = K) (hXK : matOpNorm (X - K) ≤ h ^ 2 / 16) (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ CP * √h)
    (hXcol : ∀ y, ∑ x, ‖X x y‖ ≤ R ^ 4 * h ^ 2) (hXrow : ∀ x, ∑ y, ‖X x y‖ ≤ R ^ 4 * h ^ 2)
    (hf : ∑ y, ‖f y‖ ≤ a) :
    boxForm f (Matrix.of.symm X) (Matrix.of.symm (X * cplx S * X + Xres)) ≤
      √(M3.euclidNormSq (X *ᵥ f)) * (h ^ 2 / 16 * √(M3.euclidNormSq (X *ᵥ f)) + CP * √h * (a * (R ^ 4 * h ^ 2))) +
      √(M3.euclidNormSq (Xᵀ *ᵥ f)) * (h ^ 2 / 16 * √(M3.euclidNormSq (Xᵀ *ᵥ f)) + CP * √h * (a * (R ^ 4 * h ^ 2))) +
        (√(M3.euclidNormSq (X *ᵥ f)) * √(M3.euclidNormSq (Xres *ᵥ f)) + √(M3.euclidNormSq (Xᵀ *ᵥ f)) * √(M3.euclidNormSq (Xresᵀ *ᵥ f))) := by
  set u₁ := X *ᵥ f
  set u₂ := Xᵀ *ᵥ f
  set q₁ := √(M3.euclidNormSq u₁)
  set q₂ := √(M3.euclidNormSq u₂)
  have hS : matOpNorm (cplx S) ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hsymm hnn hrow
  have hcolS : ∀ y, ∑ x, S x y = 1 := fun y => by simp only [← hsymm y, hrow]
  have hS1 := l1_walk S hnn hcolS
  have hC : 0 ≤ CP * √h := mul_nonneg hCP.le (Real.sqrt_nonneg _)
  -- the two `ℓ¹` norms
  have hu₁ : ∑ x, ‖u₁ x‖ ≤ a * (R ^ 4 * h ^ 2) :=
    (l1_image X hXcol f).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have hu₂ : ∑ x, ‖u₂ x‖ ≤ a * (R ^ 4 * h ^ 2) :=
    (l1_image Xᵀ (fun y => by simpa only [Matrix.transpose_apply] using hXrow y) f).trans
      (mul_le_mul_of_nonneg_right hf (by positivity))
  have hXKt : matOpNorm (Xᵀ - K) ≤ h ^ 2 / 16 := by
    have e : Xᵀ - K = (X - K)ᵀ := by rw [Matrix.transpose_sub, hK]
    rw [e]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hXK
  set a' := CP * √h * (a * (R ^ 4 * h ^ 2)) with ha'
  have hw₁ : √(M3.euclidNormSq (X *ᵥ (cplx S *ᵥ u₁))) ≤ h ^ 2 / 16 * q₁ + a' :=
    (sqrtE_walk_le X K S hXK hcol hC hS hS1 u₁).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu₁ hC))
  have hw₂ : √(M3.euclidNormSq (Xᵀ *ᵥ (cplx S *ᵥ u₂))) ≤ h ^ 2 / 16 * q₂ + a' :=
    (sqrtE_walk_le Xᵀ K S hXKt hcol hC hS hS1 u₂).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu₂ hC))
  -- the form against the drift
  have e1 : (X * cplx S * X + Xres) *ᵥ f = X *ᵥ (cplx S *ᵥ u₁) + Xres *ᵥ f := by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e2 : (X * cplx S * X + Xres)ᵀ *ᵥ f = Xᵀ *ᵥ (cplx S *ᵥ u₂) + Xresᵀ *ᵥ f := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, cplx_transpose S hsymm, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [boxForm_apply]
  simp only [Equiv.apply_symm_apply]
  rw [e1, e2]
  simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
  have i1 := sum_inner_le u₁ (X *ᵥ (cplx S *ᵥ u₁))
  have i2 := sum_inner_le u₁ (Xres *ᵥ f)
  have i3 := sum_inner_le u₂ (Xᵀ *ᵥ (cplx S *ᵥ u₂))
  have i4 := sum_inner_le u₂ (Xresᵀ *ᵥ f)
  have hq₁ : 0 ≤ q₁ := Real.sqrt_nonneg _
  have hq₂ : 0 ≤ q₂ := Real.sqrt_nonneg _
  have j1 := mul_le_mul_of_nonneg_left hw₁ hq₁
  have j3 := mul_le_mul_of_nonneg_left hw₂ hq₂
  linarith

/-- The arithmetic of the drift bound: Young's inequality and `-1 + 1/8 + 1/16 + 3/32 ≤ -1/2`. -/
lemma drift_arith {h CP R CV υ a b q₁ q₂ r₁ r₂ T Nn : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (hCV : 0 < CV)
    (hυ : 0 < υ) (hb : 0 ≤ b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hT : T ≤ q₁ * (h ^ 2 / 16 * q₁ + CP * √h * (a * (R ^ 4 * h ^ 2))) +
      q₂ * (h ^ 2 / 16 * q₂ + CP * √h * (a * (R ^ 4 * h ^ 2))) + (q₁ * r₁ + q₂ * r₂))
    (hres : r₁ + r₂ ≤ CV * R ^ 154 * υ * h ^ 3 * √(b + (h ^ 2)⁻¹ * (q₁ ^ 2 + q₂ ^ 2)))
    (hnoise : Nn ≤ CV * R ^ 8 * υ * h ^ 4 * (b + (h ^ 2)⁻¹ * (q₁ ^ 2 + q₂ ^ 2)))
    (hsmall : 32 * CV * R ^ 1000 * υ ≤ 1) :
    (h ^ 2)⁻¹ * (T + T + Nn) - (q₁ ^ 2 + q₂ ^ 2) ≤
      -(1 / 2) * h ^ 2 * ((h ^ 2)⁻¹ * (q₁ ^ 2 + q₂ ^ 2)) + 32 * CP ^ 2 * R ^ 8 * h * a ^ 2 +
        4 * CV * R ^ 1000 * υ * h ^ 2 * b := by
  set F := q₁ ^ 2 + q₂ ^ 2 with hF
  set c := (h ^ 2)⁻¹ with hc
  set Q := c * F with hQ
  set a' := CP * √h * (a * (R ^ 4 * h ^ 2)) with ha'
  have hh2 : 0 < h ^ 2 := by positivity
  have hch : c * h ^ 2 = 1 := inv_mul_cancel₀ hh2.ne'
  have hc0 : 0 ≤ c := (inv_pos.2 hh2).le
  have hFQ : F = h ^ 2 * Q := by rw [hQ, ← mul_assoc, mul_comm (h ^ 2), hch, one_mul]
  have hF0 : 0 ≤ F := by positivity
  have hQ0 : 0 ≤ Q := mul_nonneg hc0 hF0
  have hbQ : 0 ≤ b + Q := add_nonneg hb hQ0
  have P1 : c * (2 * (q₁ * (h ^ 2 / 16 * q₁ + a') + q₂ * (h ^ 2 / 16 * q₂ + a'))) =
      F / 8 + 2 * c * a' * q₁ + 2 * c * a' * q₂ := by
    rw [hF]
    linear_combination (q₁ ^ 2 + q₂ ^ 2) / 8 * hch
  have P2 : ∀ q : ℝ, 2 * c * a' * q ≤ q ^ 2 / 16 + 16 * c ^ 2 * a' ^ 2 := fun q => by
    nlinarith [sq_nonneg (q / 4 - 4 * c * a')]
  have P3 : 16 * c ^ 2 * a' ^ 2 = 16 * CP ^ 2 * R ^ 8 * h * a ^ 2 := by
    have hsq : √h ^ 2 = h := Real.sq_sqrt hh.le
    have : c ^ 2 * (h ^ 2) ^ 2 = 1 := by rw [← mul_pow, hch, one_pow]
    rw [ha']
    linear_combination (16 * CP ^ 2 * a ^ 2 * R ^ 8 * c ^ 2 * h ^ 4) * hsq +
      16 * CP ^ 2 * R ^ 8 * h * a ^ 2 * this
  have hsF : √F = h * √Q := by
    rw [hFQ, Real.sqrt_mul hh2.le, Real.sqrt_sq hh.le]
  have hqF₁ : q₁ ≤ √F := Real.le_sqrt_of_sq_le (by nlinarith)
  have hqF₂ : q₂ ≤ √F := Real.le_sqrt_of_sq_le (by nlinarith)
  have hT2 : q₁ * r₁ + q₂ * r₂ ≤ √F * (CV * R ^ 154 * υ * h ^ 3 * √(b + Q)) := by
    calc q₁ * r₁ + q₂ * r₂ ≤ √F * r₁ + √F * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_right hqF₁ hr₁) (mul_le_mul_of_nonneg_right hqF₂ hr₂)
      _ = √F * (r₁ + r₂) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _)
  have hAM : √Q * √(b + Q) ≤ (b + 2 * Q) / 2 := by
    have := sqrt_mul_sqrt_le hQ0 hbQ
    linarith
  have P4 : c * (2 * (q₁ * r₁ + q₂ * r₂)) ≤ CV * R ^ 154 * υ * h ^ 2 * (b + 2 * Q) := by
    have h1 : c * (2 * (q₁ * r₁ + q₂ * r₂)) ≤ c * (2 * (√F * (CV * R ^ 154 * υ * h ^ 3 * √(b + Q)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have h2 : c * (2 * (√F * (CV * R ^ 154 * υ * h ^ 3 * √(b + Q)))) =
        2 * (CV * R ^ 154 * υ * h ^ 2) * (√Q * √(b + Q)) := by
      rw [hsF]
      linear_combination (2 * CV * R ^ 154 * υ * h ^ 2 * √Q * √(b + Q)) * hch
    have h3 := mul_le_mul_of_nonneg_left hAM (by positivity : 0 ≤ 2 * (CV * R ^ 154 * υ * h ^ 2))
    linarith
  have P5 : c * Nn ≤ CV * R ^ 8 * υ * h ^ 2 * (b + Q) := by
    have h1 := mul_le_mul_of_nonneg_left hnoise hc0
    have h2 : c * (CV * R ^ 8 * υ * h ^ 4 * (b + Q)) = CV * R ^ 8 * υ * h ^ 2 * (b + Q) := by
      linear_combination (CV * R ^ 8 * υ * h ^ 2 * (b + Q)) * hch
    linarith
  have hR154 : R ^ 154 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
  have hR8 : R ^ 8 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
  have P6 : CV * R ^ 154 * υ * h ^ 2 * (b + 2 * Q) ≤ CV * R ^ 1000 * υ * h ^ 2 * (b + 2 * Q) := by
    have h0 : 0 ≤ CV * υ * h ^ 2 * (b + 2 * Q) := by positivity
    have := mul_le_mul_of_nonneg_right hR154 h0
    linear_combination this
  have P6' : CV * R ^ 8 * υ * h ^ 2 * (b + Q) ≤ CV * R ^ 1000 * υ * h ^ 2 * (b + Q) := by
    have h0 : 0 ≤ CV * υ * h ^ 2 * (b + Q) := by positivity
    have := mul_le_mul_of_nonneg_right hR8 h0
    linear_combination this
  have P7 : 3 * (CV * R ^ 1000 * υ * h ^ 2 * Q) ≤ 3 / 32 * (h ^ 2 * Q) := by
    have h0 : 0 ≤ h ^ 2 * Q := by positivity
    have := mul_le_mul_of_nonneg_right hsmall h0
    linear_combination (3 / 32) * this
  have P8 : 0 ≤ CV * R ^ 1000 * υ * h ^ 2 * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCV.le (pow_nonneg (by linarith) _)) hυ.le) hh2.le) hb
  have hBD := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hc0 : (0 : ℝ) ≤ 2 * c)
  have e1 := P2 q₁
  have e2 := P2 q₂
  have ex1 : c * (T + T + Nn) - F = 2 * c * T + c * Nn - F := by ring
  have ex2 : 2 * c * (q₁ * (h ^ 2 / 16 * q₁ + a') + q₂ * (h ^ 2 / 16 * q₂ + a') + (q₁ * r₁ + q₂ * r₂)) =
      c * (2 * (q₁ * (h ^ 2 / 16 * q₁ + a') + q₂ * (h ^ 2 / 16 * q₂ + a'))) + c * (2 * (q₁ * r₁ + q₂ * r₂)) := by
    ring
  have ex3 : CV * R ^ 1000 * υ * h ^ 2 * (b + 2 * Q) + CV * R ^ 1000 * υ * h ^ 2 * (b + Q) =
      2 * (CV * R ^ 1000 * υ * h ^ 2 * b) + 3 * (CV * R ^ 1000 * υ * h ^ 2 * Q) := by ring
  have ex4 : 4 * CV * R ^ 1000 * υ * h ^ 2 * b = 4 * (CV * R ^ 1000 * υ * h ^ 2 * b) := by ring
  have ex5 : -(1 / 2) * h ^ 2 * Q = -(1 / 2) * (h ^ 2 * Q) := by ring
  have ex6 : q₁ ^ 2 / 16 + q₂ ^ 2 / 16 = F / 16 := by rw [hF]; ring
  rw [ex1, ex4, ex5]
  linarith

/-- **The drift bound** ((7.34), first line). -/
theorem drift_le {κ : Type*} [Fintype κ] (f : Λ → ℂ) (X K Xres : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ)
    (N : κ → Matrix Λ Λ ℂ) {h CP R CV υ a : ℝ} (hh : 0 < h) (hCP : 0 < CP) (hR : 1 ≤ R) (hCV : 0 < CV)
    (hυ : 0 < υ)
    (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (hK : Kᵀ = K) (hXK : matOpNorm (X - K) ≤ h ^ 2 / 16) (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ CP * √h)
    (hXcol : ∀ y, ∑ x, ‖X x y‖ ≤ R ^ 4 * h ^ 2) (hXrow : ∀ x, ∑ y, ‖X x y‖ ≤ R ^ 4 * h ^ 2)
    (hf : ∑ y, ‖f y‖ ≤ a) (hb : 0 ≤ M3.boxMass X f)
    (hres : √(M3.euclidNormSq (Xres *ᵥ f)) + √(M3.euclidNormSq (Xresᵀ *ᵥ f)) ≤
      CV * R ^ 154 * υ * h ^ 3 * √(M3.boxMass X f + M3.boxQ h X f))
    (hnoise : ∑ i, (M3.euclidNormSq (N i *ᵥ f) + M3.euclidNormSq ((N i)ᵀ *ᵥ f)) ≤ CV * R ^ 8 * υ * h ^ 4 * (M3.boxMass X f + M3.boxQ h X f))
    (hsmall : 32 * CV * R ^ 1000 * υ ≤ 1) :
    (h ^ 2)⁻¹ * (boxForm f (Matrix.of.symm X) (Matrix.of.symm (X * cplx S * X + Xres)) +
        boxForm f (Matrix.of.symm (X * cplx S * X + Xres)) (Matrix.of.symm X) +
        ∑ i, boxForm f (Matrix.of.symm (N i)) (Matrix.of.symm (N i))) -
      boxForm f (Matrix.of.symm X) (Matrix.of.symm X) ≤
    -(1 / 2) * h ^ 2 * M3.boxQ h X f + 32 * CP ^ 2 * R ^ 8 * h * a ^ 2 + 4 * CV * R ^ 1000 * υ * h ^ 2 * M3.boxMass X f := by
  have hT := boxForm_drift_le f X K Xres S hh hCP hR hsymm hnn hrow hK hXK hcol hXcol hXrow hf
  have hsym : boxForm f (Matrix.of.symm (X * cplx S * X + Xres)) (Matrix.of.symm X) =
      boxForm f (Matrix.of.symm X) (Matrix.of.symm (X * cplx S * X + Xres)) := boxForm_comm f _ _
  have hNs : ∑ i, boxForm f (Matrix.of.symm (N i)) (Matrix.of.symm (N i)) =
      ∑ i, (M3.euclidNormSq (N i *ᵥ f) + M3.euclidNormSq ((N i)ᵀ *ᵥ f)) := Finset.sum_congr rfl fun i _ => boxForm_self' f (N i)
  have hq₁s : √(M3.euclidNormSq (X *ᵥ f)) ^ 2 = M3.euclidNormSq (X *ᵥ f) := Real.sq_sqrt (E_nonneg _)
  have hq₂s : √(M3.euclidNormSq (Xᵀ *ᵥ f)) ^ 2 = M3.euclidNormSq (Xᵀ *ᵥ f) := Real.sq_sqrt (E_nonneg _)
  have hQ : M3.boxQ h X f = (h ^ 2)⁻¹ * (√(M3.euclidNormSq (X *ᵥ f)) ^ 2 + √(M3.euclidNormSq (Xᵀ *ᵥ f)) ^ 2) := by
    rw [hq₁s, hq₂s]
    rfl
  rw [hsym, hNs, boxForm_self', hQ]
  rw [hQ] at hres hnoise
  have := drift_arith (a := a) hh hR hCV hυ hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hT hres hnoise hsmall
  rw [hq₁s, hq₂s] at this ⊢
  exact this

/-- One coefficient of the bracket: `B(X, N)² ≤ (‖Xf‖² + ‖Xᵀf‖²)(‖Nf‖² + ‖Nᵀf‖²)`. -/
lemma boxForm_sq_le (f : Λ → ℂ) (X N : Matrix Λ Λ ℂ) :
    boxForm f (Matrix.of.symm X) (Matrix.of.symm N) ^ 2 ≤
      (M3.euclidNormSq (X *ᵥ f) + M3.euclidNormSq (Xᵀ *ᵥ f)) * (M3.euclidNormSq (N *ᵥ f) + M3.euclidNormSq (Nᵀ *ᵥ f)) := by
  have h := abs_boxForm_le f X N
  have h0 : 0 ≤ √(M3.euclidNormSq (X *ᵥ f)) * √(M3.euclidNormSq (N *ᵥ f)) + √(M3.euclidNormSq (Xᵀ *ᵥ f)) * √(M3.euclidNormSq (Nᵀ *ᵥ f)) := by positivity
  have h1 : boxForm f (Matrix.of.symm X) (Matrix.of.symm N) ^ 2 ≤
      (√(M3.euclidNormSq (X *ᵥ f)) * √(M3.euclidNormSq (N *ᵥ f)) + √(M3.euclidNormSq (Xᵀ *ᵥ f)) * √(M3.euclidNormSq (Nᵀ *ᵥ f))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e1 := Real.sq_sqrt (E_nonneg (X *ᵥ f))
  have e2 := Real.sq_sqrt (E_nonneg (Xᵀ *ᵥ f))
  have e3 := Real.sq_sqrt (E_nonneg (N *ᵥ f))
  have e4 := Real.sq_sqrt (E_nonneg (Nᵀ *ᵥ f))
  have hcs : (√(M3.euclidNormSq (X *ᵥ f)) * √(M3.euclidNormSq (N *ᵥ f)) + √(M3.euclidNormSq (Xᵀ *ᵥ f)) * √(M3.euclidNormSq (Nᵀ *ᵥ f))) ^ 2 ≤
      (√(M3.euclidNormSq (X *ᵥ f)) ^ 2 + √(M3.euclidNormSq (Xᵀ *ᵥ f)) ^ 2) * (√(M3.euclidNormSq (N *ᵥ f)) ^ 2 + √(M3.euclidNormSq (Nᵀ *ᵥ f)) ^ 2) := by
    nlinarith [sq_nonneg (√(M3.euclidNormSq (X *ᵥ f)) * √(M3.euclidNormSq (Nᵀ *ᵥ f)) - √(M3.euclidNormSq (Xᵀ *ᵥ f)) * √(M3.euclidNormSq (N *ᵥ f)))]
  rw [e1, e2, e3, e4] at hcs
  linarith

/-- **The bracket bound** ((7.34), second line). -/
theorem bracket_le {κ : Type*} [Fintype κ] (f : Λ → ℂ) (X : Matrix Λ Λ ℂ) (N : κ → Matrix Λ Λ ℂ)
    {h R CV υ : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (hCV : 0 < CV) (hυ : 0 < υ) (hb : 0 ≤ M3.boxMass X f)
    (hnoise : ∑ i, (M3.euclidNormSq (N i *ᵥ f) + M3.euclidNormSq ((N i)ᵀ *ᵥ f)) ≤ CV * R ^ 8 * υ * h ^ 4 * (M3.boxMass X f + M3.boxQ h X f)) :
    ∑ i, ((h ^ 2)⁻¹ * (boxForm f (Matrix.of.symm X) (Matrix.of.symm (N i)) +
        boxForm f (Matrix.of.symm (N i)) (Matrix.of.symm X))) ^ 2 ≤
      8 * CV * R ^ 1000 * υ * h ^ 2 * M3.boxQ h X f * (M3.boxMass X f + M3.boxQ h X f) := by
  set c := (h ^ 2)⁻¹ with hc
  set F := M3.euclidNormSq (X *ᵥ f) + M3.euclidNormSq (Xᵀ *ᵥ f) with hF
  have hh2 : 0 < h ^ 2 := by positivity
  have hch : c * h ^ 2 = 1 := inv_mul_cancel₀ hh2.ne'
  have hc0 : 0 ≤ c := (inv_pos.2 hh2).le
  have hF0 : 0 ≤ F := add_nonneg (E_nonneg _) (E_nonneg _)
  have hQ : M3.boxQ h X f = c * F := rfl
  rw [hQ] at hnoise ⊢
  have hterm : ∀ i, (c * (boxForm f (Matrix.of.symm X) (Matrix.of.symm (N i)) +
      boxForm f (Matrix.of.symm (N i)) (Matrix.of.symm X))) ^ 2 ≤ 4 * c ^ 2 * F * (M3.euclidNormSq (N i *ᵥ f) + M3.euclidNormSq ((N i)ᵀ *ᵥ f)) := by
    intro i
    rw [boxForm_comm f (Matrix.of.symm (N i))]
    have h1 := boxForm_sq_le f X (N i)
    have h2 : (c * (boxForm f (Matrix.of.symm X) (Matrix.of.symm (N i)) +
        boxForm f (Matrix.of.symm X) (Matrix.of.symm (N i)))) ^ 2 =
        4 * c ^ 2 * boxForm f (Matrix.of.symm X) (Matrix.of.symm (N i)) ^ 2 := by ring
    rw [h2, mul_assoc (4 * c ^ 2) F]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.mul_sum] at hsum
  have h3 := mul_le_mul_of_nonneg_left hnoise (by positivity : 0 ≤ 4 * c ^ 2 * F)
  have hbQ : 0 ≤ M3.boxMass X f + c * F := add_nonneg hb (mul_nonneg hc0 hF0)
  have hR8 : R ^ 8 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
  have h4 : 4 * c ^ 2 * F * (CV * R ^ 8 * υ * h ^ 4 * (M3.boxMass X f + c * F)) =
      4 * (CV * υ * (c * F) * (M3.boxMass X f + c * F)) * R ^ 8 * h ^ 2 * (c * h ^ 2) := by ring
  rw [hch, mul_one] at h4
  have h5 : 0 ≤ CV * υ * (c * F) * (M3.boxMass X f + c * F) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCV.le hυ.le) (mul_nonneg hc0 hF0)) hbQ
  have h6 := mul_le_mul_of_nonneg_left hR8 (mul_nonneg h5 hh2.le)
  have h7 : 8 * CV * R ^ 1000 * υ * h ^ 2 * (c * F) * (M3.boxMass X f + c * F) =
      8 * (CV * υ * (c * F) * (M3.boxMass X f + c * F) * h ^ 2 * R ^ 1000) := by ring
  have h8 : 4 * (CV * υ * (c * F) * (M3.boxMass X f + c * F)) * R ^ 8 * h ^ 2 =
      4 * (CV * υ * (c * F) * (M3.boxMass X f + c * F) * h ^ 2 * R ^ 8) := by ring
  have h9 : 0 ≤ CV * υ * (c * F) * (M3.boxMass X f + c * F) * h ^ 2 * R ^ 8 :=
    mul_nonneg (mul_nonneg h5 hh2.le) (pow_nonneg (by linarith) _)
  rw [h7]
  rw [h4, h8] at h3
  linarith

end QD.M3Boxdrift
