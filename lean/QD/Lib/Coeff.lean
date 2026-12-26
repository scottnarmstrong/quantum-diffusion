module

public import QD.Lib.FamilyVariance
public import QD.Lib.MatrixBasics
public import QD.Lib.TransformLine
public import QD.Lib.ResidualAlgebra
public import QD.Defs.M3.Columns
public import QD.Defs.M3.Drift

/-!
# Concatenation norms and the coefficients of `𝒴`, `C°_{τ'}`, `𝒞_{τ'}` over a set of roots

Library module, moved from `QD.Proofs.Increments.{Family,Bounds,Point}` (Proposition 7.1 );
used by Lemma 10.7 (Step 1, (10.29)). The concatenation norm `√𝒱(B)` of a family of coefficients ((7.36))
with its rules for sums, products, transposes and diagonal families; bounds for the first and second derivatives of the centred
and comparison matrices; the noise and drift over a set of roots `𝒮` of `𝒴`, of `C°_{τ'}` and of `𝒞_{τ'}` at one time.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Coeff

open QD.Lib.FamilyVariance

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The concatenation norm of a family of square matrices. -/
noncomputable def cnorm (B : ι → Matrix n n ℂ) : ℝ :=
  √(familyVariance B)

lemma cnorm_nonneg (B : ι → Matrix n n ℂ) : 0 ≤ cnorm B :=
  Real.sqrt_nonneg _

lemma cnorm_eq [DecidableEq ι] (B : ι → Matrix n n ℂ) : cnorm B = max ‖row B‖ ‖col B‖ := by
  classical
  exact sqrt_familyVariance B

lemma familyVariance_le_of_cnorm {B : ι → Matrix n n ℂ} {c : ℝ} (h : cnorm B ≤ c) : familyVariance B ≤ c ^ 2 :=
  (Real.sqrt_le_iff.1 h).2

/-- `√𝒱(Z B Z') ≤ a σ b`. -/
lemma cnorm_mul_le {B : ι → Matrix n n ℂ} {Z Z' : Matrix n n ℂ} {a σ b : ℝ} (hZ : ‖Z‖ ≤ a) (hB : cnorm B ≤ σ)
    (hZ' : ‖Z'‖ ≤ b) : cnorm (fun i => Z * B i * Z') ≤ a * σ * b := by
  classical
  have ha : 0 ≤ a := (norm_nonneg _).trans hZ
  have hσ : 0 ≤ σ := (cnorm_nonneg _).trans hB
  refine (sqrt_familyVariance_mul_le B Z Z').trans ?_
  exact mul_le_mul (mul_le_mul hZ hB (cnorm_nonneg _) ha) hZ' (norm_nonneg _) (mul_nonneg ha hσ)

lemma cnorm_add_le (B B' : ι → Matrix n n ℂ) : cnorm (fun i => B i + B' i) ≤ cnorm B + cnorm B' := by
  classical
  have hr : row (fun i => B i + B' i) = row B + row B' := by
    ext a x
    simp [row]
  have hc : col (fun i => B i + B' i) = col B + col B' := by
    ext a x
    simp [col]
  rw [cnorm_eq, cnorm_eq, cnorm_eq, hr, hc]
  refine max_le ?_ ?_
  · exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma cnorm_neg (B : ι → Matrix n n ℂ) : cnorm (fun i => -B i) = cnorm B := by
  classical
  have hr : row (fun i => -B i) = -row B := by
    ext a x
    simp [row]
  have hc : col (fun i => -B i) = -col B := by
    ext a x
    simp [col]
  rw [cnorm_eq, cnorm_eq, hr, hc, norm_neg, norm_neg]

lemma cnorm_sub_le (B B' : ι → Matrix n n ℂ) : cnorm (fun i => B i - B' i) ≤ cnorm B + cnorm B' := by
  have h := cnorm_add_le B (fun i => -B' i)
  rw [cnorm_neg] at h
  simpa only [sub_eq_add_neg] using h

lemma cnorm_smul (c : ℂ) (B : ι → Matrix n n ℂ) : cnorm (fun i => c • B i) = ‖c‖ * cnorm B := by
  classical
  have hr : row (fun i => c • B i) = c • row B := by
    ext a x
    simp [row]
  have hc : col (fun i => c • B i) = c • col B := by
    ext a x
    simp [col]
  rw [cnorm_eq, cnorm_eq, hr, hc, norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]

lemma cnorm_transpose (B : ι → Matrix n n ℂ) : cnorm (fun i => (B i)ᵀ) = cnorm B := by
  classical
  unfold cnorm
  rw [familyVariance_transpose]

/-- `‖∑ B_ι Z B'_ι‖ ≤ a z b` from the concatenation norms. -/
lemma norm_sum_mul_le_of {B B' : ι → Matrix n n ℂ} {Z : Matrix n n ℂ} {a z b : ℝ} (hB : cnorm B ≤ a) (hZ : ‖Z‖ ≤ z)
    (hB' : cnorm B' ≤ b) : ‖∑ i, B i * Z * B' i‖ ≤ a * z * b := by
  classical
  have ha : 0 ≤ a := (cnorm_nonneg _).trans hB
  have hz : 0 ≤ z := (norm_nonneg _).trans hZ
  refine (norm_sum_mul_le B Z B').trans ?_
  exact mul_le_mul (mul_le_mul hB hZ (norm_nonneg _) ha) hB' (cnorm_nonneg _) (mul_nonneg ha hz)

/-- The concatenation norm from the two quadratic forms `∑ |B_ι v|²`, `∑ |B_ιᵗ v|²`. -/
lemma cnorm_le_of_forms {B : ι → Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℂ, ∑ i, M3.euclidNormSq (B i *ᵥ v) ≤ C * M3.euclidNormSq v)
    (h' : ∀ v : n → ℂ, ∑ i, M3.euclidNormSq ((B i)ᵀ *ᵥ v) ≤ C * M3.euclidNormSq v) : cnorm B ≤ √C := by
  classical
  rw [cnorm_eq]
  refine max_le ?_ ?_
  · rw [← Matrix.l2_opNorm_conjTranspose]
    refine norm_le_of_sum_sq _ _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt hC, Fintype.sum_prod_type]
    have e : ∀ (i : ι) (q : n), ‖((row B)ᴴ *ᵥ v) (i, q)‖ = ‖((B i)ᵀ *ᵥ star v) q‖ := by
      intro i q
      have h1 : ((row B)ᴴ *ᵥ v) (i, q) = star (((B i)ᵀ *ᵥ star v) q) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, row, Matrix.of_apply, star_sum, star_mul',
          Matrix.transpose_apply, Pi.star_apply, star_star]
      rw [h1, norm_star]
    simp only [e]
    refine (h' (star v)).trans_eq ?_
    simp only [M3.euclidNormSq, Pi.star_apply, norm_star]
  · refine norm_le_of_sum_sq _ _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt hC, Fintype.sum_prod_type]
    exact h v

/-- A diagonal family: its variance is at most the largest squared sum of the coefficients at a site. -/
lemma cnorm_diagonal_le {f : ι → n → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ∑ i, ‖f i x‖ ^ 2 ≤ C) :
    cnorm (fun i => Matrix.diagonal (f i)) ≤ √C := by
  have key : ∀ v : n → ℂ, ∑ i, M3.euclidNormSq (Matrix.diagonal (f i) *ᵥ v) ≤ C * M3.euclidNormSq v := by
    intro v
    simp only [M3.euclidNormSq, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
  refine cnorm_le_of_forms hC key fun v => ?_
  simpa only [Matrix.diagonal_transpose] using key v

/-- The norm of a diagonal matrix with entries bounded by `c`. -/
lemma norm_diagonal_le_of {d : n → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖d x‖ ≤ c) : ‖Matrix.diagonal d‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 h

omit [DecidableEq n] in
/-- Jensen for the rows of a stochastic matrix, summed over a family. -/
lemma sum_norm_sq_average_le {A : Matrix n n ℝ} (hnn : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y = 1)
    {f : ι → n → ℂ} {C : ℝ} (h : ∀ y, ∑ i, ‖f i y‖ ^ 2 ≤ C) (x : n) :
    ∑ i, ‖(cplx A *ᵥ f i) x‖ ^ 2 ≤ C := by
  have h1 : ∀ i, ‖(cplx A *ᵥ f i) x‖ ^ 2 ≤ ∑ y, A x y * ‖f i y‖ ^ 2 := by
    intro i
    have h2 : ‖(cplx A *ᵥ f i) x‖ ≤ ∑ y, A x y * ‖f i y‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      simp only [cplx, Matrix.map_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn x y)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun y => A x y * ‖f i y‖)
      (f := fun y => A x y) (g := fun y => A x y * ‖f i y‖ ^ 2) (fun y _ => hnn x y)
      (fun y _ => mul_nonneg (hnn x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    rwa [hrow x, one_mul] at h3
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm]
  have h4 : ∑ y, ∑ i, A x y * ‖f i y‖ ^ 2 ≤ ∑ y, A x y * C := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h y) (hnn x y)
  rwa [← Finset.sum_mul, hrow x, one_mul] at h4

end QD.Lib.Coeff

namespace QD.Lib.Coeff

open QD.Lib.TransformLine

variable {ι : Type*} [Fintype ι] {Λ : Finset (Fin 3 → ℤ)}

lemma norm_tr_le {A : Matrix Λ Λ ℂ} {a : ℝ} (h : ‖A‖ ≤ a) : ‖Aᵀ‖ ≤ a :=
  (Lib.MatrixBasics.norm_transpose_le_self A).trans h

lemma norm_mul_le_mul {A B : Matrix Λ Λ ℂ} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

/-- `√𝒱(Z B) ≤ a σ`. -/
lemma cnorm_left_le {B : ι → Matrix Λ Λ ℂ} {Z : Matrix Λ Λ ℂ} {a σ : ℝ} (hZ : ‖Z‖ ≤ a) (hB : cnorm B ≤ σ)
    (h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1) : cnorm (fun i => Z * B i) ≤ a * σ := by
  simpa only [Matrix.mul_one, mul_one] using cnorm_mul_le hZ hB h1

/-- `√𝒱(B Z) ≤ σ a`. -/
lemma cnorm_right_le {B : ι → Matrix Λ Λ ℂ} {Z : Matrix Λ Λ ℂ} {a σ : ℝ} (hZ : ‖Z‖ ≤ a) (hB : cnorm B ≤ σ)
    (h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1) : cnorm (fun i => B i * Z) ≤ σ * a := by
  simpa only [Matrix.one_mul, one_mul] using cnorm_mul_le h1 hB hZ

lemma norm_one_le : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le

/-- The noise of `C°`. -/
lemma cnorm_circ1_le {α : ℂ} {U B T : Matrix Λ Λ ℂ} {U₁ B₁ T₁ : ι → Matrix Λ Λ ℂ} {β σ : ℝ} (hβ : 1 ≤ β)
    (hU : ‖U‖ ≤ β) (hB : ‖B‖ ≤ β) (hT : ‖T‖ ≤ β) (hα : ‖α‖ ≤ β) (hU₁ : cnorm (fun i => (U₁ i)ᵀ) ≤ σ)
    (hB₁ : cnorm B₁ ≤ σ) (hT₁ : cnorm T₁ ≤ σ)
    (hD : cnorm (fun i => Matrix.diagonal ((T₁ i)ᵀ *ᵥ fun _ => 1)) ≤ σ) :
    cnorm (fun i => circ1 α U B T (U₁ i) (B₁ i) (T₁ i)) ≤ 4 * β ^ 2 * σ := by
  have hσ : 0 ≤ σ := (cnorm_nonneg _).trans hB₁
  have h1 : cnorm (fun i => (U₁ i)ᵀ * B * T) ≤ σ * β * β :=
    cnorm_right_le hT (cnorm_right_le hB hU₁ norm_one_le) norm_one_le
  have h2 : cnorm (fun i => Uᵀ * B₁ i * T) ≤ β * σ * β := cnorm_mul_le (norm_tr_le hU) hB₁ hT
  have h3 : cnorm (fun i => Uᵀ * B * T₁ i) ≤ β * β * σ :=
    cnorm_left_le (norm_mul_le_mul (norm_tr_le hU) hB) hT₁ norm_one_le
  have h4 : cnorm (fun i => α • Matrix.diagonal ((T₁ i)ᵀ *ᵥ fun _ => 1)) ≤ β * σ := by
    rw [cnorm_smul]
    exact mul_le_mul hα hD (cnorm_nonneg _) (zero_le_one.trans hβ)
  have h5 : β * σ ≤ β ^ 2 * σ := mul_le_mul_of_nonneg_right (le_self_pow₀ hβ two_ne_zero) hσ
  unfold circ1
  refine (cnorm_sub_le _ _).trans ?_
  refine (add_le_add (cnorm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (cnorm_sub_le _ _) le_rfl) le_rfl).trans ?_
  linear_combination h1 + h2 + h3 + h4 + h5

/-- One term of the drift of `C°` from the drift of the state. -/
lemma norm_circ1_le {α : ℂ} {U B T U₁ B₁ T₁ : Matrix Λ Λ ℂ} {β δ : ℝ} (hβ : 1 ≤ β)
    (hU : ‖U‖ ≤ β) (hB : ‖B‖ ≤ β) (hT : ‖T‖ ≤ β) (hα : ‖α‖ ≤ β) (hU₁ : ‖U₁‖ ≤ δ) (hB₁ : ‖B₁‖ ≤ δ) (hT₁ : ‖T₁‖ ≤ δ)
    (hD : ‖Matrix.diagonal (T₁ᵀ *ᵥ fun _ => 1)‖ ≤ δ) : ‖circ1 α U B T U₁ B₁ T₁‖ ≤ 4 * β ^ 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB₁
  have h1 : ‖U₁ᵀ * B * T‖ ≤ δ * β * β := norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hU₁) hB) hT
  have h2 : ‖Uᵀ * B₁ * T‖ ≤ β * δ * β := norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hU) hB₁) hT
  have h3 : ‖Uᵀ * B * T₁‖ ≤ β * β * δ := norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hU) hB) hT₁
  have h4 : ‖α • Matrix.diagonal (T₁ᵀ *ᵥ fun _ => 1)‖ ≤ β * δ := by
    rw [norm_smul]
    exact mul_le_mul hα hD (norm_nonneg _) (zero_le_one.trans hβ)
  have h5 : β * δ ≤ β ^ 2 * δ := mul_le_mul_of_nonneg_right (le_self_pow₀ hβ two_ne_zero) hδ
  unfold circ1
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
  linear_combination h1 + h2 + h3 + h4 + h5

/-- The quadratic terms of the drift of `C°`. -/
lemma norm_sum_circ2_le {U B T : Matrix Λ Λ ℂ} {U₁ B₁ T₁ : ι → Matrix Λ Λ ℂ} {β σ : ℝ}
    (hU : ‖U‖ ≤ β) (hB : ‖B‖ ≤ β) (hT : ‖T‖ ≤ β) (hU₁ : cnorm (fun i => (U₁ i)ᵀ) ≤ σ)
    (hB₁ : cnorm B₁ ≤ σ) (hT₁ : cnorm T₁ ≤ σ) :
    ‖∑ i, circ2 U B T (U₁ i) (B₁ i) (T₁ i)‖ ≤ 3 * β * σ ^ 2 := by
  have h1 : ‖∑ i, (U₁ i)ᵀ * B * T₁ i‖ ≤ σ * β * σ := norm_sum_mul_le_of hU₁ hB hT₁
  have h2 : ‖∑ i, (U₁ i)ᵀ * 1 * (B₁ i * T)‖ ≤ σ * 1 * (σ * β) :=
    norm_sum_mul_le_of hU₁ norm_one_le (cnorm_right_le hT hB₁ norm_one_le)
  have h3 : ‖∑ i, (Uᵀ * B₁ i) * 1 * T₁ i‖ ≤ (β * σ) * 1 * σ :=
    norm_sum_mul_le_of (cnorm_left_le (norm_tr_le hU) hB₁ norm_one_le) norm_one_le hT₁
  have e : ∑ i, circ2 U B T (U₁ i) (B₁ i) (T₁ i) =
      ∑ i, (U₁ i)ᵀ * B * T₁ i - ∑ i, (U₁ i)ᵀ * 1 * (B₁ i * T) - ∑ i, (Uᵀ * B₁ i) * 1 * T₁ i := by
    simp only [circ2, Finset.sum_sub_distrib, Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  linear_combination h1 + h2 + h3

/-- The noise of `𝒞`. -/
lemma cnorm_comp1_le {T F R Z : Matrix Λ Λ ℂ} {T₁ N₁ : ι → Matrix Λ Λ ℂ} {β σ : ℝ} (hβ : 1 ≤ β)
    (hT : ‖T‖ ≤ β) (hF : ‖F‖ ≤ β) (hR : ‖R‖ ≤ β) (hZ : ‖Z‖ ≤ β) (hT₁ : cnorm T₁ ≤ σ) (hN₁ : cnorm N₁ ≤ σ) :
    cnorm (fun i => comp1 T F (T₁ i) (-(R * N₁ i * Z))) ≤ 3 * β ^ 4 * σ := by
  have hσ : 0 ≤ σ := (cnorm_nonneg _).trans hT₁
  have hT₁t : cnorm (fun i => (T₁ i)ᵀ) ≤ σ := (cnorm_transpose _).le.trans hT₁
  have h1 : cnorm (fun i => (T₁ i)ᵀ * F * T) ≤ σ * β * β :=
    cnorm_right_le hT (cnorm_right_le hF hT₁t norm_one_le) norm_one_le
  have h2 : cnorm (fun i => Tᵀ * (R * N₁ i * Z)) ≤ β * (β * σ * β) :=
    cnorm_left_le (norm_tr_le hT) (cnorm_mul_le hR hN₁ hZ) norm_one_le
  have h3 : cnorm (fun i => Tᵀ * F * T₁ i) ≤ β * β * σ :=
    cnorm_left_le (norm_mul_le_mul (norm_tr_le hT) hF) hT₁ norm_one_le
  have h4 : β ^ 2 * σ ≤ β ^ 4 * σ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ (by norm_num)) hσ
  have h5 : β ^ 3 * σ ≤ β ^ 4 * σ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ (by norm_num)) hσ
  have e : (fun i => comp1 T F (T₁ i) (-(R * N₁ i * Z))) =
      fun i => (T₁ i)ᵀ * F * T - Tᵀ * (R * N₁ i * Z) * T + Tᵀ * F * T₁ i := by
    funext i
    simp only [comp1, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  have h2' : cnorm (fun i => Tᵀ * (R * N₁ i * Z) * T) ≤ β * (β * σ * β) * β :=
    cnorm_right_le hT h2 norm_one_le
  rw [e]
  refine (cnorm_add_le _ _).trans ?_
  refine (add_le_add (cnorm_sub_le _ _) le_rfl).trans ?_
  linear_combination h1 + h2' + h3 + 2 * h4

/-- One term of the drift of `𝒞` from the drift of the state. -/
lemma norm_comp1_le {T F R Z T₁ N₁ : Matrix Λ Λ ℂ} {β δ : ℝ} (hβ : 1 ≤ β)
    (hT : ‖T‖ ≤ β) (hF : ‖F‖ ≤ β) (hR : ‖R‖ ≤ β) (hZ : ‖Z‖ ≤ β) (hT₁ : ‖T₁‖ ≤ δ) (hN₁ : ‖N₁‖ ≤ δ) :
    ‖comp1 T F T₁ (-(R * N₁ * Z))‖ ≤ 3 * β ^ 4 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hT₁
  have h1 : ‖T₁ᵀ * F * T‖ ≤ δ * β * β := norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hT₁) hF) hT
  have h2 : ‖Tᵀ * (R * N₁ * Z) * T‖ ≤ β * (β * δ * β) * β :=
    norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hT) (norm_mul_le_mul (norm_mul_le_mul hR hN₁) hZ)) hT
  have h3 : ‖Tᵀ * F * T₁‖ ≤ β * β * δ := norm_mul_le_mul (norm_mul_le_mul (norm_tr_le hT) hF) hT₁
  have h4 : β ^ 2 * δ ≤ β ^ 4 * δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ (by norm_num)) hδ
  have e : comp1 T F T₁ (-(R * N₁ * Z)) = T₁ᵀ * F * T - Tᵀ * (R * N₁ * Z) * T + Tᵀ * F * T₁ := by
    simp only [comp1, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  rw [e]
  refine (norm_add_le_of_le (norm_sub_le_of_le h1 h2) h3).trans ?_
  linarith only [h4]

/-- The quadratic terms of the drift of `𝒞`. -/
lemma norm_sum_comp2_le {T F R Z W : Matrix Λ Λ ℂ} {T₁ N₁ : ι → Matrix Λ Λ ℂ} {β σ : ℝ} (hβ : 1 ≤ β)
    (hT : ‖T‖ ≤ β) (hF : ‖F‖ ≤ β) (hR : ‖R‖ ≤ β) (hZ : ‖Z‖ ≤ β) (hW : ‖W‖ ≤ β) (hT₁ : cnorm T₁ ≤ σ)
    (hN₁ : cnorm N₁ ≤ σ) :
    ‖∑ i, comp2 T F (T₁ i) (-(R * N₁ i * Z)) ((2 : ℝ) • (R * N₁ i * W * N₁ i * Z))‖ ≤ 8 * β ^ 5 * σ ^ 2 := by
  have hT₁t : cnorm (fun i => (T₁ i)ᵀ) ≤ σ := (cnorm_transpose _).le.trans hT₁
  have h1 : ‖∑ i, (T₁ i)ᵀ * R * (N₁ i * Z * T)‖ ≤ σ * β * (σ * β * β) :=
    norm_sum_mul_le_of hT₁t hR (cnorm_right_le hT (cnorm_right_le hZ hN₁ norm_one_le) norm_one_le)
  have h2 : ‖∑ i, (T₁ i)ᵀ * F * T₁ i‖ ≤ σ * β * σ := norm_sum_mul_le_of hT₁t hF hT₁
  have h3 : ‖∑ i, (Tᵀ * R * N₁ i) * Z * T₁ i‖ ≤ (β * β * σ) * β * σ :=
    norm_sum_mul_le_of (cnorm_left_le (norm_mul_le_mul (norm_tr_le hT) hR) hN₁ norm_one_le) hZ hT₁
  have h4 : ‖∑ i, (Tᵀ * R * N₁ i) * W * (N₁ i * Z * T)‖ ≤ (β * β * σ) * β * (σ * β * β) :=
    norm_sum_mul_le_of (cnorm_left_le (norm_mul_le_mul (norm_tr_le hT) hR) hN₁ norm_one_le) hW
      (cnorm_right_le hT (cnorm_right_le hZ hN₁ norm_one_le) norm_one_le)
  have h5 : β * σ ^ 2 ≤ β ^ 5 * σ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (sq_nonneg _)
  have h6 : β ^ 3 * σ ^ 2 ≤ β ^ 5 * σ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ (by norm_num)) (sq_nonneg _)
  have e : ∑ i, comp2 T F (T₁ i) (-(R * N₁ i * Z)) ((2 : ℝ) • (R * N₁ i * W * N₁ i * Z)) =
      (2 : ℝ) • (-(∑ i, (T₁ i)ᵀ * R * (N₁ i * Z * T)) + ∑ i, (T₁ i)ᵀ * F * T₁ i -
        ∑ i, (Tᵀ * R * N₁ i) * Z * T₁ i) + (2 : ℝ) • ∑ i, (Tᵀ * R * N₁ i) * W * (N₁ i * Z * T) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comp2, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  have h7 : ‖-(∑ i, (T₁ i)ᵀ * R * (N₁ i * Z * T)) + ∑ i, (T₁ i)ᵀ * F * T₁ i - ∑ i, (Tᵀ * R * N₁ i) * Z * T₁ i‖ ≤
      σ * β * (σ * β * β) + σ * β * σ + (β * β * σ) * β * σ :=
    norm_sub_le_of_le (norm_add_le_of_le ((norm_neg _).le.trans h1) h2) h3
  have h8 : ∀ (A B : Matrix Λ Λ ℂ) (a b : ℝ), ‖A‖ ≤ a → ‖B‖ ≤ b → ‖(2 : ℝ) • A + (2 : ℝ) • B‖ ≤ 2 * a + 2 * b := by
    intro A B a b hA hB
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_smul, Real.norm_ofNat]
      linarith
    · rw [norm_smul, Real.norm_ofNat]
      linarith
  rw [e]
  refine (h8 _ _ _ _ h7 h4).trans ?_
  linear_combination 2 * h5 + 4 * h6

end QD.Lib.Coeff

namespace QD.Lib.Coeff

open QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The family of the directions of `𝒮`, the others set to zero. -/
@[expose] def onRoots {α : Type*} [Zero α] (𝒮 : Finset (Root Λ)) (f : CubeDirection Λ M → α) :
    CubeDirection Λ M → α :=
  fun ι => if ι.root ∈ 𝒮 then f ι else 0

lemma sum_directionSet {α : Type*} [AddCommMonoid α] (𝒮 : Finset (Root Λ)) (f : CubeDirection Λ M → α) :
    ∑ b ∈ 𝒮, ∑ ι ∈ M7.directionSet b, f ι = ∑ ι, onRoots 𝒮 f ι := by
  have h : ∀ b : Root Λ, ∑ ι ∈ M7.directionSet b, f ι = ∑ ι : CubeDirection Λ M, if ι.root = b then f ι else 0 :=
    fun b => Finset.sum_filter _ _
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_ite_eq]
  rfl

/-! ### The continuation -/

lemma cnorm_contNoise_le {S : Matrix Λ Λ ℝ} {t s' σ : ℝ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {𝒮 : Finset (Root Λ)} (h1 : ‖contFactorLeft S (s' - t) (twoRes G₁ G₂)‖ ≤ 8)
    (h2 : ‖contFactorRight S (s' - t) (twoRes G₁ G₂)‖ ≤ 8) (hN : cnorm (onRoots 𝒮 (pairNoise S t G₁ G₂)) ≤ σ) :
    cnorm (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂)) ≤ 64 * σ := by
  have e : onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) = fun ι => contFactorLeft S (s' - t) (twoRes G₁ G₂) *
      onRoots 𝒮 (pairNoise S t G₁ G₂) ι * contFactorRight S (s' - t) (twoRes G₁ G₂) := by
    funext ι
    unfold onRoots M7.contNoise
    split_ifs
    · rfl
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [e]
  refine (cnorm_mul_le h1 hN h2).trans (le_of_eq ?_)
  ring

lemma norm_contDrift_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hSn : ‖cplx S‖ ≤ 1) {t s' σ r : ℝ} (hts : t ≤ s') {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {𝒮 : Finset (Root Λ)} (h1 : ‖contFactorLeft S (s' - t) (twoRes G₁ G₂)‖ ≤ 8)
    (h2 : ‖contFactorRight S (s' - t) (twoRes G₁ G₂)‖ ≤ 8) (hN : cnorm (onRoots 𝒮 (pairNoise S t G₁ G₂)) ≤ σ)
    (hres : ‖M3.residualDrift S t G₁ G₂ 𝒮‖ ≤ r) :
    ‖∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ 64 * (r + (s' - t) * (8 * σ ^ 2)) := by
  set Y1 := contFactorLeft S (s' - t) (twoRes G₁ G₂) with hY1
  set Y2 := contFactorRight S (s' - t) (twoRes G₁ G₂) with hY2
  set N := pairNoise S t G₁ G₂ (Λ := Λ) (M := M) with hNdef
  have e : ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b =
      Y1 * (M3.residualDrift S t G₁ G₂ 𝒮 +
        ((s' - t : ℝ) : ℂ) • ∑ ι, onRoots 𝒮 N ι * (cplx S * Y1) * onRoots 𝒮 N ι) * Y2 := by
    have h3 : ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b =
        Y1 * (∑ b ∈ 𝒮, pairRootDrift S t G₁ G₂ b +
          ((s' - t : ℝ) : ℂ) • ∑ b ∈ 𝒮, ∑ ι ∈ M7.directionSet b, N ι * cplx S * Y1 * N ι) * Y2 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul]
      rfl
    have h6 : ∀ ι, onRoots 𝒮 (fun ι => N ι * cplx S * Y1 * N ι) ι =
        onRoots 𝒮 N ι * (cplx S * Y1) * onRoots 𝒮 N ι := by
      intro ι
      unfold onRoots
      split_ifs
      · simp only [Matrix.mul_assoc]
      · rw [Matrix.zero_mul, Matrix.zero_mul]
    rw [h3, Lib.ResidualAlgebra.sum_pairRootDrift S hS0 hsymm, sum_directionSet]
    simp only [h6]
  have hδ : 0 ≤ s' - t := sub_nonneg.2 hts
  have h4 : ‖∑ ι, onRoots 𝒮 N ι * (cplx S * Y1) * onRoots 𝒮 N ι‖ ≤ σ * 8 * σ := by
    refine norm_sum_mul_le_of hN ?_ hN
    have := norm_mul_le_mul hSn h1
    rwa [one_mul] at this
  have h5 : ‖M3.residualDrift S t G₁ G₂ 𝒮 +
      ((s' - t : ℝ) : ℂ) • ∑ ι, onRoots 𝒮 N ι * (cplx S * Y1) * onRoots 𝒮 N ι‖ ≤ r + (s' - t) * (8 * σ ^ 2) := by
    refine norm_add_le_of_le hres ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) hδ
    ring
  rw [e]
  refine (norm_mul_le_mul (norm_mul_le_mul h1 h5) h2).trans (le_of_eq ?_)
  ring

/-! ### The trace field -/

lemma sq_norm_traceGap_le (a b : ℂ) : ‖(a - b) / (2 * Complex.I)‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h : ‖(a - b) / (2 * Complex.I)‖ = ‖a - b‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rw [h]
  have h1 := norm_sub_le a b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linear_combination (1 / 4 : ℝ) * h2 + (1 / 4 : ℝ) * sq_nonneg (‖a‖ - ‖b‖)

/-- The diagonal family of the noise of `v`. -/
lemma sum_norm_sq_traceGapNoise_le {S : Matrix Λ Λ ℝ} {t c : ℝ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {𝒮 : Finset (Root Λ)} (x : Λ)
    (h1 : ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₁ (direction S ι)) ι x‖ ^ 2 ≤ c)
    (h2 : ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2 ≤ c) :
    ∑ ι, ‖onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι x‖ ^ 2 ≤ c := by
  have key : ∀ ι : CubeDirection Λ M, ‖onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι x‖ ^ 2 ≤
      (‖onRoots 𝒮 (fun ι => traceCoeff S t G₁ (direction S ι)) ι x‖ ^ 2 +
        ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2) / 2 := by
    intro ι
    unfold onRoots
    split_ifs
    · exact sq_norm_traceGap_le _ _
    · simp
  refine (Finset.sum_le_sum fun ι _ => key ι).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

lemma norm_traceGapDrift_le {S : Matrix Λ Λ ℝ} {t c : ℝ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {𝒮 : Finset (Root Λ)} (x : Λ) (h1 : ‖M3.traceDriftOn S t G₁ 𝒮 x‖ ≤ c) (h2 : ‖M3.traceDriftOn S t G₂ 𝒮 x‖ ≤ c) :
    ‖(∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b) x‖ ≤ c := by
  have e : (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b) x =
      (M3.traceDriftOn S t G₁ 𝒮 x - M3.traceDriftOn S t G₂ 𝒮 x) / (2 * Complex.I) := by
    rw [← Lib.ResidualAlgebra.sum_rootTraceDrift S t G₁, ← Lib.ResidualAlgebra.sum_rootTraceDrift S t G₂,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
    rfl
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h := norm_sub_le_of_le h1 h2
  linarith

/-! ### `C°_{τ'}` and `𝒞_{τ'}` -/

/-- The drifts over a set of roots of a function of the state. -/
lemma sum_itoRootDrift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : E → F) (p : E) (d : Root Λ → E) (q : CubeDirection Λ M → E) (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, M7.itoRootDrift Φ p (d b) (M7.directionSet b) q =
      fderiv ℝ Φ p (∑ b ∈ 𝒮, d b) +
        (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ Φ) p (onRoots 𝒮 q ι) (onRoots 𝒮 q ι) := by
  unfold M7.itoRootDrift
  rw [Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum, sum_directionSet]
  congr 3
  funext ι
  unfold onRoots
  split_ifs
  · rfl
  · rw [map_zero]

/-- The noise of the state `(v, 𝒴)` in the directions of `𝒮`. -/
lemma onRoots_contPointNoise (S : Matrix Λ Λ ℝ) (t s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) (ι : CubeDirection Λ M) :
    onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι =
      (onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι, Matrix.of.symm (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι)) := by
  unfold onRoots M7.contPointNoise
  split_ifs
  · rfl
  · rfl

lemma sum_contPointRootDrift (S : Matrix Λ Λ ℝ) (t s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) :
    ∑ b ∈ 𝒮, M7.contPointRootDrift S t s' G₁ G₂ b =
      (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b,
        Matrix.of.symm (∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b)) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    funext x y
    change (∑ b ∈ 𝒮, Matrix.of.symm (M7.contRootDrift S t s' G₁ G₂ b)) x y =
      (∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b) x y
    rw [Matrix.sum_apply, Finset.sum_apply, Finset.sum_apply]
    rfl

/-- The noise and drift of `C°_{τ'}` at one time. -/
lemma centred_bounds {S Q₀ : Matrix Λ Λ ℝ} {Q : Matrix Λ Λ ℂ} (hQ : Q = cplx Q₀) (hSn : ‖cplx S‖ ≤ 1)
    {Δ vStar : ℂ} {t s' β σ δ : ℝ} (hβ : 1 ≤ β)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒮 : Finset (Root Λ)}
    (hU : ‖facU S Q (1 - s') Δ vStar (M7.contPoint S t s' G₁ G₂)‖ ≤ β)
    (hB : ‖facB S (1 - s') (M7.contPoint S t s' G₁ G₂)‖ ≤ β)
    (hT : ‖transformT Q (1 - s') Δ vStar (M7.contPoint S t s' G₁ G₂).1‖ ≤ β)
    (hα : ‖alphaTau (1 - s') Δ vStar‖ ≤ β)
    (hT₁ : cnorm (fun ι => tOne Q (1 - s') Δ vStar (onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι)) ≤ σ)
    (hD : cnorm (fun ι => Matrix.diagonal
      ((tOne Q (1 - s') Δ vStar (onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι))ᵀ *ᵥ fun _ => 1)) ≤ σ)
    (hB₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι * cplx S)) ≤ σ)
    (hdT : ‖tOne Q (1 - s') Δ vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b)‖ ≤ δ)
    (hdD : ‖Matrix.diagonal
      ((tOne Q (1 - s') Δ vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b))ᵀ *ᵥ fun _ => 1)‖ ≤ δ)
    (hdB : ‖((1 - s' : ℝ) : ℂ) • ((∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b) * cplx S)‖ ≤ δ) :
    cnorm (onRoots 𝒮 (M7.centredCircNoise S Q Δ vStar t s' G₁ G₂)) ≤ 4 * β ^ 2 * σ ∧
      ‖∑ b ∈ 𝒮, M7.centredCircRootDrift S Q Δ vStar t s' G₁ G₂ b‖ ≤ 4 * β ^ 2 * δ + 3 * β * σ ^ 2 := by
  subst hQ
  set p := M7.contPoint S t s' G₁ G₂ with hp
  set τ := 1 - s' with hτ
  have hf := fun q => fderiv_centredCircMap S (cplx Q₀) τ Δ vStar p q
  have hSn' : ‖(cplx S)ᵀ‖ ≤ 1 := norm_tr_le hSn
  -- the families
  set qv := onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) (Λ := Λ) (M := M) with hqv
  set Yq := onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) (Λ := Λ) (M := M) with hYq
  have hU₁ : cnorm (fun ι => (cplx S * tOne (cplx Q₀) τ Δ vStar (qv ι))ᵀ) ≤ σ := by
    have h1 : cnorm (fun ι => (tOne (cplx Q₀) τ Δ vStar (qv ι))ᵀ) ≤ σ := (cnorm_transpose _).le.trans hT₁
    have h2 := cnorm_right_le hSn' h1 norm_one_le
    rw [mul_one] at h2
    simpa only [Matrix.transpose_mul] using h2
  have hnoise : onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G₁ G₂) = fun ι =>
      circ1 (alphaTau τ Δ vStar) (facU S (cplx Q₀) τ Δ vStar p) (facB S τ p) (transformT (cplx Q₀) τ Δ vStar p.1)
        (cplx S * tOne (cplx Q₀) τ Δ vStar (qv ι)) ((τ : ℂ) • (Yq ι * cplx S))
        (tOne (cplx Q₀) τ Δ vStar (qv ι)) := by
    funext ι
    have h1 : onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G₁ G₂) ι =
        Matrix.of (fderiv ℝ (M7.centredCircMap S (cplx Q₀) τ Δ vStar) p
          (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι)) := by
      unfold onRoots
      split_ifs
      · rfl
      · rw [map_zero]
        rfl
    rw [h1, (hf _).1, onRoots_contPointNoise]
    rfl
  constructor
  · rw [hnoise]
    exact cnorm_circ1_le hβ hU hB hT hα hU₁ hB₁ hT₁ hD
  set dv := ∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b with hdv
  set dY := ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b with hdY
  have hdrift : ∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b =
      circ1 (alphaTau τ Δ vStar) (facU S (cplx Q₀) τ Δ vStar p) (facB S τ p) (transformT (cplx Q₀) τ Δ vStar p.1)
        (cplx S * tOne (cplx Q₀) τ Δ vStar dv) ((τ : ℂ) • (dY * cplx S)) (tOne (cplx Q₀) τ Δ vStar dv) +
      ∑ ι, circ2 (facU S (cplx Q₀) τ Δ vStar p) (facB S τ p) (transformT (cplx Q₀) τ Δ vStar p.1)
        (cplx S * tOne (cplx Q₀) τ Δ vStar (qv ι)) ((τ : ℂ) • (Yq ι * cplx S))
        (tOne (cplx Q₀) τ Δ vStar (qv ι)) := by
    have h1 : ∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b =
        ofL (∑ b ∈ 𝒮, M7.itoRootDrift (M7.centredCircMap S (cplx Q₀) τ Δ vStar) p
          (M7.contPointRootDrift S t s' G₁ G₂ b) (M7.directionSet b) (M7.contPointNoise S t s' G₁ G₂)) := by
      rw [map_sum]
      rfl
    have h2 : ∀ ι : CubeDirection Λ M, fderiv ℝ (fderiv ℝ (M7.centredCircMap S (cplx Q₀) τ Δ vStar)) p
        (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι) (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι) =
        (2 : ℝ) • ofSymmL (circ2 (facU S (cplx Q₀) τ Δ vStar p) (facB S τ p) (transformT (cplx Q₀) τ Δ vStar p.1)
          (cplx S * tOne (cplx Q₀) τ Δ vStar (qv ι)) ((τ : ℂ) • (Yq ι * cplx S))
          (tOne (cplx Q₀) τ Δ vStar (qv ι))) := by
      intro ι
      rw [(hf _).2, onRoots_contPointNoise]
      rfl
    have h3 : fderiv ℝ (M7.centredCircMap S (cplx Q₀) τ Δ vStar) p
        (∑ b ∈ 𝒮, M7.contPointRootDrift S t s' G₁ G₂ b) =
        ofSymmL (circ1 (alphaTau τ Δ vStar) (facU S (cplx Q₀) τ Δ vStar p) (facB S τ p)
          (transformT (cplx Q₀) τ Δ vStar p.1) (cplx S * tOne (cplx Q₀) τ Δ vStar dv) ((τ : ℂ) • (dY * cplx S))
          (tOne (cplx Q₀) τ Δ vStar dv)) := by
      rw [sum_contPointRootDrift, (hf _).1]
      rfl
    rw [h1, sum_itoRootDrift, h3]
    simp only [h2]
    rw [← Finset.smul_sum, smul_smul, one_div_mul_cancel two_ne_zero, one_smul, ← map_sum, ← map_add]
    rfl
  rw [hdrift]
  refine norm_add_le_of_le ?_ (norm_sum_circ2_le hU hB hT hU₁ hB₁ hT₁)
  refine norm_circ1_le hβ hU hB hT hα ?_ hdB hdT hdD
  have := norm_mul_le_mul hSn hdT
  rwa [one_mul] at this

/-- The noise and drift of `𝒞_{τ'}` at one time. -/
lemma comparison_bounds {S Q₀ : Matrix Λ Λ ℝ} {Q : Matrix Λ Λ ℂ} (hQ : Q = cplx Q₀) {Δ vStar : ℂ}
    {t s' β σ δ : ℝ} (hβ : 1 ≤ β) {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒮 : Finset (Root Λ)}
    (hM : IsUnit (facM S (1 - s') (M7.contPoint S t s' G₁ G₂)))
    (hR : ‖(facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹‖ ≤ β)
    (hF : ‖facF S (1 - s') (M7.contPoint S t s' G₁ G₂)‖ ≤ β)
    (hZ : ‖1 - (1 - cplx S) * ((facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹ *
      (((1 - s' : ℝ) : ℂ) • Matrix.of (M7.contPoint S t s' G₁ G₂).2))‖ ≤ β)
    (hW : ‖(1 - cplx S) * (facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹‖ ≤ β)
    (hT : ‖transformT Q (1 - s') Δ vStar (M7.contPoint S t s' G₁ G₂).1‖ ≤ β)
    (hT₁ : cnorm (fun ι => tOne Q (1 - s') Δ vStar (onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι)) ≤ σ)
    (hN₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι) ≤ σ)
    (hdT : ‖tOne Q (1 - s') Δ vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b)‖ ≤ δ)
    (hdN : ‖((1 - s' : ℝ) : ℂ) • ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ δ) :
    cnorm (onRoots 𝒮 (M7.comparisonNoise S Q Δ vStar t s' G₁ G₂)) ≤ 3 * β ^ 4 * σ ∧
      ‖∑ b ∈ 𝒮, M7.comparisonRootDrift S Q Δ vStar t s' G₁ G₂ b‖ ≤ 3 * β ^ 4 * δ + 4 * β ^ 5 * σ ^ 2 := by
  subst hQ
  set p := M7.contPoint S t s' G₁ G₂ with hp
  set τ := 1 - s' with hτ
  have hf := fun q => fderiv_comparisonMap S (cplx Q₀) τ Δ vStar (p := p) q hM
  set qv := onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) (Λ := Λ) (M := M) with hqv
  set Yq := onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) (Λ := Λ) (M := M) with hYq
  set T := transformT (cplx Q₀) τ Δ vStar p.1 with hTdef
  set F := facF S τ p with hFdef
  set R := (facM S τ p)⁻¹ with hRdef
  set Z := 1 - (1 - cplx S) * (R * ((τ : ℂ) • Matrix.of p.2)) with hZdef
  set W := (1 - cplx S) * R with hWdef
  have hF1 : ∀ (v : Λ → ℂ) (Y : Matrix Λ Λ ℂ),
      facF1 S τ p (v, Matrix.of.symm Y) = -(R * ((τ : ℂ) • Y) * Z) := fun v Y => rfl
  have hF2 : ∀ (v : Λ → ℂ) (Y : Matrix Λ Λ ℂ),
      facF2 S τ p (v, Matrix.of.symm Y) = (2 : ℝ) • (R * ((τ : ℂ) • Y) * W * ((τ : ℂ) • Y) * Z) := fun v Y => rfl
  have hnoise : onRoots 𝒮 (M7.comparisonNoise S (cplx Q₀) Δ vStar t s' G₁ G₂) = fun ι =>
      comp1 T F (tOne (cplx Q₀) τ Δ vStar (qv ι)) (-(R * ((τ : ℂ) • Yq ι) * Z)) := by
    funext ι
    have h1 : onRoots 𝒮 (M7.comparisonNoise S (cplx Q₀) Δ vStar t s' G₁ G₂) ι =
        Matrix.of (fderiv ℝ (M7.comparisonMap S (cplx Q₀) τ Δ vStar) p
          (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι)) := by
      unfold onRoots
      split_ifs
      · rfl
      · rw [map_zero]
        rfl
    rw [h1, (hf _).1, onRoots_contPointNoise, hF1]
    rfl
  constructor
  · rw [hnoise]
    exact cnorm_comp1_le hβ hT hF hR hZ hT₁ hN₁
  set dv := ∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b with hdv
  set dY := ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b with hdY
  set c2 : CubeDirection Λ M → Matrix Λ Λ ℂ := fun ι =>
    comp2 T F (tOne (cplx Q₀) τ Δ vStar (qv ι)) (-(R * ((τ : ℂ) • Yq ι) * Z))
      ((2 : ℝ) • (R * ((τ : ℂ) • Yq ι) * W * ((τ : ℂ) • Yq ι) * Z)) with hc2
  have hdrift : ∑ b ∈ 𝒮, M7.comparisonRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b =
      comp1 T F (tOne (cplx Q₀) τ Δ vStar dv) (-(R * ((τ : ℂ) • dY) * Z)) + (1 / 2 : ℝ) • ∑ ι, c2 ι := by
    have h1 : ∑ b ∈ 𝒮, M7.comparisonRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b =
        ofL (∑ b ∈ 𝒮, M7.itoRootDrift (M7.comparisonMap S (cplx Q₀) τ Δ vStar) p
          (M7.contPointRootDrift S t s' G₁ G₂ b) (M7.directionSet b) (M7.contPointNoise S t s' G₁ G₂)) := by
      rw [map_sum]
      rfl
    have h2 : ∀ ι : CubeDirection Λ M, fderiv ℝ (fderiv ℝ (M7.comparisonMap S (cplx Q₀) τ Δ vStar)) p
        (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι) (onRoots 𝒮 (M7.contPointNoise S t s' G₁ G₂) ι) =
        ofSymmL (c2 ι) := by
      intro ι
      rw [(hf _).2, onRoots_contPointNoise, hF1, hF2]
      rfl
    have h3 : fderiv ℝ (M7.comparisonMap S (cplx Q₀) τ Δ vStar) p
        (∑ b ∈ 𝒮, M7.contPointRootDrift S t s' G₁ G₂ b) =
        ofSymmL (comp1 T F (tOne (cplx Q₀) τ Δ vStar dv) (-(R * ((τ : ℂ) • dY) * Z))) := by
      rw [sum_contPointRootDrift, (hf _).1, hF1]
      rfl
    rw [h1, sum_itoRootDrift, h3]
    simp only [h2]
    rw [← map_sum, ← map_smul, ← map_add]
    rfl
  rw [hdrift]
  refine norm_add_le_of_le (norm_comp1_le hβ hT hF hR hZ hdT hdN) ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := norm_sum_comp2_le (T₁ := fun ι => tOne (cplx Q₀) τ Δ vStar (qv ι))
    (N₁ := fun ι => (τ : ℂ) • Yq ι) hβ hT hF hR hZ hW hT₁ hN₁
  linear_combination (1 / 2 : ℝ) * h

end QD.Lib.Coeff
