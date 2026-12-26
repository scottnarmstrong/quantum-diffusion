module

public import QD.Lib.Eigenbasis

/-!
# Step 2 of Lemma 13.9: the Euclidean norm of a row of `𝒫^m`

"Let `ξᵢ` be the row `y` of `𝒫ⁱ`. Split `X_{s₁}` into its reference and the error bounded in operator norm by `μh(s₁)²`. The walk
bound and `‖ξᵢ‖₁ ≤ R⁴` give `‖ξ_{i+1}‖₂ ≤ μ‖ξᵢ‖₂ + CR⁴h(s₁)^{-3/2}`, `‖ξ_m‖₂ ≤ CR⁴h(s₁)^{-3/2}`."

With `𝒫 = δ(K + D)S` (`K` the reference, `D` the error, `δ = s' - s₁ ≤ h(s₁)^{-2}`):
* `nv_vecMul_le`: `‖ξB‖₂ ≤ ‖B‖‖ξ‖₂` (the error term: `δ‖D‖ ≤ μ`, `‖S‖ ≤ 1`);
* `nv_vecMul_le_l1`: `‖ξA‖₂ ≤ ‖ξ‖₁ max_z ‖A_z‖₂` (the reference term: the rows of `K` have Euclidean norm `≤ C√h` by
  (5.12) of `QD.M1Walk.Stmt`);
* `nv_step`: one step of the recursion; `rec_le`: `a_{i+1} ≤ μaᵢ + B` gives `a_m ≤ μ^m a₀ + B/(1 - μ)`;
* `nv_row_pow_le`: `‖(𝒫^m)_y‖₂ ≤ μ^m + δκL/(1 - μ)` when the rows of the powers have `ℓ¹` norm `≤ κ` (`κ = R⁴`, from
  `wMass_one_le` of `Step2`) and the rows of `K` have Euclidean norm `≤ L`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Tail

open QD.Lib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma nv_eq_sqrt (f : ι → ℂ) : nv f = Real.sqrt (∑ z, ‖f z‖ ^ 2) :=
  EuclideanSpace.norm_eq _

omit [DecidableEq ι] in
lemma nv_nonneg (f : ι → ℂ) : 0 ≤ nv f :=
  norm_nonneg _

omit [DecidableEq ι] in
lemma nv_add_le (f g : ι → ℂ) : nv (f + g) ≤ nv f + nv g :=
  norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)

omit [DecidableEq ι] in
lemma nv_smul (c : ℂ) (f : ι → ℂ) : nv (c • f) = ‖c‖ * nv f :=
  norm_smul c (WithLp.toLp 2 f)

omit [DecidableEq ι] in
lemma nv_star (f : ι → ℂ) : nv (star f) = nv f := by
  rw [nv_eq_sqrt, nv_eq_sqrt]
  simp only [Pi.star_apply, norm_star]

/-- The Euclidean norm of a coordinate vector. -/
lemma nv_one_row (y : ι) : nv ((1 : Matrix ι ι ℂ) y) = 1 := by
  rw [nv_eq_sqrt]
  have e : ∀ z, ‖(1 : Matrix ι ι ℂ) y z‖ ^ 2 = if y = z then 1 else 0 := fun z => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Real.sqrt_one]

/-- `‖ξB‖₂ ≤ ‖B‖‖ξ‖₂`. -/
lemma nv_vecMul_le (ξ : ι → ℂ) (B : Matrix ι ι ℂ) : nv (ξ ᵥ* B) ≤ ‖B‖ * nv ξ := by
  have e : ξ ᵥ* B = star (Bᴴ *ᵥ star ξ) := by
    rw [Matrix.star_mulVec, star_star, Matrix.conjTranspose_conjTranspose]
  rw [e, nv_star]
  have h := Matrix.l2_opNorm_mulVec Bᴴ (WithLp.toLp 2 (star ξ))
  refine h.trans (le_of_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact congrArg (‖B‖ * ·) (nv_star ξ)

omit [DecidableEq ι] in
/-- `‖ξA‖₂ ≤ ‖ξ‖₁ max_z ‖A_z‖₂` (Minkowski over the rows of `A`). -/
lemma nv_vecMul_le_l1 (ξ : ι → ℂ) (A : Matrix ι ι ℂ) {L : ℝ} (hL : ∀ z, nv (A z) ≤ L) :
    nv (ξ ᵥ* A) ≤ (∑ z, ‖ξ z‖) * L := by
  have e : WithLp.toLp 2 (ξ ᵥ* A) = ∑ z, ξ z • WithLp.toLp 2 (A z) := by
    ext x
    simp [Matrix.vecMul, dotProduct]
  change ‖WithLp.toLp 2 (ξ ᵥ* A)‖ ≤ _
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hL z) (norm_nonneg _)

/-- One step of the recursion: `‖ξ δ(K + D)S‖₂ ≤ μ‖ξ‖₂ + δ‖ξ‖₁L` for `‖S‖ ≤ 1`, `δ‖D‖ ≤ μ` and rows of `K` of norm `≤ L`. -/
lemma nv_step (ξ : ι → ℂ) {K D S : Matrix ι ι ℂ} {δ μ L : ℝ} (hδ : 0 ≤ δ) (hS : ‖S‖ ≤ 1) (hD : δ * ‖D‖ ≤ μ)
    (hK : ∀ z, nv (K z) ≤ L) :
    nv (ξ ᵥ* ((δ : ℂ) • ((K + D) * S))) ≤ μ * nv ξ + δ * ((∑ z, ‖ξ z‖) * L) := by
  have e : ξ ᵥ* ((δ : ℂ) • ((K + D) * S)) = (δ : ℂ) • ((ξ ᵥ* K) ᵥ* S + (ξ ᵥ* D) ᵥ* S) := by
    rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.add_vecMul]
  have hδn : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ]
  have h1 : nv ((ξ ᵥ* K) ᵥ* S) ≤ (∑ z, ‖ξ z‖) * L :=
    (nv_vecMul_le _ S).trans ((mul_le_mul_of_nonneg_right hS (nv_nonneg _)).trans
      ((one_mul _).trans_le (nv_vecMul_le_l1 ξ K hK)))
  have h2 : nv ((ξ ᵥ* D) ᵥ* S) ≤ ‖D‖ * nv ξ :=
    (nv_vecMul_le _ S).trans ((mul_le_mul_of_nonneg_right hS (nv_nonneg _)).trans
      ((one_mul _).trans_le (nv_vecMul_le ξ D)))
  rw [e, nv_smul, hδn]
  have h3 := nv_add_le ((ξ ᵥ* K) ᵥ* S) ((ξ ᵥ* D) ᵥ* S)
  have h4 : δ * (‖D‖ * nv ξ) ≤ μ * nv ξ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (nv_nonneg ξ)
  nlinarith [mul_le_mul_of_nonneg_left h3 hδ, mul_le_mul_of_nonneg_left h1 hδ, mul_le_mul_of_nonneg_left h2 hδ]

/-- `a_{i+1} ≤ μaᵢ + B` with `0 ≤ μ < 1`, `B ≥ 0` gives `a_m ≤ μ^m a₀ + B/(1 - μ)`. -/
lemma rec_le {a : ℕ → ℝ} {μ B : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hB : 0 ≤ B) (h : ∀ i, a (i + 1) ≤ μ * a i + B) :
    ∀ m, a m ≤ μ ^ m * a 0 + B / (1 - μ) := by
  have h1 : 0 < 1 - μ := by linarith
  have hq : B ≤ B / (1 - μ) := by
    rw [le_div_iff₀ h1]
    nlinarith
  intro m
  induction m with
  | zero => simp only [pow_zero, one_mul]; linarith [div_nonneg hB h1.le]
  | succ m ih =>
    have e : μ * (B / (1 - μ)) + B = B / (1 - μ) := by field_simp; ring
    calc a (m + 1) ≤ μ * a m + B := h m
      _ ≤ μ * (μ ^ m * a 0 + B / (1 - μ)) + B := by nlinarith
      _ = μ ^ (m + 1) * a 0 + B / (1 - μ) := by rw [pow_succ]; linarith [e]

lemma pow_succ_row (P : Matrix ι ι ℂ) (i : ℕ) (y : ι) : (P ^ (i + 1)) y = (P ^ i) y ᵥ* P := by
  rw [pow_succ]
  funext x
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **The Euclidean recursion** (proof of Lemma 13.9): for `𝒫 = δ(K + D)S` with `‖S‖ ≤ 1`, `δ‖D‖ ≤ μ < 1`, rows of `K`
of
Euclidean norm `≤ L` and rows of the powers `𝒫ⁱ` of `ℓ¹` norm `≤ κ`, `‖(𝒫^m)_y‖₂ ≤ μ^m + δκL/(1 - μ)`. -/
theorem nv_row_pow_le {K D S : Matrix ι ι ℂ} {δ μ L κ : ℝ} (hδ : 0 ≤ δ) (hS : ‖S‖ ≤ 1) (hD : δ * ‖D‖ ≤ μ)
    (hμ1 : μ < 1) (hK : ∀ z, nv (K z) ≤ L) (hL : 0 ≤ L)
    (y : ι) (hκ : ∀ i, ∑ x, ‖(((δ : ℂ) • ((K + D) * S)) ^ i) y x‖ ≤ κ) (m : ℕ) :
    nv ((((δ : ℂ) • ((K + D) * S)) ^ m) y) ≤ μ ^ m + δ * (κ * L) / (1 - μ) := by
  have hμ0 : 0 ≤ μ := (mul_nonneg hδ (norm_nonneg D)).trans hD
  have hκ0 : 0 ≤ κ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hκ 0)
  set P : Matrix ι ι ℂ := (δ : ℂ) • ((K + D) * S) with hP
  have step : ∀ i, nv ((P ^ (i + 1)) y) ≤ μ * nv ((P ^ i) y) + δ * (κ * L) := fun i => by
    rw [pow_succ_row, hP]
    refine (nv_step _ hδ hS hD hK).trans ?_
    have := mul_le_mul_of_nonneg_right (hκ i) hL
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  have h := rec_le (a := fun i => nv ((P ^ i) y)) hμ0 hμ1 (mul_nonneg hδ (mul_nonneg hκ0 hL)) step m
  simpa only [pow_zero, nv_one_row, mul_one] using h

end QD.M8Tail
