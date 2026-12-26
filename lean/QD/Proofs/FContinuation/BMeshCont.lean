module

public import QD.Defs.M1.Transforms
public import QD.Lib.Eigenbasis
public import QD.Lib.ContinuationInverses
public import QD.Lib.MatrixBasics
public import QD.Lib.ContinuationCompose

/-!
# Proposition 11.5, Step 4: the continuation between two final times

Source: ("`∂_{s'}𝒴 = 𝒴S𝒴` and `‖𝒴‖ ≤ Ch₀²`"). With `𝒴 = (1 - δYS)⁻¹Y` the continuation of `Y` by
`δ = s' - s₂`: `(1 - δYS)𝒴 = Y = 𝒴(1 - δSY)`, so `𝒴 - Y = δYS𝒴` and `Y₂ - Y₁ = (1 - δY₂S)(𝒴₂ - 𝒴₁)(1 - δSY₁)`
(`sub_eq_of_cont`); continuations compose (`continuation_add`); `‖𝒴‖ ≤ 2K` and `‖𝒴 - Y‖ ≤ 2δK²` for `‖Y‖ ≤ K`, `δK ≤ 1/2`.
Also `‖Aᵀ‖ ≤ ‖A‖`, a product rule for differences of triple products, and the change of the transfer matrix `𝓕_τ`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Norms -/

/-- `‖1‖ ≤ 1`. -/
lemma norm_one_le' : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← dg_one]
  exact norm_dg_le zero_le_one fun _ => by simp

/-- `‖1 + A‖ ≤ 1 + a`. -/
lemma norm_one_add_le {A : Matrix n n ℂ} {a : ℝ} (hA : ‖A‖ ≤ a) : ‖1 + A‖ ≤ 1 + a := by
  have h := norm_add_le (1 : Matrix n n ℂ) A
  linarith [norm_one_le' (n := n)]

/-- `‖1 - A‖ ≤ 1 + a`. -/
lemma norm_one_sub_le {A : Matrix n n ℂ} {a : ℝ} (hA : ‖A‖ ≤ a) : ‖1 - A‖ ≤ 1 + a := by
  have h := norm_sub_le (1 : Matrix n n ℂ) A
  linarith [norm_one_le' (n := n)]

/-- The difference of two triple products. -/
lemma norm_mul3_sub_le {A₁ B₁ C₁ A₂ B₂ C₂ : Matrix n n ℂ} {a b c εa εb εc : ℝ} (hA₁ : ‖A₁‖ ≤ a) (hB₁ : ‖B₁‖ ≤ b)
    (hC₁ : ‖C₁‖ ≤ c) (hA₂ : ‖A₂‖ ≤ a) (hB₂ : ‖B₂‖ ≤ b) (hA : ‖A₁ - A₂‖ ≤ εa) (hB : ‖B₁ - B₂‖ ≤ εb)
    (hC : ‖C₁ - C₂‖ ≤ εc) :
    ‖A₁ * B₁ * C₁ - A₂ * B₂ * C₂‖ ≤ εa * b * c + a * εb * c + a * b * εc := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA₁
  have hb : 0 ≤ b := (norm_nonneg _).trans hB₁
  have e : A₁ * B₁ * C₁ - A₂ * B₂ * C₂ =
      (A₁ - A₂) * B₁ * C₁ + A₂ * (B₁ - B₂) * C₁ + A₂ * B₂ * (C₁ - C₂) := by noncomm_ring
  rw [e]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact norm_mul_le_of (norm_mul_le_of hA hB₁) hC₁
  · exact norm_mul_le_of (norm_mul_le_of hA₂ hB) hC₁
  · exact norm_mul_le_of (norm_mul_le_of hA₂ hB₂) hC

/-- `‖t • A‖ ≤ t a` for `t ≥ 0`. -/
lemma norm_real_smul_le {A : Matrix n n ℂ} {t a : ℝ} (ht : 0 ≤ t) (hA : ‖A‖ ≤ a) : ‖(t : ℂ) • A‖ ≤ t * a := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hA ht

/-! ### The continuation -/

variable {S : Matrix n n ℝ}

/-- `(1 - δYS) 𝒴 = Y`. -/
lemma one_sub_mul_cont {δ : ℝ} {Y : Matrix n n ℂ} (h : IsUnit (1 - (δ : ℂ) • (Y * cplx S))) :
    (1 - (δ : ℂ) • (Y * cplx S)) * continuation S δ Y = Y := by
  rw [continuation, ← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h), one_mul]

/-- `𝒴 (1 - δSY) = Y`. -/
lemma cont_mul_one_sub {δ : ℝ} {Y : Matrix n n ℂ} (h : IsUnit (1 - (δ : ℂ) • (Y * cplx S))) :
    continuation S δ Y * (1 - (δ : ℂ) • (cplx S * Y)) = Y := by
  have e : Y * (1 - (δ : ℂ) • (cplx S * Y)) = (1 - (δ : ℂ) • (Y * cplx S)) * Y := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [continuation, mul_assoc, e, ← mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h),
    one_mul]

/-- `𝒴 - Y = δ Y S 𝒴`. -/
lemma cont_sub_self {δ : ℝ} {Y : Matrix n n ℂ} (h : IsUnit (1 - (δ : ℂ) • (Y * cplx S))) :
    continuation S δ Y - Y = (δ : ℂ) • (Y * cplx S * continuation S δ Y) := by
  have e := one_sub_mul_cont h
  rw [sub_mul, one_mul, smul_mul_assoc] at e
  rw [sub_eq_iff_eq_add] at e ⊢
  exact e.trans (add_comm _ _)

/-- The difference of the data from the difference of their continuations. -/
lemma sub_eq_of_cont {δ : ℝ} {Y₁ Y₂ : Matrix n n ℂ} (h₁ : IsUnit (1 - (δ : ℂ) • (Y₁ * cplx S)))
    (h₂ : IsUnit (1 - (δ : ℂ) • (Y₂ * cplx S))) :
    Y₂ - Y₁ = (1 - (δ : ℂ) • (Y₂ * cplx S)) * (continuation S δ Y₂ - continuation S δ Y₁) *
      (1 - (δ : ℂ) • (cplx S * Y₁)) := by
  symm
  calc (1 - (δ : ℂ) • (Y₂ * cplx S)) * (continuation S δ Y₂ - continuation S δ Y₁) * (1 - (δ : ℂ) • (cplx S * Y₁))
        = (1 - (δ : ℂ) • (Y₂ * cplx S)) * continuation S δ Y₂ * (1 - (δ : ℂ) • (cplx S * Y₁)) -
          (1 - (δ : ℂ) • (Y₂ * cplx S)) * (continuation S δ Y₁ * (1 - (δ : ℂ) • (cplx S * Y₁))) := by
        rw [mul_sub (1 - (δ : ℂ) • (Y₂ * cplx S)), sub_mul, mul_assoc _ (continuation S δ Y₁)]
    _ = Y₂ * (1 - (δ : ℂ) • (cplx S * Y₁)) - (1 - (δ : ℂ) • (Y₂ * cplx S)) * Y₁ := by
        rw [one_sub_mul_cont h₂, cont_mul_one_sub h₁]
    _ = Y₂ - Y₁ := by
        rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
        abel

/-- `1 - δYS` is invertible with `‖(1 - δYS)⁻¹‖ ≤ 2` for `δ‖Y‖ ≤ 1/2`. -/
lemma isUnit_one_sub_cont {δ K : ℝ} {Y : Matrix n n ℂ} (hS : ‖cplx S‖ ≤ 1) (hδ : 0 ≤ δ) (hY : ‖Y‖ ≤ K)
    (hδK : δ * K ≤ 1 / 2) : IsUnit (1 - (δ : ℂ) • (Y * cplx S)) := by
  have h1 : ‖Y * cplx S‖ ≤ K := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY)
  have h2 : ‖(δ : ℂ) • (Y * cplx S)‖ ≤ 1 / 2 := (norm_real_smul_le hδ h1).trans hδK
  exact (QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le h2 (by norm_num)).1

/-- `‖𝒴‖ ≤ 2K` for `‖Y‖ ≤ K`, `δK ≤ 1/2`. -/
lemma norm_cont_le {δ K : ℝ} {Y : Matrix n n ℂ} (hS : ‖cplx S‖ ≤ 1) (hδ : 0 ≤ δ) (hY : ‖Y‖ ≤ K)
    (hδK : δ * K ≤ 1 / 2) : ‖continuation S δ Y‖ ≤ 2 * K := by
  have h := cont_sub_self (isUnit_one_sub_cont hS hδ hY hδK)
  have h1 : ‖Y * cplx S * continuation S δ Y‖ ≤ K * ‖continuation S δ Y‖ := by
    refine norm_mul_le_of ?_ le_rfl
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY)
  have h2 := norm_real_smul_le hδ h1
  rw [← h] at h2
  have h3 := norm_sub_norm_le (continuation S δ Y) Y
  have h4 : δ * (K * ‖continuation S δ Y‖) ≤ 1 / 2 * ‖continuation S δ Y‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδK (norm_nonneg _)
  linarith

/-- `‖𝒴 - Y‖ ≤ 2δK²`. -/
lemma norm_cont_sub_le {δ K : ℝ} {Y : Matrix n n ℂ} (hS : ‖cplx S‖ ≤ 1) (hδ : 0 ≤ δ) (hY : ‖Y‖ ≤ K)
    (hδK : δ * K ≤ 1 / 2) : ‖continuation S δ Y - Y‖ ≤ 2 * δ * K ^ 2 := by
  rw [cont_sub_self (isUnit_one_sub_cont hS hδ hY hδK)]
  have h1 : ‖Y * cplx S * continuation S δ Y‖ ≤ K * (2 * K) := by
    refine norm_mul_le_of ?_ (norm_cont_le hS hδ hY hδK)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY)
  refine (norm_real_smul_le hδ h1).trans (le_of_eq ?_)
  ring

/-- `‖τ₂ Y - τ' 𝒴‖ ≤ 3δK²` for `τ₂ = τ' + δ`, `0 ≤ τ' ≤ 1`, `K ≥ 1`. -/
lemma norm_smul_cont_sub_le {δ K τ' : ℝ} {Y : Matrix n n ℂ} (hS : ‖cplx S‖ ≤ 1) (hδ : 0 ≤ δ) (hY : ‖Y‖ ≤ K)
    (hδK : δ * K ≤ 1 / 2) (hK : 1 ≤ K) (hτ' : 0 ≤ τ') (hτ1 : τ' ≤ 1) :
    ‖((τ' + δ : ℝ) : ℂ) • Y - (τ' : ℂ) • continuation S δ Y‖ ≤ 3 * δ * K ^ 2 := by
  have e : ((τ' + δ : ℝ) : ℂ) • Y - (τ' : ℂ) • continuation S δ Y =
      (δ : ℂ) • Y - (τ' : ℂ) • (continuation S δ Y - Y) := by
    rw [Complex.ofReal_add, add_smul, smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_real_smul_le hδ hY
  have h2 := norm_real_smul_le hτ' (norm_cont_sub_le hS hδ hY hδK)
  have h3 : τ' * (2 * δ * K ^ 2) ≤ 2 * δ * K ^ 2 := mul_le_of_le_one_left (by positivity) hτ1
  have h4 : δ * K ≤ δ * K ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hδ
  linarith

/-! ### The transfer matrix -/

/-- The change of `𝓕_τ = 1 - (1 + τX(1 - S))⁻¹ τX` between `(τ₂, Y)` and `(τ', 𝒴)`, for bounded inverses. -/
lemma norm_transfer_sub_le {τ₂ τ' K ε : ℝ} {Y 𝒴 : Matrix n n ℂ} (hS : ‖cplx S‖ ≤ 1) (hK1 : 1 ≤ K)
    (h₂ : IsUnit (1 + (τ₂ : ℂ) • (Y * (1 - cplx S)))) (h' : IsUnit (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))))
    (hi₂ : ‖(1 + (τ₂ : ℂ) • (Y * (1 - cplx S)))⁻¹‖ ≤ K) (hi' : ‖(1 + (τ' : ℂ) • (𝒴 * (1 - cplx S)))⁻¹‖ ≤ K)
    (hP : ‖(τ₂ : ℂ) • Y‖ ≤ K) (hd : ‖(τ₂ : ℂ) • Y - (τ' : ℂ) • 𝒴‖ ≤ ε) :
    ‖transfer S τ₂ Y - transfer S τ' 𝒴‖ ≤ 3 * K ^ 3 * ε := by
  set A₂ := 1 + (τ₂ : ℂ) • (Y * (1 - cplx S))
  set A' := 1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))
  set P₂ := (τ₂ : ℂ) • Y
  set P' := (τ' : ℂ) • 𝒴
  have hK : 0 ≤ K := (norm_nonneg _).trans hi₂
  have hε : 0 ≤ ε := (norm_nonneg _).trans hd
  have hA : A₂ - A' = (P₂ - P') * (1 - cplx S) := by
    simp only [A₂, A', P₂, P', sub_mul, smul_mul_assoc]
    abel
  have hinv : A'⁻¹ - A₂⁻¹ = A'⁻¹ * (A₂ - A') * A₂⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h'), one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h₂), mul_one]
  have e : transfer S τ₂ Y - transfer S τ' 𝒴 = A'⁻¹ * (P' - P₂) + (A'⁻¹ - A₂⁻¹) * P₂ := by
    simp only [transfer]
    change 1 - A₂⁻¹ * P₂ - (1 - A'⁻¹ * P') = _
    noncomm_ring
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    have := norm_one_sub_le hS
    linarith
  have hd' : ‖P' - P₂‖ ≤ ε := by rwa [← norm_neg, neg_sub]
  rw [e, hinv, hA]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖A'⁻¹ * (P' - P₂)‖ ≤ K * ε := norm_mul_le_of hi' hd'
  have t2 : ‖A'⁻¹ * ((P₂ - P') * (1 - cplx S)) * A₂⁻¹ * P₂‖ ≤ K * (ε * 2) * K * K :=
    norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hi' (norm_mul_le_of hd h1S)) hi₂) hP
  have t3 : K * ε ≤ K ^ 3 * ε := mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by norm_num)) hε
  have t4 : K * (ε * 2) * K * K = 2 * (K ^ 3 * ε) := by ring
  linarith

end QD.FContinuation
