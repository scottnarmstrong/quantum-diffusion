module

public import QD.Lib.M8Shared
public import QD.Lib.SqNormMul
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order

/-!
# The sizes of the weight of §13.3 ((13.12)) and the comparison of two weights

The norms of the weight `Ψ` and of its compression to a site from the bounds of (8.7) at
every parameter and order, and `‖A^{1/2} X A^{1/2}‖ ≤ K‖B^{1/2} X B^{1/2}‖` for `0 ≺ A ⪯ K B`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open QD.Lib.M8Shared

namespace QD.Lib.M8Sizes

/-! ### Square roots -/

section Roots

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A ⪯ K B` then conjugating by `A^{1/2}` costs at most `K` compared to conjugating by `B^{1/2}`. -/
lemma norm_sqrt_conj_le {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (hAB : ((K : ℂ) • B - A).PosSemidef) (X : Matrix n n ℂ) :
    ‖cfc Real.sqrt A * X * cfc Real.sqrt A‖ ≤ K * ‖cfc Real.sqrt B * X * cfc Real.sqrt B‖ := by
  obtain ⟨-, hQA, hQQA, -, -, -⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hA
  obtain ⟨hPB, -, -, hQPB, hPQB, hPWPB⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hB
  set QA := cfc Real.sqrt A
  set QB := cfc Real.sqrt B
  set PB := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) B
  set W := QA * PB with hW
  have hWH : Wᴴ = PB * QA := by rw [hW, Matrix.conjTranspose_mul, hPB, hQA]
  have e : W * (QB * X * QB) * Wᴴ = QA * X * QA := by
    rw [hWH, hW]
    calc QA * PB * (QB * X * QB) * (PB * QA) = QA * (PB * QB) * X * (QB * PB) * QA := by
          simp only [Matrix.mul_assoc]
      _ = QA * X * QA := by rw [hPQB, hQPB, Matrix.mul_one, Matrix.mul_one]
  have h1 : ‖Wᴴ‖ ^ 2 ≤ K := by
    have h2 : ((K : ℂ) • B - QA * QAᴴ).PosSemidef := by rwa [hQA, hQQA]
    have h3 := QD.Lib.SqNormMul.sq_norm_mul_le PB hK h2
    rw [hPB, hPWPB] at h3
    rw [hWH]
    refine h3.trans (mul_le_of_le_one_right hK ?_)
    rw [← Matrix.diagonal_one]
    exact QD.Lib.M8Shared.norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  rw [← e]
  have h4 : ‖W‖ = ‖Wᴴ‖ := (Matrix.l2_opNorm_conjTranspose W).symm
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  rw [h4]
  have e2 : ‖Wᴴ‖ * ‖QB * X * QB‖ * ‖Wᴴ‖ = ‖Wᴴ‖ ^ 2 * ‖QB * X * QB‖ := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end Roots

/-! ### The sizes of the weight ((13.12)) -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_weightMatrix_le (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)) {ℓin : ℝ} (hℓ : 0 ≤ ℓin) {γ h : ℕ → ℝ}
    {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hh : ∀ i, 0 < h i) {c H : ℝ} (hc : 0 ≤ c) (hH : ∀ i ∈ Ps, h i ≤ H)
    (hsize : ∀ i ∈ Ps, ∀ k ∈ Ks, ‖orbDisplaceNorm γ k (G i)‖ ≤ c * h i ^ 2) :
    ‖M8.weightMatrix Ps Ks ℓin γ h G‖ ≤ ℓin ^ 12 + (Ps.card : ℝ) * Ks.card * (2 * c ^ 2 * H ^ 2) := by
  have hone : ‖(1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  have hterm : ∀ i ∈ Ps, ∀ k ∈ Ks, ‖((h i ^ (-2 : ℝ) : ℝ) : ℂ) • ((orbDisplaceNorm γ k (G i))ᴴ * orbDisplaceNorm γ k (G i) +
      orbDisplaceNorm γ k (G i) * (orbDisplaceNorm γ k (G i))ᴴ)‖ ≤ 2 * c ^ 2 * H ^ 2 := by
    intro i hi k hk
    have h1 := hsize i hi k hk
    set A := orbDisplaceNorm γ k (G i)
    have hb : 0 ≤ c * h i ^ 2 := mul_nonneg hc (sq_nonneg _)
    have h2 : ‖Aᴴ * A + A * Aᴴ‖ ≤ 2 * (c * h i ^ 2) ^ 2 := by
      have h3 : ‖Aᴴ‖ ≤ c * h i ^ 2 := by rwa [Matrix.l2_opNorm_conjTranspose]
      rw [two_mul, sq]
      exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul h3 h1 (norm_nonneg _) hb))
        ((norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) hb)))
    have e : h i ^ (-2 : ℝ) * (2 * (c * h i ^ 2) ^ 2) = 2 * c ^ 2 * h i ^ 2 := by
      have := (hh i).ne'
      rw [Real.rpow_neg (hh i).le, Real.rpow_two]
      field_simp
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh i).le _)]
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hh i).le _)).trans (e.le.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh i).le (hH i hi) 2) (by positivity)
  rw [M8.weightMatrix]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hℓ _)]
    exact mul_le_of_le_one_right (pow_nonneg hℓ _) hone
  · have e : (Ps.card : ℝ) * Ks.card * (2 * c ^ 2 * H ^ 2) = ∑ _i ∈ Ps, ∑ _k ∈ Ks, 2 * c ^ 2 * H ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hterm i hi k hk))

/-- (13.12) (§13.3) from the bounds of (8.7) at every parameter and order. -/
lemma weight_sizes (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)) {ℓin K R H : ℝ} {γ h : ℕ → ℝ}
    {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hh : ∀ i, 0 < h i) (hL1 : 1 ≤ ℓin) (hR0 : 0 ≤ R) (hRL : R ≤ ℓin)
    (hRsmall : R ≤ ℓin ^ (1 / 4 : ℝ)) (hK : 1 ≤ K) (h1600 : 1600 * K ^ 4 ≤ ℓin) (hH1 : 1 ≤ H) (hH : ∀ i ∈ Ps, h i ≤ H)
    (hPc : (Ps.card : ℝ) ≤ K * ℓin) (hKc : (Ks.card : ℝ) ≤ (K * ℓin) ^ 3)
    (hall : ∀ i ∈ Ps, ∀ k ∈ Ks, ‖orbDisplaceNorm γ k (G i)‖ ≤ 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * h i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ 5 * R ^ 2 * h i ∧
        ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * h i) :
    ‖M8.weightMatrix Ps Ks ℓin γ h G‖ ≤ ℓin ^ 13 * H ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * M8.weightMatrix Ps Ks ℓin γ h G * siteProj M x‖ ≤ ℓin ^ 13 := by
  have hL0 : 0 < ℓin := by linarith
  refine ⟨?_, fun x => ?_⟩
  · have h1 := norm_weightMatrix_le Ps Ks hL0.le (γ := γ) (G := G) hh (c := 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ)) (H := H)
      (by positivity) hH (fun i hi k hk => (hall i hi k hk).1)
    refine h1.trans ?_
    have hf : ℓin ^ (1 / 10 ^ 4 : ℝ) ≤ ℓin ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hquarter : (ℓin ^ (1 / 4 : ℝ)) ^ 4 = ℓin := by
      rw [← Real.rpow_mul_natCast hL0.le]
      norm_num
    have h2 : 2 * (28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ)) ^ 2 ≤ 1568 * ℓin := by
      have h3 : R * ℓin ^ (1 / 10 ^ 4 : ℝ) ≤ (ℓin ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [sq (ℓin ^ (1 / 4 : ℝ))]
        exact mul_le_mul hRsmall hf (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
      have h4 := pow_le_pow_left₀ (mul_nonneg hR0 (Real.rpow_nonneg hL0.le _)) h3 2
      have h5 : ((ℓin ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = ℓin := by rw [← pow_mul]; exact hquarter
      rw [h5] at h4
      have e : 2 * (28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ)) ^ 2 = 1568 * (R * ℓin ^ (1 / 10 ^ 4 : ℝ)) ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : (Ps.card : ℝ) * Ks.card ≤ K ^ 4 * ℓin ^ 4 := by
      refine (mul_le_mul hPc hKc (Nat.cast_nonneg _) (mul_nonneg (by linarith) hL0.le)).trans_eq ?_
      ring
    have h7 : (Ps.card : ℝ) * Ks.card * (2 * (28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ)) ^ 2 * H ^ 2) ≤ ℓin ^ 12 * H ^ 2 := by
      refine (mul_le_mul h6 (mul_le_mul_of_nonneg_right h2 (sq_nonneg H)) (mul_nonneg (mul_nonneg zero_le_two
        (sq_nonneg _)) (sq_nonneg _)) (by positivity)).trans ?_
      have e : K ^ 4 * ℓin ^ 4 * (1568 * ℓin * H ^ 2) = (1568 * K ^ 4) * ℓin ^ 5 * H ^ 2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h8 : 1568 * K ^ 4 ≤ ℓin := (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans h1600
      refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL1 (by norm_num)
    have h9 : ℓin ^ 12 ≤ ℓin ^ 12 * H ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH1)
    have h10 : 2 * (ℓin ^ 12 * H ^ 2) ≤ ℓin ^ 13 * H ^ 2 := by
      have h11 : (2 : ℝ) ≤ ℓin := by
        have := one_le_pow₀ (M₀ := ℝ) (n := 4) hK
        linarith
      rw [pow_succ' ℓin 12, mul_assoc ℓin]
      exact mul_le_mul_of_nonneg_right h11 (by positivity)
    linarith
  · have h1 := norm_siteProj_weight_le (Ps := Ps) (Ks := Ks) hL0.le (γ := γ) hh (G := G) (a := 5 * R ^ 2)
      (by positivity) x (fun i hi k hk => (hall i hi k hk).2 x)
    refine h1.trans ?_
    have e : 2 * (5 * R ^ 2) ^ 2 = 50 * R ^ 4 := by ring
    rw [e]
    have hK4 := one_le_pow₀ (M₀ := ℝ) (n := 4) hK
    have h2 := count_le (K := K) hL1 hR0 hRL (by linarith) (by linarith) (Nat.cast_nonneg _) hPc hKc
    have h3 : 2 * ℓin ^ 12 ≤ ℓin ^ 13 := by
      rw [pow_succ' ℓin 12]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end QD.Lib.M8Sizes
