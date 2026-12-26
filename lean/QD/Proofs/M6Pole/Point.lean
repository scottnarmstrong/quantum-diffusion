module

public import QD.Proofs.M6Pole.Second
public import QD.Proofs.M6Pole.First
public import QD.Proofs.M6Pole.Tests
public import QD.Proofs.M6Pole.Moment

/-!
# Lemma 10.10, Steps 2–3: the drift and the bracket of the level at one time (proof of Lemma 10.10)

Along the path the level is `λ = F(Q)`, `Q = c Z`, with `Z = G_{xy}` the block and `c = 1/p` the inverse profile. With
`c' = -d c` (`d = ∂_s log p ≥ 0`), the Itô drift of `φ(t, Z) = F(c(t) Z)` in the direction `(1, D)` with the noise `(0, B_ι)` is
`DF(Q)(-d Q + c D) + ½∑_ι D²F(Q)[c B_ι, c B_ι]`, and it is at most

`-d (λ - a) + c ‖D‖ + (3/2)((2/a)(2 c² v₁ + 4 c² S) + 8 c² S · 2M m⁴ (2/a)⁸/a)`, `a = C_op/16`

(`point_drift`, the bound (10.38) of Step 1 with `v₁ ↦ c² v₁`, `e = 2 c² S`), where `v₁` bounds `‖∑ B B^*‖` and
`‖∑ B^* B‖`, `S` the bilinear tests of the noise blocks for unit vectors, and `‖Q‖₁₆¹⁶ ≤ M m⁸` (the moment of the stopping
bounds). The bracket density of `λ` is `∑_ι DF(Q)(c B_ι)² ≤ 2 c² S` (`point_bracket`).
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {κ : Type*} [Fintype κ]

/-- The dilation is real linear. -/
lemma dilation_smul (c : ℝ) (B : Matrix (Fin M) (Fin M) ℂ) : dilation (c • B) = c • dilation B := by
  have h := dilation_add_smul 0 B c
  rw [zero_add] at h
  rw [h]
  simp [dilation]

/-- The bilinear tests of `c B` are `c²` times those of `B`. -/
lemma tests_smul (B : κ → Matrix (Fin M) (Fin M) ℂ) (c : ℝ) (ψ ψ' : Fin M → ℂ) :
    ∑ ι, ‖star ψ ⬝ᵥ ((c • B ι) *ᵥ ψ')‖ ^ 2 = c ^ 2 * ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The squares of the dilations of the noise blocks: `‖∑ 𝒟(c B)²‖ ≤ c² max(‖∑ B B^*‖, ‖∑ B^* B‖)`. -/
lemma norm_sum_dilation_sq_le (B : κ → Matrix (Fin M) (Fin M) ℂ) (c : ℝ) {v₁ : ℝ}
    (h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ v₁) (h1' : ‖∑ i, (B i)ᴴ * B i‖ ≤ v₁) :
    ‖∑ i, dilation (c • B i) * dilation (c • B i)‖ ≤ c ^ 2 * v₁ := by
  have e : ∑ i, dilation (c • B i) * dilation (c • B i) =
      ((c ^ 2 : ℝ) : ℂ) • fromBlocks (∑ i, B i * (B i)ᴴ) 0 0 (∑ i, (B i)ᴴ * B i) := by
    simp only [dilation_smul, smul_mul_smul_comm, dilation_mul_self]
    ext (j | j) (k | k) <;> simp [Matrix.sum_apply, Finset.mul_sum, pow_two, mul_assoc]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
  exact mul_le_mul_of_nonneg_left ((norm_fromBlocks_diag_le _ _).trans (max_le h1 h1')) (sq_nonneg c)

/-- The moment of the stopping bounds bounds the sixteenth moment of the eigenvalues of `𝒟(Q)`. -/
lemma sum_eigen_le {Q : Matrix (Fin M) (Fin M) ℂ} {m : ℝ} (hmom : schattenNorm 16 Q ^ (16 : ℕ) ≤ M * m ^ 8) :
    ∑ j, (dilation_isHermitian Q).eigenvalues j ^ 16 ≤ 2 * M * m ^ 8 := by
  rw [sum_eigen_pow_sixteen]
  linarith

variable {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}
variable (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B))
include hM hF

omit hM hF in
/-- The tests of the dilations of `c B` in the eigenbasis of `𝒟(Q)`. -/
lemma hat_tests_smul (B : κ → Matrix (Fin M) (Fin M) ℂ) (c : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S) (Q : Matrix (Fin M) (Fin M) ℂ) (j k : Fin M ⊕ Fin M) :
    ∑ i, ‖hat (bU Q) (dilation (c • B i)) j k‖ ^ 2 ≤ 2 * (c ^ 2 * S) := by
  have hS' : 0 ≤ c ^ 2 * S := mul_nonneg (sq_nonneg c) hS
  refine hat_dilation_tests (fun i => c • B i) hS' (tests_homog _ hS' fun ψ ψ' h h' => ?_) (evU_star_mul _) j k
  rw [tests_smul]
  exact mul_le_mul_of_nonneg_left (htest ψ ψ' h h') (sq_nonneg c)

/-- **The bracket density of the level**: `∑_ι DF(Q)(c B_ι)² ≤ 2 c² S`. -/
theorem point_bracket (hFd : Differentiable ℝ F) (Q : Matrix (Fin M) (Fin M) ℂ) (B : κ → Matrix (Fin M) (Fin M) ℂ)
    (c : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S) :
    ∑ i, fderiv ℝ F Q (c • B i) ^ 2 ≤ 2 * (c ^ 2 * S) :=
  level_bracket hM hF hFd Q (fun i => c • B i) (hat_tests_smul B c hS htest Q)

/-- The first-order part of the drift: `DF(Q)(-d Q + c D) ≤ -d (λ - a) + c ‖D‖`. -/
lemma point_first (hFd : Differentiable ℝ F) (hCop : 16 < Cop) (Z DZ : Matrix (Fin M) (Fin M) ℂ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    fderiv ℝ F (c • Z) (-(d * c) • Z + c • DZ) ≤ -(d * (F (c • Z) - Cop / 16)) + c * ‖DZ‖ := by
  have e : -(d * c) • Z + c • DZ = (-d) • (c • Z) + c • DZ := by
    rw [smul_smul, neg_mul]
  rw [e, map_add, map_smul, smul_eq_mul]
  have h1 := level_first_self hM hF hFd hCop (c • Z)
  have h2 := level_first_le hM hF hFd (c • Z) (c • DZ)
  have h3 : ‖dilation (c • DZ)‖ ≤ c * ‖DZ‖ := by
    refine (norm_dilation_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  nlinarith

/-- **The drift of the level at one time** ((10.38) with the scaling of `Q = c Z`). -/
theorem point_drift (hFs : ContDiff ℝ 2 F) (hCop : 16 < Cop) (Z DZ : Matrix (Fin M) (Fin M) ℂ)
    (B : κ → Matrix (Fin M) (Fin M) ℂ) {c d v₁ S m : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hS : 0 ≤ S)
    (ha : Cop / 16 ≤ F (c • Z)) (h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ v₁) (h1' : ‖∑ i, (B i)ᴴ * B i‖ ≤ v₁)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S)
    (hmom : schattenNorm 16 (c • Z) ^ (16 : ℕ) ≤ M * m ^ 8) :
    fderiv ℝ F (c • Z) (-(d * c) • Z + c • DZ) + (1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) (c • Z) (c • B i) (c • B i) ≤
      -(d * (F (c • Z) - Cop / 16)) + c * ‖DZ‖ +
        (3 / 2) * ((2 / (Cop / 16)) * (2 * (c ^ 2 * v₁) + 2 * (2 * (c ^ 2 * S))) +
          4 * (2 * (c ^ 2 * S)) * (2 * M * m ^ 4 * (2 / (Cop / 16)) ^ 8 / (Cop / 16))) := by
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have h2 := level_second_le hM hF hFs (c • Z) (fun i => c • B i) (norm_sum_dilation_sq_le B c h1 h1')
    (hat_tests_smul B c hS htest (c • Z)) hCop ha (sum_eigen_le hmom)
  have h3 := point_first hM hF hFd hCop Z DZ hc hd
  linarith

end QD.M6Pole
