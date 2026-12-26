module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Matrices
public import QD.Defs.M2.Displacement
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Tests
public import QD.Defs.M8.Setup
public import QD.Lib.BlockNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Library: small facts shared by several proofs (resolvents, heights, displacements, tests, measurability)

General forms of lemmas used by the proof of Proposition 8.11 and by other proofs: `Im A⁻¹` (`QD.Proofs.M1Ward`),
`h ≤ h̃`
(`QD.Proofs.Schatten.Bridge`), linearity of the displacement (`QD.Proofs.M8Jump.Perturb`), `U(ψ) ≥ R⁻¹` from (8.3)
(`QD.Proofs.Propagation.Tests`), a block against its compression (`QD.Proofs.M3Drift.Norms`), `η_j > 0`
(`QD.Proofs.M8Tail.Step2CaseNum`) and the measurability of a difference of matrices (`QD.Proofs.M9SelectionremarkClaim`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.PersistShared2

/-- `Im A⁻¹ = (A⁻¹)^* (-Im A) A⁻¹` for invertible `A`. -/
lemma matImPart_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : IsUnit A) :
    matImPart A⁻¹ = (A⁻¹)ᴴ * (-matImPart A) * A⁻¹ := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hd
  have h3 : (A⁻¹)ᴴ * Aᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have e : (A⁻¹)ᴴ * (Aᴴ - A) * A⁻¹ = A⁻¹ - (A⁻¹)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hneg : -matImPart A = (2 * Complex.I)⁻¹ • (Aᴴ - A) := by
    unfold matImPart; rw [← smul_neg, neg_sub]
  rw [hneg, Matrix.mul_smul, Matrix.smul_mul, e]
  rfl

/-- `h = (τ + η)^{-1/2} ≤ h̃ = τ^{-1/2}` for `τ > 0`, `η ≥ 0`. -/
lemma heightLength_le_zero {τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) : heightLength τ η ≤ heightLength τ 0 := by
  unfold heightLength
  rw [add_zero]
  exact Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num)

/-- `η_j = ℓ^{-2} 2^j > 0`. -/
lemma eta_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < M8.eta ℓ j := by
  rw [M8.eta]
  have := Real.rpow_pos_of_pos hℓ (-2 : ℝ)
  positivity

section Lattice

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The displacement is linear. -/
lemma orbDisplaceNorm_sub (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (A - B) = orbDisplaceNorm γ k A - orbDisplaceNorm γ k B := by
  ext p q
  simp [orbDisplaceNorm, orbDisplace, mul_sub]

/-- (8.3) gives `U(ψ) ≥ R⁻¹` at unit vectors. -/
lemma testU_ge_of_basic {n : ℕ} {L R h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hB : M4.BasicBounds n L R h G₀ G)
    (x₀ : Λ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) : R⁻¹ ≤ M4.testU G₀ x₀ ψ := by
  have hP := ((hB.2.2 x₀).1).dotProduct_mulVec_nonneg ψ
  have e1 : star ψ ⬝ᵥ ((matImPart (block G₀ x₀ x₀) - ((R⁻¹ : ℝ) : ℂ) • 1) *ᵥ ψ) =
      star ψ ⬝ᵥ (matImPart (block G₀ x₀ x₀) *ᵥ ψ) - ((R⁻¹ : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have e2 : star ψ ⬝ᵥ ψ = ((M3.euclidNormSq ψ : ℝ) : ℂ) := by
    unfold M3.euclidNormSq dotProduct
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.mul_conj', mul_comm]
  rw [e1, e2, hψ] at hP
  have := (Complex.nonneg_iff.1 hP).1
  simp only [Complex.sub_re, Complex.ofReal_one, mul_one, Complex.ofReal_re] at this
  unfold M4.testU
  linarith

end Lattice

/-- A block is bounded by the compression `P_x Z P_y`. -/
lemma norm_block_le_compress {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}
    (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖block Z x y‖ ≤ ‖siteProj M x * Z * siteProj M y‖ := by
  have e : block (siteProj M x * Z * siteProj M y) x y = block Z x y := by
    ext a b
    simp [block, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [← e]
  exact QD.Lib.norm_block_le _ x y

/-- A difference of measurable matrix-valued maps is measurable. -/
lemma measurable_matrix_sub {Ω ι : Type*} {m : MeasurableSpace Ω} {f g : Ω → Matrix ι ι ℂ} (hf : Measurable[m] f)
    (hg : Measurable[m] g) : Measurable[m] fun ω => f ω - g ω :=
  Measurable.of_eval_matrix _ fun i j => by
    change Measurable[m] fun ω => f ω i j - g ω i j
    exact Measurable.sub (f := fun ω => f ω i j) (g := fun ω => g ω i j) hf.eval_matrix hg.eval_matrix

end QD.Lib.PersistShared2
