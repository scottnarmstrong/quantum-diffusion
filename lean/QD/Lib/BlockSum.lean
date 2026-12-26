module

public import QD.Defs.M1.Matrices

/-!
# Library: blocks of sums and products of orbital matrices
-/

public section

open scoped Matrix

namespace QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block of a sum. -/
lemma block_sum {β : Type*} (s : Finset β) (Z : β → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (∑ i ∈ s, Z i) x y = ∑ i ∈ s, block (Z i) x y := by
  ext a b
  simp [block, Matrix.sum_apply]

/-- The block of a product. -/
lemma block_mul (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (A * B) x y = ∑ w, block A x w * block B w y := by
  ext a c
  simp only [block, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- The block of a product with a site diagonal in the middle. -/
lemma block_mul_orbDiag_mul (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) (x y : Λ) :
    block (A * orbDiag f * B) x y = ∑ u, f u • (block A x u * block B u y) := by
  rw [block_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : block (A * orbDiag f) x u = f u • block A x u := by
    ext a c
    simp only [block, orbDiag, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [h, Matrix.smul_mul]

end QD.Lib.BlockSum
