module

public import QD.Defs.M2.Ito
public import QD.Lib.Direction

/-!
# Library: the first contraction of the directions of one root

`∑_{ι ∈ b} V_ι Z V_ι = diag(S_b ⟨Z⟩)` ((6.2), first contraction). (Moved from the proof of `M2CovarianceClaim`.)
-/

public section

open scoped Matrix
open QD.Lib.Direction

namespace QD.Lib.DirectionContraction

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `∑_{ι ∈ b} V_ι Z V_ι = diag(S_b ⟨Z⟩)`. -/
lemma sum_direction_mul_mul (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (b : Root Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (∑ ι : CubeDirection Λ M with ι.root = b, direction S ι * Z * direction S ι) =
      orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces Z) := by
  ext r v
  have h1 : (∑ ι : CubeDirection Λ M with ι.root = b, direction S ι * Z * direction S ι) r v =
      ∑ t, ∑ u, Z t u * ∑ ι : CubeDirection Λ M with ι.root = b, direction S ι r t * direction S ι u v := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ι _ => by ring
  rw [h1]
  simp only [sum_direction_mul S hS hsymm, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : r = v
  swap
  · simp [orbDiag, h, Ne.symm h]
  subst h
  simp only [orbDiag, Matrix.diagonal_apply_eq, ite_true, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply,
    siteTraces, siteTrace]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end QD.Lib.DirectionContraction
