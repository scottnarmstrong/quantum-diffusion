module

public import QD.Defs.M9.Replacement
public import QD.Lib.Direction

/-!
# Library: the Hamiltonian of real coordinates is Hermitian

A real combination of the directions of a cube is Hermitian (§14.7).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.CoordHerm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma coordMatrix_herm (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) : (coordMatrix S v).IsHermitian := by
  unfold Matrix.IsHermitian coordMatrix
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def,
    Complex.conj_ofReal]

end QD.Lib.CoordHerm
