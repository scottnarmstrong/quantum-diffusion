module

public import QD.Lib.SchattenNorm

/-!
# Library: the nuclear norm through the eigenvalues of `Z^* Z`

`‖Z‖_1 = ∑ᵢ √λᵢ`.
-/

@[expose] public section

open Matrix

namespace QD.Lib.SchattenOne

open QD.Lib.SchattenNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- `‖Z‖_1 = ∑ᵢ √λᵢ`. -/
theorem schattenNorm_one_eq (Z : Matrix m n ℂ) : schattenNorm 1 Z = ∑ i, √(gram Z i) := by
  unfold schattenNorm
  rw [div_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ => (Real.sqrt_eq_rpow _).symm

end QD.Lib.SchattenOne
