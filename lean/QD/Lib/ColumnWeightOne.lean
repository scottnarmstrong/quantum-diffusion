module

public import QD.Defs.M7.Columns

/-!
# Library: the site weight of the column tests is at least one

`u_x = 1 + ‖Im (G_{s_J})_{xx}‖` (§11.4).
-/

public section

namespace QD.Lib.ColumnWeightOne

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma one_le_columnWeightU (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : 1 ≤ M7.columnWeightU G y :=
  le_add_of_nonneg_right (norm_nonneg _)

end QD.Lib.ColumnWeightOne
