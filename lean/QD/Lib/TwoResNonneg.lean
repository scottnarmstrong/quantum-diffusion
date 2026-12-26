module

public import QD.Lib.Resolvent

/-!
# Library: `𝒳(G, G^*)` has nonnegative real entries
-/

public section

open scoped Matrix

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma re_twoRes_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : 0 ≤ (twoRes G Gᴴ x y).re := by
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  positivity

end QD.Lib
