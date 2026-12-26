module

public import QD.Defs.M9.Replacement
public import QD.Lib.MatrixBasics

/-!
# Library: localization of a transposed matrix

`QD.IsLocalizedWithin A ε Y` passes to the transpose `Yᵀ`: restriction to `A` in both indices commutes with transposition, and
the `ℓ²` operator norm is invariant under it. No hypothesis is used.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.LocalizedTranspose

lemma localized_transpose {Λ A : Finset (Fin 3 → ℤ)} {ε : ℝ} {Y : Matrix Λ Λ ℂ} (h : IsLocalizedWithin A ε Y) :
    IsLocalizedWithin A ε Yᵀ := by
  unfold IsLocalizedWithin at *
  have e : Yᵀ - restrictSites A Yᵀ = (Y - restrictSites A Y)ᵀ := by
    ext x y
    simp only [Matrix.sub_apply, transpose_apply, restrictSites, of_apply, and_comm]
  rw [e]
  change ‖(Y - restrictSites A Y)ᵀ‖ ≤ ε
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (le_of_eq_of_le (Matrix.cstar_norm_def _) h)

end QD.Lib.LocalizedTranspose
