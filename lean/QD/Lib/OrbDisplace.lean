module

public import QD.Lib.Split

/-!
# Library: normalized displacement of a negated orbital matrix
-/

public section

namespace QD.Lib.OrbDisplace

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `(-X)^{(k)} = -X^{(k)}`. -/
lemma orbDisplaceNorm_neg (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (-X) = -orbDisplaceNorm γ k X := by
  ext p q
  simp only [Matrix.neg_apply, Lib.orbDisplaceNorm_apply]
  ring

end QD.Lib.OrbDisplace
