module

public import QD.Defs.M2.Displacement

/-!
# Library: the displacement of order zero
-/

public section

namespace QD.Lib.OrbDisplaceZero

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_zero {γ : ℕ → ℝ} (hγ : γ 0 = 1) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ 0 Z = Z := by
  have h0 : multiIndexAbs (0 : Fin 3 → ℕ) = 0 := Finset.sum_const_zero
  ext p q
  simp [orbDisplaceNorm, orbDisplace, displacementMonomial, h0, hγ]

end QD.Lib.OrbDisplaceZero
