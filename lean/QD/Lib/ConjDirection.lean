module

public import QD.Defs.M2.Directions

/-!
# Library: conjugation of the Brownian directions

Conjugation of the entries changes the sign of the imaginary directions (proof of Lemma 14.12).
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace QD.Lib.ConjDirection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The imaginary directions. -/
def isImag : CubeDirection Λ M → Bool
  | .inl _ => false
  | .inr (.inl (_, r)) => r
  | .inr (.inr (_, _, _, r)) => r

lemma map_conj_hermPair {ι : Type*} [DecidableEq ι] (p q : ι) (w : ℂ) :
    (hermPair p q w).map (starRingEnd ℂ) = hermPair p q (conj w) := by
  ext r t
  simp only [map_apply, hermPair, map_add, apply_ite (starRingEnd ℂ), map_zero]

lemma hermPair_neg {ι : Type*} [DecidableEq ι] (p q : ι) (w : ℂ) : hermPair p q (-w) = -hermPair p q w := by
  ext r t
  simp only [hermPair, Matrix.neg_apply, map_neg]
  split_ifs <;> simp [add_comm]

lemma map_conj_direction (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) :
    (direction S ι).map (starRingEnd ℂ) = if isImag ι then -direction S ι else direction S ι := by
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · ext r t
    rw [Matrix.map_apply]
    simp [direction, isImag, apply_ite (starRingEnd ℂ)]
  · cases im <;> simp [direction, map_conj_hermPair, isImag, hermPair_neg]
  · cases im <;> simp [direction, map_conj_hermPair, isImag, hermPair_neg]

end QD.Lib.ConjDirection
