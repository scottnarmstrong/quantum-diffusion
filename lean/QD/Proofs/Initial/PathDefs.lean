module

public import QD.Defs.M6.Stopping

/-!
# Proposition 10.3: the strict stopping bounds

"All the bounds defining the stopping time are strict, including at a possible first equality."
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds of (10.10) (`QD.M6.StoppingBounds`), strict (the invertibility clause at `η = 0` is not repeated:
it follows from the distance bound, `QD.Initial.isUnit_transfer_of_distFromWalk`). -/
def StrictBounds (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop : ℝ) (s η : ℝ) (z m : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  matOpNorm H' < CH ∧
  distFromWalk S (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) <
    ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
  (η = 0 →
    relError S (1 - s) (pairT (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x)))
        (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ) <
      ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))) ∧
  (∀ x, ‖g x - m‖ < (M : ℝ) ^ (-0.49 : ℝ)) ∧
  (∀ x y, ‖(twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) - walkKernel S s m m) x y‖ <
    (M : ℝ) ^ (-0.49 : ℝ) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ x y).re <
    Cpos * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, M6.blockMoment (shiftedResolvent H' S s z g) x y < Cmom * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  ∀ x y, ∀ lam : ℝ,
    M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (heightLength (1 - s) η) (shiftedResolvent H' S s z g) x y) lam → lam < Cop

end QD.Initial
