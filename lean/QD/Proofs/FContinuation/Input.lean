module

public import QD.Defs.M2.Directions
public import QD.Lib.Direction

/-!
# Proposition 11.5: the input on the Brownian interval is Hermitian

§11 (the setting of §11: a Hermitian input moved by the Brownian family along Hermitian
directions). On `[s_J, s_fin]` the input is the Hermitian start value plus real multiples of the Hermitian directions.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input of a Brownian interval is Hermitian at every time of the interval. -/
lemma isHermitian_input {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ sF : ℝ≥0}
    (hB : IsBrownianInterval ℱ S W H' sJ sF) {t : ℝ≥0} (ht : sJ ≤ t) (htF : t ≤ sF) (ω : Ω) :
    (H' t ω).IsHermitian := by
  rw [hB.2.2 t ht htF ω]
  refine (hB.2.1 ω).add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def,
    Complex.conj_ofReal]

end QD.FContinuation
