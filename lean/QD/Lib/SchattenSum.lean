module

public import QD.Lib.SchattenNorm
public import QD.Lib.SchattenZero
public import QD.Statements.Background.SchattenInequalities

/-!
# Library: the triangle inequality of the Schatten norm over finite sums
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.Lib.SchattenSum

open QD.Lib.SchattenNorm QD.Lib.SchattenZero

variable {κ m n : Type}

/-- The triangle inequality over a finite sum, from `SchattenInequalities`. -/
lemma schattenNorm_sum_le [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {p : ℝ} (hp : 1 ≤ p) (s : Finset κ)
    (A : κ → Matrix m n ℂ) : schattenNorm p (∑ j ∈ s, A j) ≤ ∑ j ∈ s, schattenNorm p (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, schattenNorm_zero' (by linarith)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((hSI m m n).1 p hp (A a) _).trans (add_le_add_right ih _)

lemma schattenNorm_sum_smul_le [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {p : ℝ} (hp : 1 ≤ p) (s : Finset κ)
    (c : κ → ℂ) (A : κ → Matrix m n ℂ) :
    schattenNorm p (∑ j ∈ s, c j • A j) ≤ ∑ j ∈ s, ‖c j‖ * schattenNorm p (A j) := by
  refine (schattenNorm_sum_le hSI hp s _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [schattenNorm_smul (by linarith)]

end QD.Lib.SchattenSum
