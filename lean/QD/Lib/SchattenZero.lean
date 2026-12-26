module

public import QD.Lib.SchattenNorm

/-!
# Library: the Schatten norm of the zero matrix
-/

@[expose] public section

open Matrix

namespace QD.Lib.SchattenZero

open QD.Lib.SchattenNorm

variable {m n : Type}

lemma schattenNorm_zero' [Fintype m] [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) : schattenNorm p (0 : Matrix m n ℂ) = 0 := by
  have h := schattenNorm_smul hp 0 (0 : Matrix m n ℂ)
  rwa [zero_smul, norm_zero, zero_mul] at h

end QD.Lib.SchattenZero
