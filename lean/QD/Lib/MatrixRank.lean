module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-!
# Library: subadditivity of the rank of complex matrices
-/

@[expose] public section

open Matrix

namespace QD.Lib.MatrixRank

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype l] [DecidableEq m] [DecidableEq n] in
theorem rank_add_le (X Y : Matrix l m ℂ) : (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

end QD.Lib.MatrixRank
