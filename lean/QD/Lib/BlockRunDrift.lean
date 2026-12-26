module

public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Lib.Ito
public import QD.Lib.PersistShared
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Library: the block of the resolvent along the path

The block `Z = G_{xy}` is a real linear image of `G` (`blockL`), so Lemma 6.1's decomposition of `G` gives one of `Z`
(`block_decomp`), and with no input drift the drift of the block is `∑_b (G Υ_b G)_{xy}` (`blockL_drift`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.BlockRun

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block `(x, y)` as a real linear map. -/
def blockL (x y : Λ) : (Λ × Fin M → Λ × Fin M → ℂ) →ₗ[ℝ] (Fin M → Fin M → ℂ) where
  toFun Z := fun a b => Z (x, a) (y, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- With no input drift, the drift of the block is the sum of the root blocks. -/
lemma blockL_drift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    blockL x y (Matrix.of.symm (resolventDrift S s G + inputDrift S s G 0)) =
      ((∑ b : Root Λ, block (rootDrift S s G b) x y : Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ) := by
  rw [QD.Lib.PersistShared.inputDrift_zero, add_zero, resolventDrift, Finset.mul_sum, Finset.sum_mul]
  funext a c
  simp [blockL, block, rootDrift, Matrix.sum_apply]

/-- The block commutes with the time integral. -/
lemma blockL_timeIntegral (x y : Λ) {f : ℝ≥0 → Λ × Fin M → Λ × Fin M → ℂ} {t : ℝ≥0}
    (hf : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume ((0 : ℝ≥0) : ℝ) t) :
    blockL x y (timeIntegral f 0 t) = timeIntegral (fun s => blockL x y (f s)) 0 t := by
  unfold timeIntegral
  exact ((blockL x y).toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

end QD.Lib.BlockRun
