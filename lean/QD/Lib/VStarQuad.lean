module

public import QD.Lib.RandomLocalCore
public import QD.Defs.M13.Solution
public import Mathlib.Topology.Instances.Matrix

/-!
# Library: continuity of `v_*` and of the quadratic form `q·Dq`

`v_*(E) = Im m_sc(E + i0)` is continuous on `ℝ` (`v_*(E) = √(4 - E²)/2`, `QD.Lib.RandomLocalCore.vStarReal_eq`);
`D ↦ q·Dq` is continuous and homogeneous, `(cD)·q·q = c (q·Dq)`. Written for Proposition 21.1 (measurability of the
weight
`e^{-|t| q·𝒟(λ)q}`, `𝒟 = (2v_*/ρ) a`); Proposition 22.3 needs the same facts (RACE RULE).
-/

@[expose] public section

namespace QD.Lib.VStarQuad

lemma continuous_vStarReal : Continuous vStarReal := by
  have e : vStarReal = fun E => Real.sqrt (4 - E ^ 2) / 2 := funext QD.Lib.RandomLocalCore.vStarReal_eq
  rw [e]
  fun_prop

lemma quadForm_smul (c : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (q : R3) : quadForm (c • D) q = c * quadForm D q := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma continuous_quadForm (q : R3) : Continuous fun D : Matrix (Fin 3) (Fin 3) ℝ => quadForm D q := by
  unfold quadForm
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

end QD.Lib.VStarQuad
