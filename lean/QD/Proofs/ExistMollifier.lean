module

public import QD.Statements.Exist.ExistMollifier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Proof of the claim `ExistMollifier` (a mollifier kernel exists)

§14.10. The kernel is the normalization of a smooth bump of outer radius one about `0`.
-/

public section

open MeasureTheory

namespace QD.ExistMollifier

theorem proof : QD.ExistMollifier.Stmt := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut = 1 :=
    ⟨⟨2⁻¹, 1, by norm_num, by norm_num⟩, rfl⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.nonneg_normed, φ.integral_normed, fun t ht => ?_⟩
  have hmem : t ∈ Function.support (φ.normed volume) := ht
  rw [φ.support_normed_eq, hφ, mem_ball_zero_iff, Real.norm_eq_abs] at hmem
  exact hmem.le

end QD.ExistMollifier
