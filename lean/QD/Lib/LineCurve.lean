module

public import QD.Lib.LineDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Library: first and second derivatives of a `C²` function along a line

Along a line `x + r w` from a point of an open set on which `f` is `C²`: the derivative near `0`, and the derivative at `0` of the
derivative in the direction of the line, which is the second derivative `D²f(x)[w, w]`.
-/

public section

open Filter
open scoped Topology

namespace QD.Lib.LineCurve

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative along a line of a `C²` function, near the base point. -/
lemma eventually_hasDerivAt_line {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U)
    (w : E) : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => f (x + r • w)) (fderiv ℝ f (x + r • w) w) r := by
  have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => x + r • w) w r := QD.Lib.LineDeriv.hasDerivAt_add_smul x w
  have hmem : ∀ᶠ r : ℝ in 𝓝 0, x + r • w ∈ U :=
    (hl 0).continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact hU.mem_nhds hx)
  filter_upwards [hmem] with r hr
  exact ((hf.contDiffAt (hU.mem_nhds hr)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r (hl r)

/-- The derivative along a line of the derivative in the direction of the line is the second derivative. -/
lemma hasDerivAt_fderiv_line {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U)
    (w : E) : HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • w) w) (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by norm_num)
  have hl : HasDerivAt (fun r : ℝ => x + r • w) w 0 := QD.Lib.LineDeriv.hasDerivAt_add_smul x w 0
  have h0 : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  exact (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasDerivAt 0 h2

end QD.Lib.LineCurve
