module

public import QD.Lib.LineDeriv
public import QD.Lib.LineCurve
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating an identity which holds along a curve

If a linear function of `Φ(c(x))` vanishes for all `x` near `0`, then so do the same linear function of `DΦ(c 0)[c' 0]` and of
`D²Φ(c 0)[c' 0, c' 0] + DΦ(c 0)[c'' 0]`. These are the "first derivatives" and the "generator" of the last paragraph of the proof of
lemma 6.3 (proof of Lemma 6.3).
-/

public section

open Filter
open scoped Topology

namespace QD.M2Cancellation

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The first derivative of an identity along a curve. -/
lemma first_of_curve (L : F →L[ℝ] G) {Φ : E → F} {c : ℝ → E} {v : E} (hΦ : ContDiffAt ℝ 2 Φ (c 0))
    (hc : HasDerivAt c v 0) (h0 : ∀ᶠ x in 𝓝 (0 : ℝ), L (Φ (c x)) = 0) : L (fderiv ℝ Φ (c 0) v) = 0 := by
  have h1 : HasDerivAt (fun x => L (Φ (c x))) (L (fderiv ℝ Φ (c 0) v)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ((hΦ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hc)
  have h2 : HasDerivAt (fun x => L (Φ (c x))) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq h0
  exact h1.unique h2

/-- The second derivative of an identity along a curve. -/
lemma second_of_curve (L : F →L[ℝ] G) {Φ : E → F} {c c' : ℝ → E} {c'' : E} (hΦ : ContDiffAt ℝ 2 Φ (c 0))
    (hc : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt c (c' x) x) (hc' : HasDerivAt c' c'' 0)
    (h0 : ∀ᶠ x in 𝓝 (0 : ℝ), L (Φ (c x)) = 0) :
    L (fderiv ℝ (fderiv ℝ Φ) (c 0) (c' 0) (c' 0) + fderiv ℝ Φ (c 0) c'') = 0 := by
  have hc0 : HasDerivAt c (c' 0) 0 := hc.self_of_nhds
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 Φ (c x) :=
    hc0.continuousAt.eventually (hΦ.eventually (by simp))
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), L (fderiv ℝ Φ (c x) (c' x)) = 0 := by
    filter_upwards [hnear, hc, h0.eventually_nhds] with x hx hcx h0x
    have e1 : HasDerivAt (fun y => L (Φ (c y))) (L (fderiv ℝ Φ (c x) (c' x))) x :=
      L.hasFDerivAt.comp_hasDerivAt x ((hx.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt x hcx)
    have e2 : HasDerivAt (fun y => L (Φ (c y))) 0 x := (hasDerivAt_const x (0 : G)).congr_of_eventuallyEq h0x
    exact e1.unique e2
  have h2 : HasDerivAt (fun x => fderiv ℝ Φ (c x)) (fderiv ℝ (fderiv ℝ Φ) (c 0) (c' 0)) 0 :=
    (((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt 0 hc0
  have h3 := L.hasFDerivAt.comp_hasDerivAt 0 (h2.clm_apply hc')
  have h4 : HasDerivAt (fun x => L (fderiv ℝ Φ (c x) (c' x))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq h1
  exact h3.unique h4

end QD.M2Cancellation
