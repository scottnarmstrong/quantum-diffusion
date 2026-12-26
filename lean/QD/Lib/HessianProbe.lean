module

public import QD.Defs.M11.Response
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Library: test functions with a prescribed Hessian at the origin

§4.1 (the form determines the symmetric matrix `a_M`): to read a coefficient matrix off a
second-order operator, one needs smooth compactly supported functions on `ℝ³` with prescribed second partial derivatives at `0`.
The radial cutoff `χ(x) = smoothTransition(2 - |x|²)` is `1` for `|x| ≤ 1` and `0` for `|x|² ≥ 2`; the probe
`c x_k x_l χ(x)` has `∂_i∂_j = c (δ_{ik}δ_{jl} + δ_{il}δ_{jk})` at `0`. Also: the second partials of a smooth compactly supported
function are smooth and compactly supported, and they depend only on the germ of the function.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace QD.Lib.HessianProbe

/-- The radial cutoff `χ(x) = smoothTransition(2 - |x|²)`. -/
noncomputable def cutoff (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2)

lemma contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma cutoff_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1) : cutoff x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

lemma hasCompactSupport_cutoff : HasCompactSupport cutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) fun x hx => ?_
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  nlinarith

lemma cutoff_norm_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ = ‖y‖) : cutoff x = cutoff y := by
  rw [cutoff, cutoff, h]

/-- The probe `c x_k x_l χ(x)`. -/
noncomputable def probe (c : ℂ) (k l : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  c * ((x.ofLp k * x.ofLp l * cutoff x : ℝ) : ℂ)

lemma contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp k :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

lemma contDiff_probe (c : ℂ) (k l : Fin 3) : ContDiff ℝ ∞ (probe c k l) := by
  unfold probe
  refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
  exact ((contDiff_coord k).mul (contDiff_coord l)).mul contDiff_cutoff

lemma hasCompactSupport_probe (c : ℂ) (k l : Fin 3) : HasCompactSupport (probe c k l) := by
  have h : HasCompactSupport fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp k * x.ofLp l * cutoff x :=
    hasCompactSupport_cutoff.mul_left
  exact (h.comp_left Complex.ofReal_zero).mul_left

/-- Second partials depend only on the germ. -/
lemma secondPartial_congr {u v : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} (h : u =ᶠ[𝓝 x] v)
    (i j : Fin 3) : secondPartial u i j x = secondPartial v i j x := by
  unfold secondPartial
  have k : (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ v y (EuclideanSpace.single j 1) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [k.fderiv_eq]

lemma probe_eventuallyEq (c : ℂ) (k l : Fin 3) :
    probe c k l =ᶠ[𝓝 0] fun x => c * ((x.ofLp k * x.ofLp l : ℝ) : ℂ) := by
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp only [probe, cutoff_eq_one hx, mul_one]

lemma hasFDerivAt_coord (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y.ofLp k) (EuclideanSpace.proj k : _ →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

/-- The derivative of the monomial `c x_k x_l`. -/
lemma fderiv_monomial (c : ℂ) (k l : Fin 3) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => c * ((y.ofLp k * y.ofLp l : ℝ) : ℂ)) x v =
      c * ((v.ofLp k * x.ofLp l + x.ofLp k * v.ofLp l : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => c * ((y.ofLp k * y.ofLp l : ℝ) : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_coord k x).mul (hasFDerivAt_coord l x))).const_mul c
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    add_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  push_cast
  ring

/-- The derivative of the linear function `c (a x_k + b x_l)`. -/
lemma fderiv_linear (c : ℂ) (a b : ℝ) (k l : Fin 3) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => c * ((a * y.ofLp k + y.ofLp l * b : ℝ) : ℂ)) x v =
      c * ((a * v.ofLp k + v.ofLp l * b : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => c * ((a * y.ofLp k + y.ofLp l * b : ℝ) : ℂ)) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (((hasFDerivAt_coord k x).const_mul a).add ((hasFDerivAt_coord l x).mul_const b))).const_mul c
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    add_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  push_cast
  ring

lemma single_apply_real (j k : Fin 3) :
    (EuclideanSpace.single j (1 : ℝ)).ofLp k = if k = j then 1 else 0 := by
  simp [EuclideanSpace.single]

/-- **The Hessian of the probe at `0`**: `∂_i∂_j (c x_k x_l χ)(0) = c (δ_{ik}δ_{jl} + δ_{il}δ_{jk})`. -/
lemma secondPartial_probe (c : ℂ) (k l i j : Fin 3) :
    secondPartial (probe c k l) i j 0 =
      c * (((if k = j then 1 else 0) * (if l = i then 1 else 0) +
        (if k = i then 1 else 0) * (if l = j then 1 else 0) : ℝ) : ℂ) := by
  rw [secondPartial_congr (probe_eventuallyEq c k l)]
  unfold secondPartial
  have e : (fun y : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => c * ((y.ofLp k * y.ofLp l : ℝ) : ℂ)) y
        (EuclideanSpace.single j 1)) =
      fun y => c * (((if k = j then 1 else 0) * y.ofLp l + y.ofLp k * (if l = j then 1 else 0) : ℝ) : ℂ) := by
    funext y
    rw [fderiv_monomial, single_apply_real, single_apply_real]
  rw [e, fderiv_linear, single_apply_real, single_apply_real]

/-- Second partials of a smooth function are smooth. -/
lemma contDiff_secondPartial {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => secondPartial u i j x) := by
  unfold secondPartial
  have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ u y (EuclideanSpace.single j 1) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

end QD.Lib.HessianProbe
