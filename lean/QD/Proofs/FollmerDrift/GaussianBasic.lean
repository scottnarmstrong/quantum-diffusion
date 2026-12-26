module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Centered finite Gaussian laws

The covariance is a positive semidefinite matrix, so its null directions are allowed.
The carrier is the ordinary finite product of real coordinate spaces.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder RealInnerProductSpace

namespace QD.FollmerDrift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C : Matrix ι ι ℝ}

/-- The centered Gaussian law on real configurations with covariance kernel
`C i j = E[x i * x j]` in the unweighted pairing `x ⬝ᵥ t`. Its characteristic
function is `E[exp(i (x ⬝ᵥ t))] = exp(-(t ⬝ᵥ C *ᵥ t) / 2)`.
For a covariance operator given in the weighted pairing `w * ∑ i, x i * t i`,
divide its matrix by `w` to get this kernel. The quadrature weight is
`ℓᵢ⁻⁴` in HS-ENGINE A06 and `a⁴` at spatial mesh `a`. -/
@[expose] noncomputable def gaussianPi (C : Matrix ι ι ℝ) (_hC : C.PosSemidef) :
    Measure (ι → ℝ) :=
  (multivariateGaussian 0 C).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ))

/-- The centered finite Gaussian law has total mass one. -/
instance isProbabilityMeasure_gaussianPi (hC : C.PosSemidef) :
    IsProbabilityMeasure (gaussianPi C hC) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The characteristic function in the finite coordinate pairing. -/
theorem charFun_gaussianPi (hC : C.PosSemidef) (t : ι → ℝ) :
    ∫ x, Complex.exp ((↑(x ⬝ᵥ t) : ℂ) * Complex.I) ∂gaussianPi C hC =
      Complex.exp (-(↑(t ⬝ᵥ C *ᵥ t) : ℂ) / 2) := by
  rw [gaussianPi, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ = charFun (multivariateGaussian 0 C) (toLp 2 t) := by
      rw [charFun_apply]
      congr 1
      funext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        PiLp.coe_continuousLinearEquiv, dotProduct, mul_comm]
    _ = _ := by simp [charFun_multivariateGaussian hC, neg_div]

/-- A measure with the centered Gaussian characteristic function is the Gaussian law. -/
theorem eq_gaussianPi_of_charFun (hC : C.PosSemidef) (μ : Measure (ι → ℝ))
    (hμ : ∀ t : ι → ℝ,
      ∫ x, Complex.exp ((↑(x ⬝ᵥ t) : ℂ) * Complex.I) ∂μ =
        Complex.exp (-(↑(t ⬝ᵥ C *ᵥ t) : ℂ) / 2)) :
    μ = gaussianPi C hC := by
  have hmass := hμ 0
  simp only [dotProduct_zero, Matrix.mulVec_zero, Complex.ofReal_zero,
    Complex.exp_zero, neg_zero, zero_div, integral_const] at hmass
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 fun hinf ↦ by
    simp [Measure.real, hinf] at hmass⟩
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  apply e.symm.map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  simp only [charFun_apply, integral_map_equiv]
  have hpair (x : ι → ℝ) : ⟪e.symm x, t⟫ = x ⬝ᵥ ofLp t := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [hpair, hμ, charFun_gaussianPi hC]

end QD.FollmerDrift
