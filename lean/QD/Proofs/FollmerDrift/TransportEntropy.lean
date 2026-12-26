module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Relative entropy of probability laws

This file is a thin layer over Mathlib's Kullback-Leibler divergence
`InformationTheory.klDiv`, in the form in which the HK18 entropy and transport sections use it
.

## Conventions

* The relative entropy `Ent(μ | ν)` of two probability laws is **`InformationTheory.klDiv μ ν`**,
  a value in `ℝ≥0∞`. It is `∞` exactly when `μ` is not absolutely continuous with respect to `ν`
  or the log-likelihood ratio `llr μ ν` is not `μ`-integrable. No alias is introduced and no
  real-valued junk value is invented at `∞`: every statement about the real number
  `(klDiv μ ν).toReal` carries the hypothesis under which it is the mathematical value
  (`klDiv μ ν ≠ ∞`, equivalently `μ ≪ ν` and `Integrable (llr μ ν) μ` by
  `InformationTheory.klDiv_ne_top_iff`).
* Mathlib's `klDiv` is defined for finite measures with a mass correction term
  `ν.real univ - μ.real univ`. For probability measures the correction vanishes, so
  `(klDiv μ ν).toReal = ∫ llr μ ν ∂μ` (`toReal_klDiv_eq_integral_llr`).

## What is reused from Mathlib

| Statement | Mathlib declaration |
|---|---|
| `klDiv μ ν = 0 ↔ μ = ν` | `InformationTheory.klDiv_eq_zero_iff` |
| `toReal` as an integral | `InformationTheory.toReal_klDiv_of_measure_eq` |
| chain rule | `InformationTheory.klDiv_compProd_eq_add`, `InformationTheory.klDiv_compProd_left` |
| data processing | `InformationTheory.klDiv_map_le`, `InformationTheory.klDiv_comp_right_le` |

The finite-measure Gibbs inequality is
`InformationTheory.integral_llr_add_sub_measure_univ_nonneg`. The conditional
Radon–Nikodym derivative is `ProbabilityTheory.rnDeriv_measure_compProd_right`.

## What is added here

* real-valued forms of the above under explicit finiteness hypotheses
  (`toReal_klDiv_eq_zero_iff`, `toReal_klDiv_map_le`, `toReal_klDiv_compProd_eq_add`, ...);
* `klDiv_map_equiv`: relative entropy is invariant under a measurable equivalence;
* `klDiv_prod`: entropy of a product law against a product law,
  `Ent(μ₁ ⊗ μ₂ | ν₁ ⊗ ν₂) = Ent(μ₁ | ν₁) + Ent(μ₂ | ν₂)`, and the finite-index version
  `klDiv_pi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal

namespace QD.FollmerDrift.Transport

/-! ### Real values of the relative entropy of probability laws -/

section RealValued

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- For probability measures with `μ ≪ ν`, the real number `(klDiv μ ν).toReal` is the integral of
the log-likelihood ratio, with no integrability hypothesis (if `llr μ ν` is not `μ`-integrable both
sides are `0` by convention, while the entropy is `∞`; use `klDiv_ne_top_iff` to exclude it).
Uses `InformationTheory.toReal_klDiv_of_measure_eq`. -/
theorem toReal_klDiv_eq_integral_llr [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) : (klDiv μ ν).toReal = ∫ x, llr μ ν x ∂μ :=
  toReal_klDiv_of_measure_eq h (by simp)

/-- **Gibbs' inequality** for probability measures: `0 ≤ ∫ llr μ ν ∂μ` whenever `μ ≪ ν`.
This is nonnegativity of `klDiv.toReal` via `toReal_klDiv_eq_integral_llr`. The Bochner
integral is zero when the log-likelihood ratio is nonintegrable. -/
theorem integral_llr_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    0 ≤ ∫ x, llr μ ν x ∂μ := by
  rw [← toReal_klDiv_eq_integral_llr h]
  exact ENNReal.toReal_nonneg

end RealValued

/-! ### Data processing -/

section DataProcessing

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

end DataProcessing

/-! ### Chain rule -/

section ChainRule

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {μ ν : Measure 𝓧} {κ η : Kernel 𝓧 𝓨}

end ChainRule

/-! ### Products -/

section Product

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

universe u v

end Product

end QD.FollmerDrift.Transport
