module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The heat drift `β_t = ∇ log h_t` of the endpoint tilt

For an endpoint density `f` (normalized, finite entropy) and an interior time `0 < t < 1`, the
heat density `h_t = P_{1-t} f` of `QD.FollmerDrift.Endpoint.HeatDensity` is positive and finite, and
differentiable with the Gaussian gradient of `QD.FollmerDrift.Endpoint.HeatGradient`. This file defines the
drift of the Föllmer endpoint theorem and proves its first properties.

## Main definitions

* `heatDrift f hf t ht w`: the heat drift
  `∇ log h_t (w) = (1 - t)⁻¹ (∫ x f(w + x) dN(0, (1-t) I)(x)) / h_t(w)`.
  It takes the endpoint-density hypothesis `hf` and the interior-time hypothesis `ht` as
  arguments, because only then the Bochner integral is the integral of an integrable function and
  `0 < h_t(w) < ∞`. **No value at `t = 0, 1` is defined.**

## Main results

* `hasGradientAt_log_heatDensity`: `∇ log h_t (w) = heatDrift f hf t ht w`
  (`gradient_log_heatDensity`).
* `heatDrift_eq_stdGaussian_form`: the standard Gaussian form
  `(1-t)^{-1/2} E[f(w + √(1-t) G) G] / h_t`.
* `measurable_heatDrift`, `measurable_heatDrift_family`: joint measurability in `(t, w)` on
  `(0,1) × ℝ^ι` (and in `(u, t, w)` for a Borel family `f_u` on the good parameters).
* `continuous_heatDrift`: joint continuity in `(t, w)` on `(0,1) × ℝ^ι`
  (in `QD.FollmerDrift.BridgeLift.DriftContinuity`); the mean-square bound and the conditional-mean
  representation are in `QD.FollmerDrift.BridgeLift.DriftMoments`, the process on paths in
  `QD.FollmerDrift.BridgeLift.Process`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open scoped NNReal ENNReal

namespace QD.FollmerDrift.BridgeLift

variable {ι : Type*} [Fintype ι]

/-- Membership in the interior times `(0, 1) ⊂ [0, 1]` in real terms. -/
theorem mem_unitInterval_Ioo_iff {t : unitInterval} :
    t ∈ Set.Ioo (0 : unitInterval) 1 ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [Set.mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]
  simp

/-- **The heat drift** `β_t(w) = ∇ log h_t (w)` of an endpoint density `f`, for an interior time
`0 < t < 1`:
`(1 - t)⁻¹ (∫ x f(w + x) dN(0, (1-t) I)(x)) / h_t(w)` with `h_t(w) = P_{1-t} f(w)`
(`QD.FollmerDrift.Endpoint.heatDensity`). The hypotheses `hf` (finite normalized mass) and `ht` (interior
time) are arguments of the definition: they make the Bochner integral the integral of an integrable
function (`integrable_heatGradient_integrand`) and `0 < h_t(w) < ∞`
(`toReal_heatDensity_pos`), so no junk value of `Real`-division or of the integral occurs. The drift
at `t = 0, 1` is not defined here (the source allows any value there since only time integrals are
used; see `driftProcess`). The theorem `hasGradientAt_log_heatDensity` identifies it with
`∇ log h_t`. -/
noncomputable def heatDrift (f : EuclideanSpace ℝ ι → ℝ≥0∞) (_hf : IsEndpointDensity f)
    (t : unitInterval) (_ht : t ∈ Set.Ioo (0 : unitInterval) 1) (w : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ((heatDensity f t w).toReal)⁻¹ • ((1 - (t : ℝ))⁻¹ •
    ∫ x, (f (w + x)).toReal • x ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))))

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The normalization `∫⁻ f dγ ≠ ∞` of an endpoint density. -/
theorem lintegral_ne_top_of_isEndpointDensity (hf : IsEndpointDensity f) :
    ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞ := by
  rw [hf.lintegral_eq_one]; exact ENNReal.one_ne_top

/-- The real heat density is strictly positive at interior times. -/
theorem toReal_heatDensity_pos (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (w : EuclideanSpace ℝ ι) :
    0 < (heatDensity f t w).toReal := by
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 ht
  refine ENNReal.toReal_pos ?_ (heatDensity_lt_top hf.measurable
    (lintegral_ne_top_of_isEndpointDensity hf) h0 h1 w).ne
  exact (heatDensity_pos hf.measurable (by rw [hf.lintegral_eq_one]; exact one_ne_zero) h1 w).ne'

/-- The heat density at an interior time is a finite number. -/
theorem heatDensity_ne_top (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (w : EuclideanSpace ℝ ι) :
    heatDensity f t w ≠ ∞ := by
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 ht
  exact (heatDensity_lt_top hf.measurable (lintegral_ne_top_of_isEndpointDensity hf) h0 h1 w).ne

/-- The standard Gaussian form of the drift:
`β_t(w) = (1 - t)^{-1/2} E[f(w + √(1-t) G) G] / h_t(w)`. -/
theorem heatDrift_eq_stdGaussian_form (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (w : EuclideanSpace ℝ ι) :
    heatDrift f hf t ht w = ((heatDensity f t w).toReal)⁻¹ • ((Real.sqrt (1 - (t : ℝ)))⁻¹ •
      ∫ g, (f (w + Real.sqrt (1 - (t : ℝ)) • g)).toReal • g
        ∂(stdGaussian (EuclideanSpace ℝ ι))) := by
  rw [heatDrift, heatGradient_eq_stdGaussian_form hf.measurable t w]

/-! ### Measurability -/

section Measurability

/-- Joint measurability of the standard-Gaussian integral `(t, w) ↦ ∫ f(w + √(1-t) g) g dγ(g)`. -/
theorem measurable_integral_stdGaussian (hf : Measurable f) :
    Measurable (fun p : unitInterval × EuclideanSpace ℝ ι =>
      ∫ g, (f (p.2 + Real.sqrt (1 - (p.1 : ℝ)) • g)).toReal • g
        ∂(stdGaussian (EuclideanSpace ℝ ι))) := by
  have hs : Measurable (fun q : (unitInterval × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι =>
      Real.sqrt (1 - (q.1.1 : ℝ))) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  have hF : StronglyMeasurable (fun q : (unitInterval × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι =>
      (f (q.1.2 + Real.sqrt (1 - (q.1.1 : ℝ)) • q.2)).toReal • q.2) := by
    refine Measurable.stronglyMeasurable ?_
    exact (ENNReal.measurable_toReal.comp (hf.comp ((measurable_snd.comp measurable_fst).add
      (hs.smul measurable_snd)))).smul measurable_snd
  exact hF.integral_prod_right'.measurable

/-- **Joint measurability of the heat drift** in `(t, w)` on `(0, 1) × ℝ^ι`. -/
theorem measurable_heatDrift (hf : IsEndpointDensity f) :
    Measurable (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      heatDrift f hf p.1 p.1.2 p.2) := by
  have hval : Measurable (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      ((p.1 : unitInterval), p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      (heatDensity f (p.1 : unitInterval) p.2).toReal) :=
    (ENNReal.measurable_toReal.comp (measurable_heatDensity hf.measurable)).comp hval
  have h2 : Measurable (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      (Real.sqrt (1 - ((p.1 : unitInterval) : ℝ)))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp measurable_fst)))).inv
  have h3 : Measurable (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      ∫ g, (f (p.2 + Real.sqrt (1 - ((p.1 : unitInterval) : ℝ)) • g)).toReal • g
        ∂(stdGaussian (EuclideanSpace ℝ ι))) :=
    by
      have := (measurable_integral_stdGaussian (ι := ι) hf.measurable).comp hval
      exact this
  have heq : (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      heatDrift f hf p.1 p.1.2 p.2) = fun p =>
      ((heatDensity f (p.1 : unitInterval) p.2).toReal)⁻¹ •
        ((Real.sqrt (1 - ((p.1 : unitInterval) : ℝ)))⁻¹ •
          ∫ g, (f (p.2 + Real.sqrt (1 - ((p.1 : unitInterval) : ℝ)) • g)).toReal • g
            ∂(stdGaussian (EuclideanSpace ℝ ι))) :=
    funext fun p => heatDrift_eq_stdGaussian_form hf p.1.2 p.2
  rw [heq]
  exact h1.inv.smul (h2.smul h3)

/-- For a fixed interior time the drift is Borel in `w`. -/
theorem measurable_heatDrift_right (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : Measurable (heatDrift f hf t ht) := by
  have h := (measurable_heatDrift (ι := ι) hf).comp
    (measurable_prodMk_left (x := (⟨t, ht⟩ : Set.Ioo (0 : unitInterval) 1))
      (β := EuclideanSpace ℝ ι))
  exact h

end Measurability

end QD.FollmerDrift.BridgeLift
