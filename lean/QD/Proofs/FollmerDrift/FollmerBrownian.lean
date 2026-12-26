module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerAugmented
public import QD.Proofs.FollmerDrift.WienerBasic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Brownian motion relative to a filtration

On the Wiener carrier `WienerPath ι = C([0,1], ℝ^ι)` (`QD.FollmerDrift.Wiener.Path`) this file defines
the predicate "`B` is a Brownian motion relative to the filtration `𝓕`", which is what the endpoint
(Föllmer) theorem E14 asserts of the compensated path: "`B_t = W_t - ∫₀ᵗ β_s ds` is continuous on
`[0,1]`, is Brownian in the `W`-observation filtration". Brownian motion in Mathlib
(`ProbabilityTheory.IsBrownianReal`) is
scalar and has no filtration, so this is new.

## Main definitions

* `IsBrownianMotion B 𝓕 P`: for a probability space `(Ω, P)`, a filtration `𝓕` and a random
  continuous path `B : Ω → WienerPath ι` (continuity of the paths is part of the type): `B` is
  adapted to `𝓕`, `B 0 = 0` almost surely, and for `s ≤ t` the increment `B t - B s` has law
  `gaussianVec ι (t - s)` and is independent of `𝓕 s`.
* `naturalFiltration B hB`: the natural filtration `σ(B r : r ≤ t)` of a measurable random path.

## Main results

* `IsBrownianMotion.isWienerLaw`, `IsBrownianMotion.map_eq_wienerMeasure`: the law of a Brownian
  motion relative to any filtration is the Wiener measure (the natural filtration of `B` is
  contained in `𝓕`, `naturalFiltration_le`).
* `isBrownianMotion_id_iff`, `isBrownianMotion_wienerMeasure`: the coordinate process of path space
  is Brownian relative to `wienerFiltration ι` under a measure `μ` iff `μ` is a Wiener law
  (`IsWienerLaw`), in particular under `wienerMeasure ι`.
* `IsBrownianMotion.mono`, `IsBrownianMotion.natural`, `isBrownianMotion_natural_iff`: monotonicity
  in the filtration (Brownian relative to `𝓕` implies Brownian relative to any smaller filtration to
  which `B` is adapted, in particular its natural one), and Brownian relative to its own natural
  filtration iff the law is the Wiener measure; `IsBrownianMotion.congr_ae`: almost-sure
  modifications.
* `isBrownianMotion_iff_integral_mul_exp`: **the increment-test characterization** used in the
  proof of E14: `B` is Brownian relative to `𝓕` iff it is adapted, starts at `0` almost surely and
  `E[G exp(i⟪B t - B s, θ⟫)] = E[G] exp(-(t - s)‖θ‖²/2)` for all `s ≤ t`, bounded `𝓕 s`-measurable
  `G` and `θ` (both directions: `IsBrownianMotion.integral_mul_exp_inner`,
  `IsBrownianMotion.of_integral_mul_exp`). The reverse direction uses the uniqueness of
  characteristic functions twice: for `G = 1` it gives the Gaussian law, for `G = 1_A` with
  `A ∈ 𝓕 s` the independence of the increment from `𝓕 s`.
* `IsBrownianMotion.condExp_increment` (`E[B t - B s | 𝓕 s] = 0`),
  `IsBrownianMotion.condExp_inner_mul_inner_increment` (conditional covariance
  `E[⟪u, Δ⟫⟪v, Δ⟫ | 𝓕 s] = (t - s)⟪u, v⟫`), `IsBrownianMotion.condExp_inner_sq_increment`,
  `IsBrownianMotion.condExp_exp_inner_increment` (conditional characteristic function), all from
  `IsBrownianMotion.condExp_comp_increment`; `IsBrownianMotion.martingale`.
* `charFun_gaussianVec`, `integral_id_gaussianVec`, `integral_inner_mul_inner_gaussianVec`: the
  characteristic function, mean and covariance of `gaussianVec`.
* `IsBrownianMotion.augmented`, `IsBrownianMotion.congr_ae_augmented`,
  `IsBrownianMotion.of_integral_mul_exp_augmented`: **the augmented filtration.** An a.e.-defined
  process, such as the compensated innovation of E14, is Brownian relative to the `P`-augmented
  observation filtration `augmentedFiltration 𝓕 P`, and adaptedness to the raw filtration fails in general. A
  Brownian motion relative to
  `𝓕` is one relative to `augmentedFiltration 𝓕 P`; every measurable a.s. modification of a
  Brownian motion relative to the augmentation is again one; the reverse increment test needs
  only adaptedness to the augmentation, with the tests against bounded `𝓕 s`-measurable `G`
  (`law_indep_of_integral_mul_exp` is its measurability-only core).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped unitInterval NNReal Matrix RealInnerProductSpace

namespace QD.FollmerDrift.Follmer

open QD.FollmerDrift.Wiener

/-- **Brownian motion relative to a filtration.** For a probability space `(Ω, P)`, a filtration
`𝓕` of `Ω` indexed by `[0,1]` and a random continuous path `B : Ω → C([0,1], ℝ^ι)`, `B` is a
(standard `ι`-dimensional) Brownian motion relative to `𝓕` if it is adapted to `𝓕`, starts at the
origin almost surely, and for `s ≤ t` the increment `B t - B s` has the centred Gaussian law with
covariance `(t - s) I` and is independent of `𝓕 s`. For `𝓕` the natural filtration this is exactly
`IsWienerLaw (P.map B)` (`isBrownianMotion_natural_iff`).

The filtration is a parameter. For an a.e.-defined process (the compensated innovation of the
endpoint theorem E14) adaptedness to the raw observation filtration fails in general; the
endpoint theorem uses the `P`-augmented filtration `augmentedFiltration 𝓕 P`
(`IsBrownianMotion.augmented`, `IsBrownianMotion.congr_ae_augmented`,
`IsBrownianMotion.of_integral_mul_exp_augmented`), the source's "adaptation up to completion". -/
structure IsBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
    (B : Ω → WienerPath ι) (𝓕 : Filtration unitInterval mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] : Prop where
  /-- Each coordinate `B · t` is `𝓕 t`-measurable. -/
  adapted : StronglyAdapted 𝓕 fun (t : unitInterval) (ω : Ω) => B ω t
  /-- Almost surely the path starts at the origin. -/
  start : ∀ᵐ ω ∂P, B ω 0 = 0
  /-- The increment over `[s, t]` is `N(0, (t - s) I)`. -/
  map_increment (s t : unitInterval) (hst : s ≤ t) :
    P.map (fun ω => B ω t - B ω s) = gaussianVec ι (Real.toNNReal ((t : ℝ) - (s : ℝ)))
  /-- The increment over `[s, t]` is independent of `𝓕 s`. -/
  indep_increment (s t : unitInterval) (hst : s ≤ t) :
    Indep (𝓕 s) (MeasurableSpace.comap (fun ω => B ω t - B ω s) inferInstance) P

section Basic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {B : Ω → WienerPath ι} {𝓕 : Filtration unitInterval mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Each coordinate `ω ↦ B ω t` of a Brownian motion is measurable. -/
lemma IsBrownianMotion.measurable_apply (h : IsBrownianMotion B 𝓕 P) (t : unitInterval) :
    Measurable fun ω => B ω t :=
  ((h.adapted t).measurable).mono (𝓕.le t) le_rfl

/-- A Brownian motion is a measurable map into path space. -/
lemma IsBrownianMotion.measurable (h : IsBrownianMotion B 𝓕 P) : Measurable B :=
  ContinuousMap.measurable_iff_eval.2 h.measurable_apply

/-- If `B` is adapted to `𝓕`, the pull-back of the Wiener filtration `σ(γ r : r ≤ s)` along `B`
is contained in `𝓕 s`. -/
lemma comap_wienerFiltration_le (hB : ∀ t, Measurable[𝓕 t] fun ω => B ω t) (s : unitInterval) :
    MeasurableSpace.comap B (wienerFiltration ι s) ≤ 𝓕 s := by
  have e : wienerFiltration ι s = MeasurableSpace.comap
      (fun (γ : WienerPath ι) (j : Set.Iic s) => γ j.1) inferInstance :=
    Filtration.natural_eq_comap _ _ s
  rw [e, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  let _ : MeasurableSpace Ω := 𝓕 s
  exact measurable_pi_iff.2 fun j => (hB j).mono (𝓕.mono j.2) le_rfl

omit [IsProbabilityMeasure P] in
/-- Independence transfers along a measurable map: `m₁` and `m₂` (σ-algebras on the target) are
independent under the image measure iff their pull-backs are independent under `P`. -/
lemma indep_map_iff_indep_comap {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {f : Ω → Ω'}
    (hf : Measurable f) {m₁ m₂ : MeasurableSpace Ω'} (h₁ : m₁ ≤ mΩ') (h₂ : m₂ ≤ mΩ') :
    @Indep Ω' m₁ m₂ mΩ' (@Measure.map Ω Ω' mΩ mΩ' f P) ↔
      Indep (MeasurableSpace.comap f m₁) (MeasurableSpace.comap f m₂) P := by
  rw [Indep_iff, Indep_iff]
  constructor
  · rintro h _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩
    have := h A C hA hC
    have e1 := Measure.map_apply hf ((h₁ _ hA).inter (h₂ _ hC)) (μ := P)
    have e2 := Measure.map_apply hf (h₁ _ hA) (μ := P)
    have e3 := Measure.map_apply hf (h₂ _ hC) (μ := P)
    rw [e1, e2, e3, Set.preimage_inter] at this
    exact this
  · intro h A C hA hC
    have e1 := Measure.map_apply hf ((h₁ _ hA).inter (h₂ _ hC)) (μ := P)
    have e2 := Measure.map_apply hf (h₁ _ hA) (μ := P)
    have e3 := Measure.map_apply hf (h₂ _ hC) (μ := P)
    rw [e1, e2, e3, Set.preimage_inter]
    exact h _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩

omit [IsProbabilityMeasure P] in
/-- The increment map `γ ↦ γ t - γ s` of path space is measurable. -/
lemma measurable_eval_sub_eval (s t : unitInterval) :
    Measurable fun γ : WienerPath ι => γ t - γ s :=
  (continuous_eval_const t).measurable.sub (continuous_eval_const s).measurable

omit [IsProbabilityMeasure P] in
/-- The σ-algebra generated by the increment `B t - B s` is the pull-back along `B` of the
σ-algebra generated by the increment map of path space. -/
lemma comap_comap_increment (B : Ω → WienerPath ι) (s t : unitInterval) :
    MeasurableSpace.comap B (MeasurableSpace.comap (fun γ : WienerPath ι => γ t - γ s)
      inferInstance) = MeasurableSpace.comap (fun ω => B ω t - B ω s) inferInstance := by
  rw [MeasurableSpace.comap_comp]
  rfl

/-- **A Brownian motion relative to a filtration has the Wiener law.** -/
theorem IsBrownianMotion.isWienerLaw (h : IsBrownianMotion B 𝓕 P) : IsWienerLaw (P.map B) where
  isProbabilityMeasure := inferInstance
  start := by
    have hm : MeasurableSet {γ : WienerPath ι | γ 0 = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
        (continuous_eval_const (0 : unitInterval)).measurable
    rw [ae_map_iff h.measurable.aemeasurable hm]
    exact h.start
  map_increment s t hst := by
    rw [Measure.map_map (measurable_eval_sub_eval s t) h.measurable]
    exact h.map_increment s t hst
  indep_past s t hst := by
    rw [indep_map_iff_indep_comap h.measurable ((wienerFiltration ι).le s)
      (measurable_eval_sub_eval s t).comap_le]
    rw [comap_comap_increment]
    exact indep_of_indep_of_le_left (h.indep_increment s t hst)
      (comap_wienerFiltration_le (fun t => (h.adapted t).measurable) s)

/-- **The law of a Brownian motion is the Wiener measure.** -/
theorem IsBrownianMotion.map_eq_wienerMeasure (h : IsBrownianMotion B 𝓕 P) :
    P.map B = wienerMeasure ι :=
  h.isWienerLaw.eq_wienerMeasure ι


end Basic

section Gaussian

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma posSemidef_smul_one [DecidableEq ι] (v : ℝ≥0) :
    ((v : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul v.2

private lemma dot_smul_one_mulVec [DecidableEq ι] (v : ℝ≥0) (x y : EuclideanSpace ℝ ι) :
    x ⬝ᵥ ((v : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ y = (v : ℝ) * ⟪x, y⟫ := by
  simp [Matrix.smul_mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Characteristic function of `gaussianVec`:** `E exp(i⟪X, θ⟫) = exp(-v‖θ‖²/2)`. -/
theorem charFun_gaussianVec (v : ℝ≥0) (θ : EuclideanSpace ℝ ι) :
    charFun (gaussianVec ι v) θ = Complex.exp (-(((v : ℝ) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  classical
  rw [gaussianVec_eq_multivariateGaussian v, charFun_multivariateGaussian (posSemidef_smul_one v),
    dot_smul_one_mulVec]
  simp

/-- `gaussianVec` is centred. -/
theorem integral_id_gaussianVec (v : ℝ≥0) : ∫ x, x ∂(gaussianVec ι v) = 0 := by
  classical
  rw [gaussianVec_eq_multivariateGaussian v, integral_id_multivariateGaussian]

/-- `gaussianVec` has finite second moment. -/
theorem memLp_id_gaussianVec (v : ℝ≥0) : MemLp id 2 (gaussianVec ι v) := by
  classical
  rw [gaussianVec_eq_multivariateGaussian v]
  exact IsGaussian.memLp_two_id

end Gaussian

section IncrementTest

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {B : Ω → WienerPath ι} {𝓕 : Filtration unitInterval mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma coe_toNNReal_sub {s t : unitInterval} (hst : s ≤ t) :
    ((Real.toNNReal ((t : ℝ) - s) : ℝ≥0) : ℝ) = (t : ℝ) - s :=
  Real.coe_toNNReal _ (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))

/-- **Law and independence of the increments from the tests (measurability-only core of the reverse
increment test).** Let `B` have measurable coordinates and satisfy, for all `s ≤ t`, every bounded
`𝓕 s`-measurable real `G` and every `θ`, `E[G exp(i⟪B t - B s, θ⟫)] = E[G] exp(-(t - s)‖θ‖²/2)`.
Then the increments are `N(0, (t - s) I)` (take `G = 1` and use the uniqueness of characteristic
functions) and independent of `𝓕 s` (take `G = 1_A`, `A ∈ 𝓕 s`: the measure
`A' ↦ P(A ∩ {B t - B s ∈ A'})` has the characteristic function of `P(A) • law(B t - B s)`).
No adaptedness of `B` to `𝓕` is used, so the result serves `IsBrownianMotion.of_integral_mul_exp`
and its augmented variant. -/
theorem law_indep_of_integral_mul_exp (hmeas : ∀ t, Measurable fun ω => B ω t)
    (htest : ∀ s t : unitInterval, s ≤ t → ∀ G : Ω → ℝ, Measurable[𝓕 s] G →
      (∃ C, ∀ ω, |G ω| ≤ C) → ∀ θ : EuclideanSpace ℝ ι,
      ∫ ω, (G ω : ℂ) * Complex.exp (⟪B ω t - B ω s, θ⟫ * Complex.I) ∂P =
        (∫ ω, (G ω : ℂ) ∂P) * Complex.exp (-((((t : ℝ) - s) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ))) :
    (∀ s t : unitInterval, s ≤ t →
      P.map (fun ω => B ω t - B ω s) = gaussianVec ι (Real.toNNReal ((t : ℝ) - s))) ∧
    ∀ s t : unitInterval, s ≤ t →
      Indep (𝓕 s) (MeasurableSpace.comap (fun ω => B ω t - B ω s) inferInstance) P := by
  have hΔ : ∀ s t : unitInterval, Measurable fun ω => B ω t - B ω s :=
    fun s t => (hmeas t).sub (hmeas s)
  have hΦ : ∀ θ : EuclideanSpace ℝ ι,
      Continuous fun z : EuclideanSpace ℝ ι => Complex.exp (⟪z, θ⟫ * Complex.I) :=
    fun θ => by fun_prop
  -- the law of an increment
  have hlaw : ∀ s t : unitInterval, s ≤ t →
      P.map (fun ω => B ω t - B ω s) = gaussianVec ι (Real.toNNReal ((t : ℝ) - s)) := by
    intro s t hst
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    have h1 := htest s t hst (fun _ => 1) measurable_const ⟨1, by simp⟩ θ
    simp only [Complex.ofReal_one, one_mul, integral_const, probReal_univ, Complex.real_smul,
      Complex.ofReal_one, one_mul] at h1
    rw [charFun_apply, integral_map (hΔ s t).aemeasurable (hΦ θ).aestronglyMeasurable, h1,
      charFun_gaussianVec, coe_toNNReal_sub hst]
  refine ⟨hlaw, fun s t hst => ?_⟩
  -- independence of the increment from the past
  rw [Indep_iff]
  rintro A C hA ⟨S, hS, rfl⟩
  have hAm : MeasurableSet A := 𝓕.le s A hA
  have key : (P.restrict A).map (fun ω => B ω t - B ω s) =
      (P A).toNNReal • P.map (fun ω => B ω t - B ω s) := by
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    have h1 := htest s t hst (A.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hA) ⟨1, fun ω => by by_cases h : ω ∈ A <;> simp [h]⟩ θ
    have e1 : ∀ ω, ((A.indicator (fun _ => (1 : ℝ)) ω : ℝ) : ℂ) *
        Complex.exp (⟪B ω t - B ω s, θ⟫ * Complex.I) =
        A.indicator (fun ω => Complex.exp (⟪B ω t - B ω s, θ⟫ * Complex.I)) ω := by
      intro ω
      by_cases h : ω ∈ A <;> simp [h]
    simp_rw [e1] at h1
    rw [integral_indicator hAm] at h1
    have e2 : ∫ ω, ((A.indicator (fun _ => (1 : ℝ)) ω : ℝ) : ℂ) ∂P = ((P A).toReal : ℂ) := by
      rw [integral_complex_ofReal, integral_indicator_const (1 : ℝ) hAm]
      simp [Measure.real]
    rw [e2] at h1
    have hL : charFun ((P.restrict A).map fun ω => B ω t - B ω s) θ =
        ∫ ω in A, Complex.exp (⟪B ω t - B ω s, θ⟫ * Complex.I) ∂P := by
      rw [charFun_apply, integral_map (hΔ s t).aemeasurable (hΦ θ).aestronglyMeasurable]
    have hR : charFun ((P A).toNNReal • P.map fun ω => B ω t - B ω s) θ =
        ((P A).toReal : ℂ) * charFun (P.map fun ω => B ω t - B ω s) θ := by
      rw [charFun_apply, charFun_apply, integral_smul_nnreal_measure, NNReal.smul_def,
        Complex.real_smul, ENNReal.coe_toNNReal_eq_toReal]
    have hP : charFun (P.map fun ω => B ω t - B ω s) θ =
        Complex.exp (-((((t : ℝ) - s) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [hlaw s t hst, charFun_gaussianVec, coe_toNNReal_sub hst]
    rw [hL, hR, hP, h1]
  have h2 := congrArg (fun μ => μ S) key
  simp only [Measure.map_apply (hΔ s t) hS, Measure.coe_smul, Pi.smul_apply,
    Measure.restrict_apply (hΔ s t hS), smul_eq_mul, ENNReal.smul_def] at h2
  rw [Set.inter_comm, h2, ENNReal.coe_toNNReal (measure_ne_top P A)]

/-- **Reverse increment test for the augmented filtration.** Adaptedness is only to the
`P`-augmentation, while the tests are against bounded `𝓕 s`-measurable `G`. Then `B` is a Brownian
motion
relative to `augmentedFiltration 𝓕 P`. -/
theorem IsBrownianMotion.of_integral_mul_exp_augmented
    (hadapt : StronglyAdapted (augmentedFiltration 𝓕 P) fun (t : unitInterval) (ω : Ω) => B ω t)
    (hstart : ∀ᵐ ω ∂P, B ω 0 = 0)
    (htest : ∀ s t : unitInterval, s ≤ t → ∀ G : Ω → ℝ, Measurable[𝓕 s] G →
      (∃ C, ∀ ω, |G ω| ≤ C) → ∀ θ : EuclideanSpace ℝ ι,
      ∫ ω, (G ω : ℂ) * Complex.exp (⟪B ω t - B ω s, θ⟫ * Complex.I) ∂P =
        (∫ ω, (G ω : ℂ) ∂P) * Complex.exp (-((((t : ℝ) - s) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ))) :
    IsBrownianMotion B (augmentedFiltration 𝓕 P) P := by
  have hmeas : ∀ t, Measurable fun ω => B ω t := fun t =>
    (hadapt t).measurable.mono ((augmentedFiltration 𝓕 P).le t) le_rfl
  obtain ⟨hlaw, hind⟩ := law_indep_of_integral_mul_exp (𝓕 := 𝓕) hmeas htest
  exact ⟨hadapt, hstart, hlaw, fun s t hst =>
    indep_augmentedFiltration 𝓕 ((hmeas t).sub (hmeas s)).comap_le (hind s t hst)⟩

end IncrementTest

section Conditional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {B : Ω → WienerPath ι} {𝓕 : Filtration unitInterval mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

end Conditional

end QD.FollmerDrift.Follmer
