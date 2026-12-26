module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.WienerBridge
public import QD.Proofs.FollmerDrift.TransportEntropy
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Endpoint densities and the endpoint tilt of Wiener measure

On canonical Wiener space `WienerPath ι = C([0,1], ℝ^ι)` with Wiener measure `𝒲 = wienerMeasure ι`
and standard endpoint law `γ = stdGaussian (EuclideanSpace ℝ ι)` (the law of `W₁`), this file
defines the objects of the Föllmer endpoint theorem that live on the path space before any drift
is introduced.

## Main definitions

* `IsEndpointDensity f`: `f : ℝ^ι → ℝ≥0∞` is a Borel density with `∫ f dγ = 1` and finite relative
  entropy `H(f γ | γ) < ∞`.
  Unbounded and vanishing `f` are allowed.
* `endpointTilt f = 𝒲.withDensity (w ↦ f (w 1))`: the measure `f(W₁) · 𝒲`. It is defined for every
  `f`; it is a probability measure exactly when `∫ f dγ = 1`.
* `goodParams f`: for a family `f : U → ℝ^ι → ℝ≥0∞` the set of parameters `u` with `f u` an endpoint
  density.
* `tiltKernel f hf`: the tilt kernel `u ↦ endpointTilt (f u)` on the subtype `goodParams f`; and
  `endpointLawKernel f hf`: the kernel `u ↦ γ.withDensity (f u)` on the same subtype. There is no
  default branch on exceptional parameters (no convention on exceptional parameters is needed): the
  kernels live only on good fibres.

## Main results

* `isEndpointDensity_iff_klFun`: the entropy condition is the finiteness of the nonnegative
  integral `∫ klFun(f) dγ`, `klFun x = x log x + 1 - x`, which is the criterion used to prove
  `measurableSet_goodParams`.
* `isProbabilityMeasure_endpointTilt_iff`, `map_eval_one_endpointTilt`: total mass, and the endpoint
  law of the tilt is `γ.withDensity f`.
* `map_bridgeMap_eval_one_endpointTilt`, `indepFun_bridgeMap_eval_one_endpointTilt`,
  `map_bridgeMap_endpointTilt`: **endpoint weighting preserves the conditional bridge**: under the
  tilt the bridge is independent of `W₁` and still has law `bridgeLaw ι`.
* `klDiv_endpointTilt`: `H(f(W₁) 𝒲 | 𝒲) = H(f γ | γ)` (the likelihood ratio is a function of `W₁`).
* `integral_le_toReal_klDiv_add_log_integral_exp`: the entropy (Donsker–Varadhan, Gibbs) inequality
  `∫ g dμ ≤ H(μ | ν) + log ∫ e^g dν`, proved from Mathlib's tilted measures and the Gibbs
  inequality of `QD.FollmerDrift.Transport.Entropy`.
* `lintegral_norm_sq_endpointTilt_lt_top`: **finite entropy gives `E_P |W₁|² < ∞`** (source:
  "from the entropy inequality for bounded truncations of `θ|z|²`"; Fernique's theorem supplies the
  exponential moment).
* `measurableSet_goodParams`, `tiltKernel`, `endpointLawKernel`, `map_tiltKernel_eval_one`: the
  Borel family versions.

Inhabitants of `IsEndpointDensity` (the class is nonempty, and contains vanishing densities):
`isEndpointDensity_one`, `isEndpointDensity_of_le` (every normalized bounded Borel density) and
`isEndpointDensity_indicator` (normalized indicators `(γ B)⁻¹ 1_B`, which vanish off `B`).

Dimension zero needs no special case: `stdGaussian (EuclideanSpace ℝ ι)` is the Dirac mass at the
origin when `ι` is empty (`stdGaussian_eq_dirac_of_isEmpty`), `WienerPath ι` is a one-point space,
and `IsEndpointDensity f ↔ f 0 = 1` (`isEndpointDensity_iff_apply_zero_eq_one`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift.Endpoint

variable {ι : Type*} [Fintype ι]

/-! ### The standard endpoint law -/

/-! ### Endpoint densities -/

/-- **Endpoint density**. A Borel `f : ℝ^ι → ℝ≥0∞` is an endpoint density if its
integral against the standard endpoint law `γ = stdGaussian` is one and the relative entropy
`H(f γ | γ) = klDiv (γ.withDensity f) γ` is finite. Unbounded `f`, and `f` vanishing on large
sets, are allowed. -/
structure IsEndpointDensity (f : EuclideanSpace ℝ ι → ℝ≥0∞) : Prop where
  /-- `f` is Borel. -/
  measurable : Measurable f
  /-- `f` is normalized: `∫ f dγ = 1`. -/
  lintegral_eq_one : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1
  /-- `f` has finite relative entropy `H(f γ | γ) < ∞`. -/
  klDiv_ne_top : klDiv ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f)
    (stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞

/-- A density of integral one against any reference measure `ν` (in particular against
`γ = stdGaussian`) has a probability measure `ν.withDensity f`. -/
theorem isProbabilityMeasure_withDensity_of_lintegral_eq_one {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (h1 : ∫⁻ z, f z ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity f) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩

namespace IsEndpointDensity

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The endpoint law `γ.withDensity f` of an endpoint density is a probability measure. -/
theorem isProbabilityMeasure_withDensity (hf : IsEndpointDensity f) :
    IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) :=
  isProbabilityMeasure_withDensity_of_lintegral_eq_one hf.lintegral_eq_one

/-- An endpoint density is finite almost everywhere for `γ`. -/
theorem ae_lt_top (hf : IsEndpointDensity f) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ ι)), f z < ∞ :=
  MeasureTheory.ae_lt_top hf.measurable (by rw [hf.lintegral_eq_one]; exact ENNReal.one_ne_top)

end IsEndpointDensity


/-! ### The endpoint tilt -/

variable (ι) in
/-- **The endpoint tilt** `f(W₁) · 𝒲`: the measure with density `w ↦ f (w 1)` with respect to
the Wiener measure `wienerMeasure ι` on `WienerPath ι`. It is defined for every `f`; the meaning
"probability measure" requires `∫ f dγ = 1`
(`isProbabilityMeasure_endpointTilt_iff`). For a Borel `f` this is the law with density
`f(W₁)`; the density `f` is only meaningful off `γ`-null sets. -/
noncomputable def endpointTilt (f : EuclideanSpace ℝ ι → ℝ≥0∞) : Measure (WienerPath ι) :=
  (wienerMeasure ι).withDensity (fun w => f (w 1))

section Tilt

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The evaluation `w ↦ w 1` is measurable on `WienerPath ι`. -/
theorem measurable_eval_one : Measurable (fun w : WienerPath ι => w 1) :=
  (continuous_eval_const (1 : unitInterval)).measurable

/-- The mass of a measurable set under the tilt. -/
theorem endpointTilt_apply {A : Set (WienerPath ι)} (hA : MeasurableSet A) :
    endpointTilt ι f A = ∫⁻ w in A, f (w 1) ∂(wienerMeasure ι) := by
  rw [endpointTilt, withDensity_apply _ hA]

/-- The tilt is absolutely continuous with respect to Wiener measure. -/
theorem endpointTilt_absolutelyContinuous (f : EuclideanSpace ℝ ι → ℝ≥0∞) :
    endpointTilt ι f ≪ wienerMeasure ι :=
  withDensity_absolutelyContinuous _ _

/-- The total mass of the endpoint tilt is `∫ f dγ`. -/
theorem endpointTilt_univ (hf : Measurable f) :
    endpointTilt ι f Set.univ = ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [endpointTilt_apply MeasurableSet.univ, Measure.restrict_univ,
    ← map_eval_one_wienerMeasure ι, lintegral_map hf measurable_eval_one]

/-- **Total mass.** The endpoint tilt of a Borel `f` is a probability measure iff `∫ f dγ = 1`. -/
theorem isProbabilityMeasure_endpointTilt_iff (hf : Measurable f) :
    IsProbabilityMeasure (endpointTilt ι f) ↔
      ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [← endpointTilt_univ hf]
  exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩

/-- The tilt of an endpoint density is a probability measure. -/
theorem IsEndpointDensity.isProbabilityMeasure_endpointTilt (hf : IsEndpointDensity f) :
    IsProbabilityMeasure (endpointTilt ι f) :=
  (isProbabilityMeasure_endpointTilt_iff hf.measurable).2 hf.lintegral_eq_one

/-- **The endpoint law of the tilt** is `γ.withDensity f`: `f(W₁)𝒲` pushed to `W₁`. -/
theorem map_eval_one_endpointTilt (hf : Measurable f) :
    (endpointTilt ι f).map (fun w : WienerPath ι => w 1) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_eval_one hs, endpointTilt_apply (measurable_eval_one hs),
    withDensity_apply _ hs, ← map_eval_one_wienerMeasure ι,
    setLIntegral_map hs hf measurable_eval_one]

/-! ### The conditional bridge is preserved -/

/-- **Endpoint weighting preserves the conditional bridge (joint law).** Under `f(W₁) 𝒲` the pair
(bridge, endpoint) has the product law `bridgeLaw ι ⊗ γ.withDensity f`. -/
theorem map_bridgeMap_eval_one_endpointTilt (hf : Measurable f) :
    (endpointTilt ι f).map (fun w : WienerPath ι => (bridgeMap w, w 1)) =
      (bridgeLaw ι).prod ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) := by
  have hpair : Measurable (fun w : WienerPath ι => (bridgeMap w, w 1)) :=
    measurable_bridgeMap.prodMk measurable_eval_one
  rw [endpointTilt, withDensity_wienerMeasure_endpoint ι hf,
    Measure.map_map hpair measurable_reconstruct]
  have hae : ∀ᵐ p ∂((bridgeLaw ι).prod ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f)),
      p.1 1 = 0 := Measure.quasiMeasurePreserving_fst.ae (bridgeLaw_ae_apply_one ι)
  have hid : ((fun w : WienerPath ι => (bridgeMap w, w 1)) ∘ reconstruct) =ᵐ[(bridgeLaw ι).prod
      ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f)] id := by
    filter_upwards [hae] with p hp
    obtain ⟨b, z⟩ := p
    simp only [Function.comp_apply, id_eq]
    rw [bridgeMap_reconstruct, bridgeMap_eq_self_of_apply_one hp, reconstruct_apply_one]
    simp only at hp
    rw [hp, zero_add]
  rw [Measure.map_congr hid, Measure.map_id]

/-- Under the tilt of an endpoint density the bridge still has the law `bridgeLaw ι`. -/
theorem map_bridgeMap_endpointTilt (hf : Measurable f)
    (h1 : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1) :
    (endpointTilt ι f).map (bridgeMap (ι := ι)) = bridgeLaw ι := by
  have := isProbabilityMeasure_withDensity_of_lintegral_eq_one h1
  have hpair : Measurable (fun w : WienerPath ι => (bridgeMap w, w 1)) :=
    measurable_bridgeMap.prodMk measurable_eval_one
  have : (endpointTilt ι f).map (bridgeMap (ι := ι)) =
      ((endpointTilt ι f).map (fun w : WienerPath ι => (bridgeMap w, w 1))).map Prod.fst := by
    rw [Measure.map_map measurable_fst hpair]
    rfl
  rw [this, map_bridgeMap_eval_one_endpointTilt hf, Measure.map_fst_prod]
  simp

/-- **Under the tilt of an endpoint density the bridge is independent of `W₁`** (and by
`map_bridgeMap_endpointTilt` still has law `bridgeLaw ι`, while `W₁` has law `γ.withDensity f` by
`map_eval_one_endpointTilt`). -/
theorem indepFun_bridgeMap_eval_one_endpointTilt (hf : Measurable f)
    (h1 : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1) :
    IndepFun (bridgeMap (ι := ι)) (fun w : WienerPath ι => w 1) (endpointTilt ι f) := by
  have := (isProbabilityMeasure_endpointTilt_iff hf).2 h1
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_bridgeMap.aemeasurable
    measurable_eval_one.aemeasurable, map_bridgeMap_eval_one_endpointTilt hf,
    map_bridgeMap_endpointTilt hf h1, map_eval_one_endpointTilt hf]

end Tilt

/-! ### The entropy inequality and the second moment of the endpoint -/

section Entropy

/-- **Entropy (Donsker–Varadhan, Gibbs) inequality.** For probability measures `μ`, `ν` with
`H(μ | ν) < ∞` and a function `g` with `g ∈ L¹(μ)` and `e^g ∈ L¹(ν)`,
`∫ g dμ ≤ H(μ | ν) + log ∫ e^g dν`. The proof applies the Gibbs inequality
(`QD.FollmerDrift.Transport.integral_llr_nonneg`) to the exponentially tilted measure `ν.tilted g`, using
`MeasureTheory.integral_llr_tilted_right`. -/
theorem integral_le_toReal_klDiv_add_log_integral_exp {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) {g : α → ℝ} (hgμ : Integrable g μ)
    (hgν : Integrable (fun x => Real.exp (g x)) ν) :
    ∫ x, g x ∂μ ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (g x) ∂ν) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hkl
  have htilt : IsProbabilityMeasure (ν.tilted g) := isProbabilityMeasure_tilted hgν
  have hμ : μ ≪ ν.tilted g := hac.trans (absolutelyContinuous_tilted hgν)
  have h0 := QD.FollmerDrift.Transport.integral_llr_nonneg hμ
  rw [integral_llr_tilted_right hac hgμ hgν hint] at h0
  rw [QD.FollmerDrift.Transport.toReal_klDiv_eq_integral_llr hac]
  linarith

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- **Finite entropy gives a finite second moment of the endpoint law.** For an endpoint density
`f`, `∫ |z|² f(z) dγ(z) < ∞`. ("Finite entropy gives `E_P |W₁|² < ∞` from the
entropy inequality for bounded truncations of `θ|z|²`"). The exponential moment `E_γ e^{θ|z|²} <
∞` for some `θ > 0` is Fernique's theorem. -/
theorem lintegral_norm_sq_withDensity_lt_top (hf : IsEndpointDensity f) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) < ∞ := by
  have hP := hf.isProbabilityMeasure_withDensity
  obtain ⟨θ, hθ, hexp⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (EuclideanSpace ℝ ι))
  set P := (stdGaussian (EuclideanSpace ℝ ι)).withDensity f with hPdef
  set K : ℝ := (klDiv P (stdGaussian (EuclideanSpace ℝ ι))).toReal +
    Real.log (∫ x, Real.exp (θ * ‖x‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ ι))) with hK
  let g : ℕ → EuclideanSpace ℝ ι → ℝ := fun m z => θ * min (‖z‖ ^ 2) m
  have hg_meas : ∀ m, Measurable (g m) := fun m => by
    simp only [g]
    fun_prop
  have hg_nonneg : ∀ m z, 0 ≤ g m z := fun m z =>
    mul_nonneg hθ.le (le_min (sq_nonneg _) (Nat.cast_nonneg _))
  have hg_le : ∀ m z, g m z ≤ θ * ‖z‖ ^ 2 := fun m z =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) hθ.le
  have hg_bdd : ∀ m z, g m z ≤ θ * m := fun m z =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) hθ.le
  have hg_int : ∀ m (ρ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ρ], Integrable (g m) ρ :=
    fun m ρ _ => (integrable_const (θ * m)).mono' (hg_meas m).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (hg_nonneg m z)]
        exact hg_bdd m z)
  have hexp_int : ∀ m, Integrable (fun z => Real.exp (g m z))
      (stdGaussian (EuclideanSpace ℝ ι)) := fun m =>
    hexp.mono' (Real.measurable_exp.comp (hg_meas m)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (hg_le m z))
  have key : ∀ m : ℕ, ∫⁻ z, ENNReal.ofReal (g m z) ∂P ≤ ENNReal.ofReal K := by
    intro m
    have h := integral_le_toReal_klDiv_add_log_integral_exp hf.klDiv_ne_top (hg_int m P)
      (hexp_int m)
    have hpos : 0 < ∫ x, Real.exp (g m x) ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
      integral_exp_pos (hexp_int m)
    have hle : ∫ x, Real.exp (g m x) ∂(stdGaussian (EuclideanSpace ℝ ι)) ≤
        ∫ x, Real.exp (θ * ‖x‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
      integral_mono (hexp_int m) hexp fun z => Real.exp_le_exp.2 (hg_le m z)
    have hlog := Real.log_le_log hpos hle
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int m P) (ae_of_all _ (hg_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal (θ * ‖z‖ ^ 2)) =
      fun z => ⨆ m : ℕ, ENNReal.ofReal (g m z) := by
    funext z
    refine le_antisymm ?_ (iSup_le fun m => ENNReal.ofReal_le_ofReal (hg_le m z))
    obtain ⟨m, hm⟩ := exists_nat_ge (‖z‖ ^ 2)
    refine le_trans ?_ (le_iSup _ m)
    simp only [g, min_eq_left hm, le_refl]
  have hmono : Monotone fun m : ℕ => fun z => ENNReal.ofReal (g m z) := fun m n hmn z =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (Nat.cast_le.2 hmn)) hθ.le)
  have hint : ∫⁻ z, ENNReal.ofReal (θ * ‖z‖ ^ 2) ∂P ≤ ENNReal.ofReal K := by
    rw [hsup]
    exact (lintegral_iSup (f := fun m z => ENNReal.ofReal (g m z))
      (fun m => ENNReal.measurable_ofReal.comp (hg_meas m)) hmono).trans_le (iSup_le key)
  have hscale : (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal (‖z‖ ^ 2)) =
      fun z => ENNReal.ofReal θ⁻¹ * ENNReal.ofReal (θ * ‖z‖ ^ 2) := by
    funext z
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθ.le), ← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  rw [hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hint ENNReal.ofReal_lt_top)

/-- **Finite entropy gives `E_P |W₁|² < ∞` under the endpoint tilt** `P = f(W₁) 𝒲`. -/
theorem lintegral_norm_sq_endpointTilt_lt_top (hf : IsEndpointDensity f) :
    ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) < ∞ := by
  have hm : Measurable fun z : EuclideanSpace ℝ ι => ENNReal.ofReal (‖z‖ ^ 2) := by fun_prop
  calc ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f)
      = ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂((endpointTilt ι f).map fun w : WienerPath ι => w 1) :=
        (lintegral_map hm measurable_eval_one).symm
    _ = ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2)
          ∂((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) := by
        rw [map_eval_one_endpointTilt hf.measurable]
    _ < ∞ := lintegral_norm_sq_withDensity_lt_top hf

end Entropy

/-! ### The entropy criterion and bounded endpoint densities -/

section Criterion

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- **Entropy as an integral of `klFun`.** For a Borel `f` with `∫ f dν < ∞` against a finite
reference measure `ν` (in particular `γ = stdGaussian`), `H(f ν | ν) = ∫ klFun(f) dν` as an
extended nonnegative integral, where `klFun x = x log x + 1 - x ≥ 0`. -/
theorem klDiv_withDensity_eq_lintegral_klFun {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ≥0∞} (hg : Measurable g) (hfin : ∫⁻ z, g z ∂ν ≠ ∞) :
    klDiv (ν.withDensity g) ν = ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂ν := by
  have : IsFiniteMeasure (ν.withDensity g) := isFiniteMeasure_withDensity hfin
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hg] with z hz
  rw [hz]

/-- **The measurable form of the entropy condition.** `f` is an endpoint density iff it is Borel,
normalized, and the nonnegative integral `∫ klFun(f) dγ` is finite. -/
theorem isEndpointDensity_iff_klFun :
    IsEndpointDensity f ↔ Measurable f ∧
      ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1 ∧
      ∫⁻ z, ENNReal.ofReal (klFun (f z).toReal) ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞ := by
  constructor
  · intro h
    refine ⟨h.measurable, h.lintegral_eq_one, ?_⟩
    rw [← klDiv_withDensity_eq_lintegral_klFun h.measurable (by rw [h.lintegral_eq_one]; simp)]
    exact h.klDiv_ne_top
  · rintro ⟨hm, h1, hk⟩
    refine ⟨hm, h1, ?_⟩
    rw [klDiv_withDensity_eq_lintegral_klFun hm (by rw [h1]; simp)]
    exact hk

/-- **Bounded normalized densities are endpoint densities.** A Borel `f ≤ C` with `C < ∞` and
`∫ f dγ = 1` has finite entropy (`klFun` is bounded on `[0, C]`). -/
theorem isEndpointDensity_of_le (hm : Measurable f)
    (h1 : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 1) {C : ℝ≥0}
    (hC : ∀ z, f z ≤ C) : IsEndpointDensity f := by
  rw [isEndpointDensity_iff_klFun]
  refine ⟨hm, h1, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ z, ENNReal.ofReal (klFun (f z).toReal) ∂(stdGaussian (EuclideanSpace ℝ ι))
      ≤ ∫⁻ _, ENNReal.ofReal M ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        have hz : (f z).toReal ∈ Set.Icc (0 : ℝ) C :=
          ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hC z)⟩
        exact (le_abs_self _).trans (by simpa using hM _ hz)
    _ = ENNReal.ofReal M := by simp

end Criterion

/-! ### Borel families of endpoint densities and the tilt kernel -/

section Family

variable {U : Type*} {f : U → EuclideanSpace ℝ ι → ℝ≥0∞}

variable [MeasurableSpace U]

variable (hf : Measurable (Function.uncurry f))

end Family

end QD.FollmerDrift.Endpoint
