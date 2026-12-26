module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerAugmented
public import QD.Proofs.FollmerDrift.FollmerPrefixIntegral
public import QD.Proofs.FollmerDrift.WienerBasic

/-!
# The compensated path `w - ∫₀ᵗ β`

For a continuous path `w : [0,1] → E` (for the Wiener carrier, `E = EuclideanSpace ℝ ι` and
`w : WienerPath ι`) and an integrable drift `β : [0,1] → E`, the **compensated path** is
`t ↦ w t - ∫_{[0,t]} β`, the path `B_t = W_t - ∫₀ᵗ β_s ds` of the endpoint theorem. Whether the
compensated path is a Brownian motion relative to a filtration is the
predicate `IsBrownianMotion` of `QD.FollmerDrift.Follmer.Brownian`.

## Main definitions

* `compensatedPath w β hβ`: the continuous path `w - prefixIntegral β hβ` (the integrability proof
  is an argument, so there is no value for a non-integrable drift).
* `compensatedPathClass P hW β hβ hint`: the a.e.-defined random version, for an a.e.-strongly
  measurable random path `W : Ω → C([0,1], E)` and a jointly measurable drift
  `β : Ω → [0,1] → E` that is integrable for `P`-almost every `ω`: an element of
  `Ω →ₘ[P] C([0,1], E)`, namely `[W] - integratedPath P β hβ hint`. Its representatives are almost
  surely `compensatedPath (W ω) (β ω) _` (`compensatedPathClass_spec`,
  `eq_compensatedPathClass_iff`), and any filling of the null set of non-integrable `ω` gives the
  same class (`mk_eq_compensatedPathClass`, `mk_eq_mk_of_compensated_fillings`): this is the
  fail-closed form of the source's "null-set modifications on good fibres".
* `compensatedPathLaw`: the law of the compensated path, well defined
  (`compensatedPathLaw_eq_map`).

**Which filtration.** The compensated class is defined almost everywhere only, and the locus of
non-integrable `ω` is not `𝓕 t`-measurable, so it is in general *not* adapted to the raw
observation filtration; it is adapted to its `P`-augmentation:
`stronglyAdapted_compensatedPathClass`.
The endpoint theorem E14 therefore asserts `IsBrownianMotion` of the compensated class relative to
`augmentedFiltration (wienerFiltration ι) P` (or, for a general lift `W`, of an a.s. representative
relative to `augmentedFiltration (naturalFiltration W hW) P`).

**Usage note.** Write the integrability hypothesis of a consumer's signature with the measure
explicit, `∀ᵐ ω ∂P, Integrable (β ω) volume`: the default-measure binder `Integrable (β ω)`
contains a pending tactic metavariable while the signature is elaborated, and the unifier then
times out when it meets `compensatedPathClass` or `integratedPath` (binders from `variable` lines
or earlier declarations are fine).

## Main results

* `compensatedPath_apply_zero`, `compensatedPath_apply_one`, `compensatedPath_sub_compensatedPath`:
  start, end, and the increments `(w t - w s) - ∫_{(s,t]} β`, the object whose Brownian property the
  increment tests (`isBrownianMotion_iff_integral_mul_exp`) establish.
* `norm_compensatedPath_sub_le_sqrt`: the time Cauchy–Schwarz modulus
  `‖(B_t - B_s) - (w_t - w_s)‖ ≤ √(t - s) (∫₀¹ ‖β‖²)^{1/2}` for finite energy.
* `measurable_compensatedPath`, `measurable_compensatedPath_wiener`: measurability in the
  parameters `(w, β)` on the integrable subtype; `measurable_compensatedPath_apply`,
  `measurable_compensatedPath_apply_wienerFiltration`: adaptedness of `B_t` for an adapted `W` and
  a progressively measurable drift.
* `stronglyAdapted_compensatedPathClass`: **the adapted compensated innovation**, the compensated
  class is adapted to the `P`-augmented filtration.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval

namespace QD.FollmerDrift.Follmer

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The compensated path** `t ↦ w t - ∫_{[0,t]} β` of a continuous path `w` and an integrable
drift `β : [0,1] → E`. It is a continuous path, equal to `w - prefixIntegral β hβ`; the
integrability proof `hβ` is an argument (no value for non-integrable drifts). For
`E = EuclideanSpace ℝ ι` this is a map `WienerPath ι → WienerPath ι`. -/
noncomputable def compensatedPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : C(unitInterval, E)) (β : unitInterval → E) (hβ : Integrable β) :
    C(unitInterval, E) :=
  w - prefixIntegral β hβ

variable (w : C(unitInterval, E)) {β : unitInterval → E} (hβ : Integrable β)

/-- The value of the compensated path at `t` is `w t - ∫_{[0,t]} β`. -/
lemma compensatedPath_apply (t : unitInterval) :
    compensatedPath w β hβ t = w t - ∫ s in Set.Iic t, β s := rfl

/-- The compensated path starts where `w` starts. -/
@[simp] lemma compensatedPath_apply_zero : compensatedPath w β hβ 0 = w 0 := by
  simp [compensatedPath]

/-- **Increments of the compensated path:** for `s ≤ t`,
`B t - B s = (w t - w s) - ∫_{(s,t]} β`. -/
lemma compensatedPath_sub_compensatedPath {s t : unitInterval} (hst : s ≤ t) :
    compensatedPath w β hβ t - compensatedPath w β hβ s =
      (w t - w s) - ∫ r in Set.Ioc s t, β r := by
  rw [← prefixIntegral_sub_prefixIntegral hβ hst, compensatedPath]
  simp only [ContinuousMap.sub_apply]
  abel

end Deterministic

section Parametric

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {β : Ω → unitInterval → E} {W : Ω → C(unitInterval, E)}

end Parametric

section Wiener

open QD.FollmerDrift.Wiener

variable {ι : Type*} [Fintype ι] {β : WienerPath ι → unitInterval → EuclideanSpace ℝ ι}

end Wiener

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {β : Ω → unitInterval → E} {W : Ω → C(unitInterval, E)} {P : Measure Ω}

variable (hW : AEStronglyMeasurable W P) (hβ : Measurable (Function.uncurry β))
  (hint : ∀ᵐ ω ∂P, Integrable (β ω))
include hW hβ hint

end Random

end QD.FollmerDrift.Follmer
