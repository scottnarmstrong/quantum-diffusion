module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Prefix time integrals of a drift on `[0, 1]`

Time is `unitInterval = [0, 1]` with Lebesgue measure `volume`, and drifts take values in a real
normed space `E` (finite-dimensional, e.g. `EuclideanSpace ℝ ι`; the deterministic part needs only
`CompleteSpace E`). Paths `C(unitInterval, E)` carry the Borel σ-algebra of the compact-open
topology (for `E = EuclideanSpace ℝ ι` this is `WienerPath ι`), in which a map into path space is
measurable iff all its evaluations are.

**Usage note.** Write the integrability hypotheses of a drift with the measure explicit,
`∀ᵐ ω ∂P, Integrable (β ω) volume`, in the signature of any statement that also mentions
`integratedPath P β hβ hint`: the default-measure binder `Integrable (β ω)` contains a pending
tactic metavariable while the signature is being elaborated, which makes the unifier time out
when it compares two such hypotheses.

## Main definitions

* `prefixIntegral β hβ`: for an integrable drift `β : [0,1] → E` (integrability is an *argument*:
  there is no value for a non-integrable drift), the continuous path `t ↦ ∫_{[0,t]} β`.
* `integratedPath P β hβ hint`: the a.e.-defined random version, for a jointly measurable drift
  `β : Ω → [0,1] → E` that is integrable for `P`-almost every `ω`: an element of
  `Ω →ₘ[P] C(unitInterval, E)` (`AEEqFun`). It is *defined* as the unique class `c` with
  `∀ᵐ ω, ∀ h, ⇑c ω = prefixIntegral (β ω) h` (`existsUnique_integratedPath`), so it does not depend
  on how the null set of non-integrable `ω` is filled (`mk_eq_integratedPath`,
  `mk_eq_mk_of_prefixIntegral_fillings`). `integratedPathLaw` is its law, equal to the image of `P`
  under any filling (`integratedPathLaw_eq_map`).

## Main results

* `prefixIntegral_apply_zero`, `prefixIntegral_apply_one`, `prefixIntegral_sub_prefixIntegral`: the
  path starts at `0`, ends at `∫₀¹ β`, and has increments `∫_{(s,t]} β`; `prefixIntegral_add`,
  `_sub`, `_smul`, `_neg`: linearity; `prefixIntegral_const`: a constant drift `c` gives
  `t ↦ t • c`; `prefixIntegral_congr_ae`: drifts equal almost everywhere have the same prefix
  integral (the values of `β` at `0` and `1`, or on a null set, are irrelevant);
  `integratedPath_congr` is the corresponding statement for the random version.
* `norm_prefixIntegral_sub_le` (`‖∫_s^t β‖ ≤ ∫_s^t ‖β‖`), `norm_prefixIntegral_sub_sq_le` (the time
  Cauchy–Schwarz energy bound `‖∫_s^t β‖² ≤ (t - s) ∫_s^t ‖β‖²`) and
  `norm_prefixIntegral_sub_le_sqrt` (the Hölder-`1/2` modulus
  `‖∫_s^t β‖ ≤ √(t - s) (∫₀¹ ‖β‖²)^{1/2}`, which gives the continuity of the compensated path at
  time one from the energy bound, the source's "(4) and time Cauchy–Schwarz");
  `integrable_of_memLp_two`: square-integrable drifts are integrable.
* `measurableSet_memLp_two`: for a jointly measurable drift the set of parameters with
  finite-energy drift is measurable (for the set of parameters with integrable drift use Mathlib's
  `_root_.measurableSet_integrable`, which is the same statement for `StronglyMeasurable
  (Function.uncurry β)`);
  `measurable_prefixIntegral`: `ω ↦ prefixIntegral (β ω) _` is measurable on the integrable subtype;
  `measurable_prefixIntegral_apply`: adaptedness of the time-`t` value for a progressive drift;
  `stronglyMeasurable_setIntegral_Iic`: the raw prefix value `ω ↦ ∫_{[0,t]} β ω` (the source's
  prefix version, which is `0` when `β ω` is not integrable on `[0, t]`) is `𝓕 t`-measurable.
* `integratedPath_apply_ae_eq`: at each fixed time the integrated path is almost surely that raw
  prefix value. `prefixIntegral_indicator_Iic_apply`: a drift integrable only on a prefix `[0, T₀]`
  is covered by the indicator of the prefix.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval ENNReal

namespace QD.FollmerDrift.Follmer

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extension of a function on `[0,1]` to `ℝ`, constant outside `[0,1]`. Only used to transport
statements about `[0,1]` to interval integrals on the real line. -/
private noncomputable def ext01 (β : unitInterval → E) : ℝ → E :=
  Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) β

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma ext01_coe (β : unitInterval → E) (x : unitInterval) : ext01 β x = β x := by
  simp [ext01]

omit [NormedSpace ℝ E] in
private lemma integrable_iff_integrableOn_ext01 (β : unitInterval → E) :
    Integrable β ↔ IntegrableOn (ext01 β) (Set.Icc (0 : ℝ) 1) := by
  have h := unitInterval.measurePreserving_coe
  have := h.integrable_comp_emb unitInterval.measurableEmbedding_coe (g := ext01 β)
  have e : ext01 β ∘ ((↑) : unitInterval → ℝ) = β := funext (ext01_coe β)
  rw [e] at this
  exact this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma preimage_Icc_coe (t : unitInterval) :
    ((↑) : unitInterval → ℝ) ⁻¹' Set.Icc (0 : ℝ) t = Set.Iic t := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩

private lemma setIntegral_Iic_eq (β : unitInterval → E) (t : unitInterval) :
    ∫ s in Set.Iic t, β s = ∫ x in Set.Icc (0 : ℝ) t, ext01 β x := by
  have h := unitInterval.measurePreserving_coe
  have := h.setIntegral_preimage_emb unitInterval.measurableEmbedding_coe (ext01 β)
    (Set.Icc (0 : ℝ) t)
  rw [preimage_Icc_coe] at this
  simp_rw [ext01_coe] at this
  rw [this, Measure.restrict_restrict measurableSet_Icc]
  congr 2
  exact Set.inter_eq_left.2 (Set.Icc_subset_Icc_right t.2.2)

/-- **Prefix time integral.** For an integrable drift `β : [0,1] → E` (Lebesgue measure on
`unitInterval`; the integrability proof `hβ` is an argument, so there is no value for non-integrable
drifts), `prefixIntegral β hβ` is the continuous path `t ↦ ∫_{[0,t]} β(s) ds`
(`prefixIntegral_apply`). Its continuity is the absolute continuity of the integral. `E` must be
complete for the Bochner integral to be the integral. -/
noncomputable def prefixIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (β : unitInterval → E) (hβ : Integrable β) : C(unitInterval, E) where
  toFun t := ∫ s in Set.Iic t, β s
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_Icc (μ := volume) (a := 0) (b := 1)
      ((integrable_iff_integrableOn_ext01 β).1 hβ)
    exact (h.comp_continuous continuous_subtype_val (fun t => t.2)).congr
      fun t => (setIntegral_Iic_eq β t).symm

variable [CompleteSpace E] {β : unitInterval → E} (hβ : Integrable β)
include hβ

/-- The value of `prefixIntegral β hβ` at `t` is `∫_{[0,t]} β`. -/
lemma prefixIntegral_apply (t : unitInterval) :
    prefixIntegral β hβ t = ∫ s in Set.Iic t, β s := rfl

/-- The prefix integral starts at `0`. -/
@[simp] lemma prefixIntegral_apply_zero : prefixIntegral β hβ 0 = 0 := by
  rw [prefixIntegral_apply]
  refine setIntegral_measure_zero _ ?_
  simp

/-- **Increments of the prefix integral are integrals over the increment interval:**
for `s ≤ t`, `prefixIntegral β hβ t - prefixIntegral β hβ s = ∫_{(s,t]} β`. -/
lemma prefixIntegral_sub_prefixIntegral {s t : unitInterval} (hst : s ≤ t) :
    prefixIntegral β hβ t - prefixIntegral β hβ s = ∫ r in Set.Ioc s t, β r := by
  rw [prefixIntegral_apply, prefixIntegral_apply, ← Set.Iic_union_Ioc_eq_Iic hst,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hβ.integrableOn
      hβ.integrableOn]
  abel

omit hβ

end Deterministic

section Parametric

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {β : Ω → unitInterval → E}

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The raw time-`t` prefix integral `ω ↦ ∫_{[0,t]} β ω` is measurable (everywhere in `ω`). It is
the Bochner integral, which is `0` when `β ω` is not integrable on `[0, t]` (`β ω` can be
integrable on `[0, t]` but not on `[0, 1]`). This raw value is the source's prefix version, adapted
by `stronglyMeasurable_setIntegral_Iic`; the
statement about the public object is `measurable_prefixIntegral`. -/
lemma measurable_setIntegral_Iic (hβ : Measurable (Function.uncurry β)) (t : unitInterval) :
    Measurable fun ω => ∫ s in Set.Iic t, β ω s :=
  (hβ.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Iic t))).measurable

omit [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] [CompleteSpace E] in
/-- **Adaptedness of the time-`t` value.** If `(ω, s) ↦ β ω s` is `𝓕 t ⊗ Borel`-strongly measurable
on `Ω × [0,t]` (progressive measurability of `β` at time `t`), then the raw time-`t` prefix
integral `ω ↦ ∫_{[0,t]} β ω` is `𝓕 t`-strongly measurable. -/
lemma stronglyMeasurable_setIntegral_Iic {𝓕 : Filtration unitInterval ‹MeasurableSpace Ω›}
    (t : unitInterval)
    (hprog : @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 t))
      fun p : Set.Iic t × Ω => β p.2 p.1) :
    @StronglyMeasurable _ _ _ (𝓕 t) fun ω => ∫ s in Set.Iic t, β ω s := by
  have h := @StronglyMeasurable.integral_prod_left' (Set.Iic t) Ω E Subtype.instMeasurableSpace
    (𝓕 t) ((volume : Measure unitInterval).comap (Subtype.val : Set.Iic t → unitInterval)) _ _ _
    (fun p : Set.Iic t × Ω => β p.2 p.1) hprog
  convert h using 2 with ω
  exact (integral_subtype_comap measurableSet_Iic (β ω)).symm

end Parametric

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {β : Ω → unitInterval → E} {P : Measure Ω}

variable (hβ : Measurable (Function.uncurry β)) (hint : ∀ᵐ ω ∂P, Integrable (β ω))
include hβ hint

end Random


end QD.FollmerDrift.Follmer
