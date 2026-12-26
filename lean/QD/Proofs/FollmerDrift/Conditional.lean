module

public import QD.Proofs.FollmerDrift.Energy
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# The compensated family is a Brownian family under the conditional law

From the increment identity (`measure_inter_incrAfter_hatW`) under `P' = P[|A]`: the increments of `Ŵ`
after `t` are independent of `ℱ t` with the law of the increments of `W`; at `t = 0` this gives the
law of `Ŵ` (`map_hatW`), hence the Brownian laws and the independence of the coordinates. Local
integrability of the drift on `A` comes from the finite energy (`ae_locInt`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {Ω : Type} {α κ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [Fintype κ]
  {K : Set (α × (κ → ℝ))} {T t : ℝ≥0} {X : Ω → α} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

lemma measurable_betaK_uncurry (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (i : κ) :
    Measurable fun p : Ω × ℝ => betaK K T X W i p.2.toNNReal p.1 := by
  have hWj : ∀ j, Measurable (Function.uncurry fun s ω => W j s ω) := fun j =>
    measurable_uncurry_of_continuous_of_measurable (hc j) fun s => (hW.2.2.2.1 j s).mono (ℱ.le s) le_rfl
  have hs : Measurable fun p : Ω × ℝ => p.2.toNNReal := measurable_real_toNNReal.comp measurable_snd
  have hv : Measurable fun p : Ω × ℝ => vecAt W p.2.toNNReal p.1 :=
    (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 fun j => (hWj j).comp (hs.prodMk measurable_fst))
  have hx : Measurable fun p : Ω × ℝ => X p.1 := (hX.mono (ℱ.le 0) le_rfl).comp measurable_fst
  have hall := (measurable_driftK (T := T) hK).comp (hs.prodMk (hx.prodMk hv))
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (κ → ℝ))).comp hall

omit [MeasurableSpace α] in
lemma locInt_of_integrableOn {ω : Ω} (h : ∀ i, IntegrableOn (fun s : ℝ => betaK K T X W i s.toNNReal ω)
    (Set.Ioc 0 T)) : LocInt K T X W ω := by
  intro i b
  have hI : ∀ a c : ℝ, IntegrableOn (fun s : ℝ => betaK K T X W i s.toNNReal ω) (Set.Ioc a c) := by
    intro a c
    have h1 : IntegrableOn (fun s : ℝ => betaK K T X W i s.toNNReal ω) (Set.Ioc a c ∩ Set.Iic 0) := by
      refine (integrableOn_const (C := betaK K T X W i 0 ω) ?_).congr_fun (fun s hs => ?_)
        (measurableSet_Ioc.inter measurableSet_Iic)
      · exact ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne
      · rw [Real.toNNReal_of_nonpos hs.2]
    have h2 : IntegrableOn (fun s : ℝ => betaK K T X W i s.toNNReal ω) (Set.Ioc a c ∩ Set.Ioi (T : ℝ)) := by
      refine (integrableOn_zero).congr_fun (fun s hs => ?_) (measurableSet_Ioc.inter measurableSet_Ioi)
      exact (betaK_of_le (le_of_lt hs.2) ω).symm
    refine ((h1.union (h i)).union h2).mono_set fun s hs => ?_
    by_cases hs0 : s ≤ 0
    · exact Or.inl (Or.inl ⟨hs, hs0⟩)
    by_cases hsT : s ≤ T
    · exact Or.inl (Or.inr ⟨lt_of_not_ge hs0, hsT⟩)
    · exact Or.inr ⟨hs, lt_of_not_ge hsT⟩
  exact ⟨hI 0 b, hI b 0⟩

/-- **Local integrability of the drift on `A`.** -/
lemma ae_locInt (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) :
    ∀ᵐ ω ∂P, ω ∈ setA K T X W → LocInt K T X W ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT | hT
  · refine ae_of_all _ fun ω _ => locInt_of_integrableOn fun i => ?_
    rw [← hT, NNReal.coe_zero, Set.Ioc_self]
    exact integrableOn_empty
  have := hW.1
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  have hE : Measurable fun ω => ∫⁻ s in Set.Ioc (0 : ℝ) T,
      ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2) :=
    (Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp
      ((measurable_betaK_uncurry hK hW hc hX i).pow_const 2)).lintegral_prod_right'
  have hfin := (energy_le hK hW hc hX hT).trans_lt ENNReal.ofReal_lt_top
  have h := ae_lt_top hE hfin.ne
  rw [ae_restrict_iff' hAm] at h
  filter_upwards [h] with ω hω hA
  refine locInt_of_integrableOn fun i => ?_
  have hm : Measurable fun s : ℝ => betaK K T X W i s.toNNReal ω :=
    (measurable_betaK_uncurry hK hW hc hX i).comp (measurable_const.prodMk measurable_id)
  have hle : ∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖betaK K T X W i s.toNNReal ω‖ ^ 2) <
      ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun s => ?_) (hω hA)
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (betaK K T X W j s.toNNReal ω ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  exact (BridgeLift.memLp_two_of_lintegral_norm_sq_lt_top hm.aestronglyMeasurable hle).integrable one_le_two

/-- **The increment identity** for every `t`. -/
lemma measure_inter_incrAfter_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) {G : Set Ω}
    (hG : MeasurableSet[ℱ t] G) {S : Set (κ → ℝ≥0 → ℝ)} (hS : MeasurableSet S) :
    P (G ∩ setA K T X W ∩ incrAfter (hatW K T X W) t ⁻¹' S) =
      P (G ∩ setA K T X W) * P.map (incrAfter W t) S := by
  have := hW.1
  have hint := ae_locInt hK hW hc hX (T := T)
  rcases lt_or_ge t T with htT | hTt
  · have h1 := measure_inter_incrAfter_hatW_of_lt hK hW hc hX hint htT hG hS
    have h2 := measure_inter_incrAfter_hatW_of_lt hK hW hc hX hint htT hG MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, measure_univ, one_mul] at h2
    rw [h1, h2, mul_comm]
  · have hAG : MeasurableSet[ℱ t] (G ∩ setA K T X W) := hG.inter (measurableSet_setA hK hW hX hTt)
    have heq : (G ∩ setA K T X W ∩ incrAfter (hatW K T X W) t ⁻¹' S : Set Ω) =ᵐ[P]
        (incrAfter W t ⁻¹' S ∩ (G ∩ setA K T X W) : Set Ω) := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hint] with ω hω
      constructor
      · rintro ⟨⟨hG', hA'⟩, hS'⟩
        refine ⟨?_, hG', hA'⟩
        rw [Set.mem_preimage, ← incrAfter_hatW_of_le hTt (hω hA')]
        exact hS'
      · rintro ⟨hS', hG', hA'⟩
        refine ⟨⟨hG', hA'⟩, ?_⟩
        rw [Set.mem_preimage, incrAfter_hatW_of_le hTt (hω hA')]
        exact hS'
    have hI := hW.2.2.2.2 t
    have h := (Indep_iff _ _ _).1 hI _ _ ⟨S, hS, rfl⟩ hAG
    change P (incrAfter W t ⁻¹' S ∩ (G ∩ setA K T X W)) =
      P (incrAfter W t ⁻¹' S) * P (G ∩ setA K T X W) at h
    rw [measure_congr heq, h, Measure.map_apply (measurable_incrAfter hW t) hS, mul_comm]

/-- **The increment identity under `P[|A]`.** -/
lemma cond_inter_incrAfter_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) {G : Set Ω}
    (hG : MeasurableSet[ℱ t] G) {S : Set (κ → ℝ≥0 → ℝ)} (hS : MeasurableSet S) :
    cond P (setA K T X W) (G ∩ incrAfter (hatW K T X W) t ⁻¹' S) =
      cond P (setA K T X W) G * P.map (incrAfter W t) S := by
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  rw [cond_apply hAm, cond_apply hAm, mul_assoc, ← Set.inter_assoc, Set.inter_comm _ G,
    measure_inter_incrAfter_hatW hK hW hc hX hG hS, Set.inter_comm G]

end QD.FollmerDrift
