module

public import QD.Proofs.FollmerDrift.Conditional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The compensated family is a Brownian family for `ℱ` under `P[|A]`

`map_hatW`: the law of `Ŵ` under `P[|A]` is the law of `W` under `P`. Hence the Brownian laws and
the independence of the coordinates transfer; the increments are independent of `ℱ t` by the
increment identity; continuity from the local integrability of the drift
(`isBrownianFamily_hatW`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {Ω : Type} {α κ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [Fintype κ]
  {K : Set (α × (κ → ℝ))} {T : ℝ≥0} {X : Ω → α} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

lemma measurable_hatW_family (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) :
    Measurable fun ω i t => hatW K T X W i t ω :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
    (measurable_hatW hK hW hc hX i t).mono (ℱ.le t) le_rfl

omit [Fintype κ] in
lemma measurable_W_family (hW : IsBrownianFamily P ℱ W) : Measurable fun ω i t => W i t ω :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => measurable_eval_of_isBrownianFamily hW i t

/-- **The law of `Ŵ` under `P[|A]` is the law of `W` under `P`.** -/
lemma map_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (hA : P (setA K T X W) ≠ 0) :
    (cond P (setA K T X W)).map (fun ω i t => hatW K T X W i t ω) = P.map (fun ω i t => W i t ω) := by
  have := hW.1
  have hP' : IsProbabilityMeasure (cond P (setA K T X W)) := cond_isProbabilityMeasure hA
  have hW0 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h1 : P.map (fun ω i t => W i t ω) = P.map (incrAfter W 0) := by
    refine Measure.map_congr ?_
    filter_upwards [hW0] with ω hω
    funext i u
    simp [incrAfter, hω i]
  have h2 : (cond P (setA K T X W)).map (fun ω i t => hatW K T X W i t ω) =
      (cond P (setA K T X W)).map (incrAfter (hatW K T X W) 0) := by
    refine Measure.map_congr (cond_absolutelyContinuous.ae_le ?_)
    filter_upwards [hW0] with ω hω
    funext i u
    simp [incrAfter, hatW, timeIntegral, hω i]
  have h3 : (cond P (setA K T X W)).map (incrAfter (hatW K T X W) 0) = P.map (incrAfter W 0) := by
    ext S hS
    rw [Measure.map_apply (measurable_incrAfter_hatW hK hW hc hX 0) hS,
      Measure.map_apply (measurable_incrAfter hW 0) hS]
    have h := cond_inter_incrAfter_hatW (T := T) hK hW hc hX (t := 0) MeasurableSet.univ hS
    rwa [Set.univ_inter, measure_univ, one_mul, Measure.map_apply (measurable_incrAfter hW 0) hS] at h
  rw [h2, h3, h1]

/-- **`Ŵ` is a Brownian family for `ℱ` under `P[|A]`.** -/
lemma isBrownianFamily_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (hA : P (setA K T X W) ≠ 0) :
    IsBrownianFamily (cond P (setA K T X W)) ℱ (hatW K T X W) := by
  have := hW.1
  have hP' : IsProbabilityMeasure (cond P (setA K T X W)) := cond_isProbabilityMeasure hA
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  have hlaw := map_hatW hK hW hc hX hA
  have hHm := measurable_hatW_family (T := T) hK hW hc hX
  have hWm := measurable_W_family hW
  have hint : ∀ᵐ ω ∂(cond P (setA K T X W)), LocInt K T X W ω := by
    filter_upwards [ae_cond_mem hAm, cond_absolutelyContinuous.ae_le (ae_locInt hK hW hc hX)]
      with ω h1 h2 using h2 h1
  have hmarg : ∀ i, (cond P (setA K T X W)).map (fun ω t => hatW K T X W i t ω) =
      P.map (fun ω t => W i t ω) := fun i => by
    have e1 : (fun ω t => hatW K T X W i t ω) = (fun g : κ → ℝ≥0 → ℝ => g i) ∘
        (fun ω i t => hatW K T X W i t ω) := rfl
    have e2 : (fun ω t => W i t ω) = (fun g : κ → ℝ≥0 → ℝ => g i) ∘ (fun ω i t => W i t ω) := rfl
    rw [e1, ← Measure.map_map (measurable_pi_apply i) hHm, hlaw, Measure.map_map (measurable_pi_apply i) hWm,
      ← e2]
  refine ⟨hP', fun i => ?_, ?_, fun i t => measurable_hatW hK hW hc hX i t, fun t => ?_⟩
  · refine { toIsPreBrownianReal := IsPreBrownianReal.mk' fun I => ?_, cont := ?_ }
    · let φ : (κ → ℝ≥0 → ℝ) → (I → ℝ) := fun g => I.restrict (g i)
      have hφ : Measurable φ :=
        measurable_pi_iff.2 fun j => (measurable_pi_apply (j : ℝ≥0)).comp (measurable_pi_apply i)
      have hB := ((hW.2.1 i).hasLaw I).map_eq
      refine ⟨(hφ.comp hHm).aemeasurable, ?_⟩
      have e1 : (fun ω => I.restrict (hatW K T X W i · ω)) = φ ∘ fun ω i t => hatW K T X W i t ω := rfl
      have e2 : (fun ω => I.restrict (W i · ω)) = φ ∘ fun ω i t => W i t ω := rfl
      rw [e1, ← Measure.map_map hφ hHm, hlaw, Measure.map_map hφ hWm, ← e2]
      exact hB
    · filter_upwards [hint] with ω hω
      have hcont : Continuous fun b : ℝ => ∫ s in ((0 : ℝ≥0) : ℝ)..b, betaK K T X W i s.toNNReal ω :=
        intervalIntegral.continuous_primitive (fun a b => (hω i a).symm.trans (hω i b)) _
      exact (hc i ω).sub (hcont.comp NNReal.continuous_coe)
  · have hHi : ∀ i, AEMeasurable (fun ω t => hatW K T X W i t ω) (cond P (setA K T X W)) := fun i =>
      ((measurable_pi_apply i).comp hHm).aemeasurable
    have hWi' : ∀ i, AEMeasurable (fun ω t => W i t ω) P := fun i =>
      ((measurable_pi_apply i).comp hWm).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hHi]
    have hWi := (iIndepFun_iff_map_fun_eq_pi_map hWi').1 hW.2.2.1
    simp only [hmarg]
    exact hlaw.trans hWi
  · rw [Indep_iff]
    intro t1 t2 ht1 ht2
    obtain ⟨S, hS, rfl⟩ := ht1
    have h := cond_inter_incrAfter_hatW (T := T) hK hW hc hX ht2 hS
    have hU := cond_inter_incrAfter_hatW (T := T) hK hW hc hX (t := t) MeasurableSet.univ hS
    rw [Set.univ_inter, measure_univ, one_mul] at hU
    change cond P (setA K T X W) (incrAfter (hatW K T X W) t ⁻¹' S ∩ t2) =
      cond P (setA K T X W) (incrAfter (hatW K T X W) t ⁻¹' S) * cond P (setA K T X W) t2
    rw [Set.inter_comm, h, hU, mul_comm]

end QD.FollmerDrift
