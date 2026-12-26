module

public import QD.Defs.M2.Directions
public import QD.Lib.BrownianExists
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-!
# Library: a Brownian family with an independent random element, on a product space

§17, Proposition 17.1: a Brownian family together with an independent `ℱ₀`-measurable random element of a given
law. The general form keeps the product structure visible: the space is `α × Ω₁` with the product measure `μ ⊗ P₁`, the random
element is the first coordinate and the Brownian family depends on the second coordinate only. This is what a Fubini argument
over the law of the random element needs.
Generalizes `exists_brownian_prod` of `QD.Proofs.PLimit.Setup`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.Lib.BrownianProd

/-- **A Brownian family on a product space with an independent `ℱ₀`-measurable random element of law `μ`**, the product
structure kept: the space is `α × Ω₁` with `μ ⊗ P₁`, the element is `Prod.fst`, and the family is `W₁ ∘ Prod.snd` for a Brownian
family `W₁` on `(Ω₁, P₁)`. -/
lemma exists_brownian_prod_of {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (κ : Type)
    [Countable κ] :
    ∃ (Ω₁ : Type) (mΩ₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (ℱ₁ : Filtration ℝ≥0 mΩ₁) (W₁ : κ → ℝ≥0 → Ω₁ → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (α × Ω₁))),
      IsBrownianFamily P₁ ℱ₁ W₁ ∧ (∀ i t, Measurable (W₁ i t)) ∧
      IsBrownianFamily (μ.prod P₁) ℱ (fun i t ω => W₁ i t ω.2) ∧ Measurable[ℱ 0] (Prod.fst : α × Ω₁ → α) := by
  obtain ⟨Ω₁, mΩ₁, P₁, ℱ₁, W₁, hW₁⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily κ
  obtain ⟨hP₁, hB, hind, hm, hinc⟩ := hW₁
  set ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (α × Ω₁)) :=
    { seq := fun t => MeasurableSpace.prod inferInstance (ℱ₁ t)
      mono' := fun s t h => sup_le_sup_left (MeasurableSpace.comap_mono (ℱ₁.mono h)) _
      le' := fun t => sup_le_sup_left (MeasurableSpace.comap_mono (ℱ₁.le t)) _ } with hℱ
  have hsnd : MeasurePreserving (Prod.snd : α × Ω₁ → Ω₁) (μ.prod P₁) P₁ := measurePreserving_snd
  have hWm : ∀ i t, Measurable (W₁ i t) := fun i t => (hm i t).mono (ℱ₁.le t) le_rfl
  have hpath : ∀ i, Measurable fun ω (t : ℝ≥0) => W₁ i t ω := fun i => measurable_pi_iff.2 fun t => hWm i t
  refine ⟨Ω₁, mΩ₁, P₁, ℱ₁, W₁, ℱ, ⟨hP₁, hB, hind, hm, hinc⟩, hWm,
    ⟨inferInstance, fun i => ?_, ?_, fun i t => ?_, fun t => ?_⟩, ?_⟩
  · exact
      { toIsPreBrownianReal := ⟨fun I => ((hB i).toIsPreBrownianReal.hasLaw I).comp
          ⟨measurable_snd.aemeasurable, hsnd.map_eq⟩⟩
        cont := hsnd.quasiMeasurePreserving.ae (hB i).cont }
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) S hsets
    have e1 : (⋂ i ∈ S, (fun ω : α × Ω₁ => fun t => W₁ i t ω.2) ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω t => W₁ i t ω) ⁻¹' sets i) := by
      simp only [Set.preimage_iInter]
      rfl
    have e2 : ∀ i ∈ S, (μ.prod P₁) ((fun ω : α × Ω₁ => fun t => W₁ i t ω.2) ⁻¹' sets i) =
        P₁ ((fun ω t => W₁ i t ω) ⁻¹' sets i) := fun i hi =>
      hsnd.measure_preimage ((hpath i) (hsets i hi)).nullMeasurableSet
    rw [e1, hsnd.measure_preimage
      (Finset.measurableSet_biInter S fun i hi => hpath i (hsets i hi)).nullMeasurableSet, h]
    exact (Finset.prod_congr rfl e2).symm
  · exact (hm i t).comp (@measurable_snd α Ω₁ _ (ℱ₁ t))
  · set inc : Ω₁ → κ → ℝ≥0 → ℝ := fun ω i u => W₁ i (t + u) ω - W₁ i t ω with hinc'
    have hincm : Measurable inc := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => (hWm i _).sub (hWm i _)
    have e : (fun (ω : α × Ω₁) i u => W₁ i (t + u) ω.2 - W₁ i t ω.2) = inc ∘ Prod.snd := rfl
    rw [e]
    refine IndepSets.indep (p1 := {s | MeasurableSet[MeasurableSpace.comap (inc ∘ Prod.snd) inferInstance] s})
      (p2 := Set.image2 (· ×ˢ ·) {a : Set α | MeasurableSet a} {b : Set Ω₁ | MeasurableSet[ℱ₁ t] b})
      (hincm.comp measurable_snd).comap_le (ℱ.le t)
      (@MeasurableSpace.isPiSystem_measurableSet (α × Ω₁) (MeasurableSpace.comap (inc ∘ Prod.snd) inferInstance))
      (@isPiSystem_prod α Ω₁ _ (ℱ₁ t))
      (@MeasurableSpace.generateFrom_measurableSet (α × Ω₁)
        (MeasurableSpace.comap (inc ∘ Prod.snd) inferInstance)).symm
      (@generateFrom_prod α Ω₁ _ (ℱ₁ t)).symm ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨C, hC, rfl⟩ ⟨a, ha, b, hb, rfl⟩
    have h := (Indep_iff _ _ P₁).1 (hinc t) (inc ⁻¹' C) b ⟨C, hC, rfl⟩ hb
    have e1 : (inc ∘ Prod.snd) ⁻¹' C ∩ a ×ˢ b = a ×ˢ (inc ⁻¹' C ∩ b) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_prod]
      tauto
    rw [e1, Set.preimage_comp, hsnd.measure_preimage (hincm hC).nullMeasurableSet, Measure.prod_prod,
      Measure.prod_prod, h]
    ring
  · exact @measurable_fst α Ω₁ _ (ℱ₁ 0)

/-- A Brownian family on a product space, with an independent `ℱ₀`-measurable random element of law `μ`. -/
lemma exists_brownian_prod {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (κ : Type)
    [Countable κ] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (X : Ω → α),
      IsBrownianFamily P ℱ W ∧ Measurable[ℱ 0] X ∧ P.map X = μ := by
  obtain ⟨Ω₁, mΩ₁, P₁, ℱ₁, W₁, ℱ, hW₁, -, hW, hX⟩ := exists_brownian_prod_of μ κ
  have : IsProbabilityMeasure P₁ := hW₁.1
  exact ⟨α × Ω₁, inferInstance, μ.prod P₁, ℱ, _, Prod.fst, hW, hX, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

end QD.Lib.BrownianProd
