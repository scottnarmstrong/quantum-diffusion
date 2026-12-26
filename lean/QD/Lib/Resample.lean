module

public import QD.Defs.M5.Gaussian
public import QD.Lib.GaussMatrix
public import QD.Lib.MeasurableFrame
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Resampling a symmetric set of entries of a Gaussian matrix

Used by Lemma 19.6 ("We condition on the minor"). Replacing the entries of a
Gaussian matrix on a set `S` of positions closed under transposition by those of an independent copy preserves its law
(`map_mixSet`). Hence an event whose conditional probability given the entries off `S` is at most `β` has probability at
most `β` (`measure_small_mixSet`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.Lib.Resample

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

open QD.Lib.MeasurableFrame

/-- The matrix with the entries of `H'` on `S` and those of `H` elsewhere. -/
def mixSet (S : Finset (ι × ι)) (H' H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if (a, b) ∈ S then H' a b else H a b

lemma measurable_mixSet (S : Finset (ι × ι)) {F G : X → Matrix ι ι ℂ} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun x => mixSet S (F x) (G x) := by
  refine measurable_matrix fun a b => ?_
  by_cases h : (a, b) ∈ S
  · simp only [mixSet, Matrix.of_apply, h, ite_true]
    exact measurable_entry hF a b
  · simp only [mixSet, Matrix.of_apply, h, ite_false]
    exact measurable_entry hG a b

omit [Fintype ι] in
lemma mixSet_mixSet (S : Finset (ι × ι)) (H'' H' H : Matrix ι ι ℂ) :
    mixSet S H'' (mixSet S H' H) = mixSet S H'' H := by
  ext a b
  simp only [mixSet, Matrix.of_apply]
  split_ifs <;> rfl

/-- **Resampling the entries on `S`** (closed under transposition) preserves the Gaussian law. -/
lemma map_mixSet (sd : ι → ι → ℝ) {S : Finset (ι × ι)} (hS : ∀ a b, (a, b) ∈ S → (b, a) ∈ S) :
    ((gaussMatLaw sd).prod (gaussMatLaw sd)).map (fun p => mixSet S p.1 p.2) = gaussMatLaw sd := by
  classical
  set γ : Measure (ι × ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hγ
  set mixN : (ι × ι → ℝ) × (ι × ι → ℝ) → (ι × ι → ℝ) := fun p q => if q ∈ S then p.1 q else p.2 q with hN
  have hNm : Measurable mixN := by
    refine Measurable.of_eval fun q => ?_
    by_cases h : q ∈ S
    · simp only [hN, h, ite_true]
      exact (measurable_pi_apply q).comp measurable_fst
    · simp only [hN, h, ite_false]
      exact (measurable_pi_apply q).comp measurable_snd
  have hlaw : (γ.prod γ).map mixN = γ := by
    rw [hγ]
    refine (Measure.pi_eq (μ := fun _ : ι × ι => gaussianReal 0 1) fun s hs => ?_).symm
    rw [← hγ]
    have e : mixN ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun q => if q ∈ S then s q else Set.univ) ×ˢ
          (Set.univ.pi fun q => if q ∈ S then Set.univ else s q) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
      refine forall_congr' fun q => ?_
      by_cases h : q ∈ S <;> simp [hN, h]
    rw [Measure.map_apply hNm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, hγ, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hg : Measurable (gaussMatOfNoise sd) := (QD.Lib.GaussMatrix.continuous_gauss sd).measurable
  have hcomm : (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => mixSet S p.1 p.2) ∘
      Prod.map (gaussMatOfNoise sd) (gaussMatOfNoise sd) = gaussMatOfNoise sd ∘ mixN := by
    funext p
    ext a b
    by_cases h : (a, b) ∈ S
    · have h' : (b, a) ∈ S := hS a b h
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, mixSet, Matrix.of_apply, h, ite_true,
        gaussMatOfNoise, hN, h']
    · have h' : (b, a) ∉ S := fun c => h (hS b a c)
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, mixSet, Matrix.of_apply, h, ite_false,
        gaussMatOfNoise, hN, h']
  have hmm : Measurable fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => mixSet S p.1 p.2 :=
    measurable_mixSet S measurable_fst measurable_snd
  rw [gaussMatLaw, ← hγ, Measure.map_prod_map γ γ hg hg, Measure.map_map hmm (hg.prodMap hg), hcomm,
    ← Measure.map_map hg hNm, hlaw]

omit [DecidableEq ι] in
lemma isProbabilityMeasure_gaussMatLaw (sd : ι → ι → ℝ) : IsProbabilityMeasure (gaussMatLaw sd) :=
  (Measure.isProbabilityMeasure_map_iff (QD.Lib.GaussMatrix.continuous_gauss sd).measurable.aemeasurable).2
    inferInstance

/-- **A conditional bound integrates.** The matrices in a measurable set `B` whose resampled copies on `S` fall in `B` with
probability at most `β` have probability at most `β`. -/
lemma measure_small_mixSet (sd : ι → ι → ℝ) {S : Finset (ι × ι)} (hS : ∀ a b, (a, b) ∈ S → (b, a) ∈ S)
    {B : Set (Matrix ι ι ℂ)} (hB : MeasurableSet B) (β : ℝ≥0∞) :
    gaussMatLaw sd {H | gaussMatLaw sd {H' | mixSet S H' H ∈ B} ≤ β ∧ H ∈ B} ≤ β := by
  set μ := gaussMatLaw sd with hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussMatLaw sd
  set g : Matrix ι ι ℂ → ℝ≥0∞ := fun H => μ {H' | mixSet S H' H ∈ B} with hg
  have hmix : Measurable fun q : Matrix ι ι ℂ × Matrix ι ι ℂ => mixSet S q.1 q.2 :=
    measurable_mixSet S measurable_fst measurable_snd
  have hgm : Measurable g := by
    have hT : MeasurableSet {q : Matrix ι ι ℂ × Matrix ι ι ℂ | mixSet S q.2 q.1 ∈ B} :=
      (measurable_mixSet S measurable_snd measurable_fst) hB
    exact measurable_measure_prodMk_left hT
  have hC : MeasurableSet {H | g H ≤ β ∧ H ∈ B} := (measurableSet_le hgm measurable_const).inter hB
  have h1 : μ {H | g H ≤ β ∧ H ∈ B} = (μ.prod μ) ((fun q => mixSet S q.1 q.2) ⁻¹' {H | g H ≤ β ∧ H ∈ B}) := by
    have hm : (μ.prod μ).map (fun q => mixSet S q.1 q.2) = μ := map_mixSet sd hS
    exact (congrArg (fun ν : Measure (Matrix ι ι ℂ) => ν {H | g H ≤ β ∧ H ∈ B}) hm).symm.trans
      (Measure.map_apply hmix hC)
  change μ {H | g H ≤ β ∧ H ∈ B} ≤ β
  rw [h1, Measure.prod_apply_symm (hmix hC)]
  refine (lintegral_mono (g := fun _ => β) fun H => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hH : g H ≤ β
  · exact le_trans (measure_mono fun H' hH' => hH'.2) hH
  · have e : (fun H' => (H', H)) ⁻¹' ((fun q => mixSet S q.1 q.2) ⁻¹' {H | g H ≤ β ∧ H ∈ B}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun H' hH' => hH ?_
      have h2 : g (mixSet S H' H) = g H := by
        simp only [hg, mixSet_mixSet]
      exact h2 ▸ hH'.1
    rw [e, measure_empty]
    exact bot_le

end QD.Lib.Resample
