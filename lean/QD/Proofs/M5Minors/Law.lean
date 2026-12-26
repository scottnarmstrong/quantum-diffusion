module

public import QD.Defs.M5.Gaussian
public import QD.Lib.GaussMatrix
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Gaussian noise behind the block law: resampling a set of coordinates, restricting to a set of orbitals
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Minors

open QD.Lib.GaussMatrix

variable {κ ι ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

instance isProbabilityMeasure_stdGaussianVec : IsProbabilityMeasure (stdGaussianVec κ) := by
  unfold stdGaussianVec
  infer_instance

/-- Replacing the coordinates in `S` by an independent copy preserves the law. -/
lemma measurePreserving_piecewise (S : Finset κ) :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) => S.piecewise p.2 p.1)
      ((stdGaussianVec κ).prod (stdGaussianVec κ)) (stdGaussianVec κ) := by
  have hm : Measurable fun p : (κ → ℝ) × (κ → ℝ) => S.piecewise p.2 p.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ S
    · simp only [Finset.piecewise_eq_of_mem S _ _ h]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [Finset.piecewise_eq_of_notMem S _ _ h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold stdGaussianVec
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun p : (κ → ℝ) × (κ → ℝ) => S.piecewise p.2 p.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ S then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then s i else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S
    · rw [Finset.piecewise_eq_of_mem S _ _ h]
      simp [h]
    · rw [Finset.piecewise_eq_of_notMem S _ _ h]
      simp [h]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod]
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma lintegral_resample (S : Finset κ) {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂stdGaussianVec κ =
      ∫⁻ g, ∫⁻ h, F (S.piecewise h g) ∂stdGaussianVec κ ∂stdGaussianVec κ := by
  have hmp := measurePreserving_piecewise S
  exact (hmp.lintegral_comp hF).symm.trans (lintegral_prod _ (hF.comp hmp.measurable).aemeasurable)

lemma integral_resample (S : Finset κ) {F : (κ → ℝ) → ℝ} (hF : Integrable F (stdGaussianVec κ)) :
    Integrable (fun g => ∫ h, F (S.piecewise h g) ∂stdGaussianVec κ) (stdGaussianVec κ) ∧
      ∫ g, F g ∂stdGaussianVec κ =
        ∫ g, ∫ h, F (S.piecewise h g) ∂stdGaussianVec κ ∂stdGaussianVec κ := by
  have hmp := measurePreserving_piecewise S
  have hi : Integrable (fun p : (κ → ℝ) × (κ → ℝ) => F (S.piecewise p.2 p.1))
      ((stdGaussianVec κ).prod (stdGaussianVec κ)) := hmp.integrable_comp_of_integrable hF
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi]
  conv_lhs => rw [← hmp.map_eq]
  exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF.aestronglyMeasurable)

/-- Functions of disjoint sets of coordinates are independent. -/
lemma lintegral_mul_of_disjoint (S : Finset κ) {a b : (κ → ℝ) → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (haS : ∀ g h, a (S.piecewise h g) = a h) (hbS : ∀ g h, b (S.piecewise h g) = b g) :
    ∫⁻ g, a g * b g ∂stdGaussianVec κ = (∫⁻ g, a g ∂stdGaussianVec κ) * ∫⁻ g, b g ∂stdGaussianVec κ := by
  have h1 : ∫⁻ g, a g * b g ∂stdGaussianVec κ = ∫⁻ g, (∫⁻ h, a h ∂stdGaussianVec κ) * b g ∂stdGaussianVec κ := by
    rw [lintegral_resample S (F := fun g => a g * b g) (ha.mul hb)]
    refine lintegral_congr fun g => ?_
    simp only [haS, hbS]
    rw [lintegral_mul_const _ ha]
  rw [h1, lintegral_const_mul _ hb]

omit [DecidableEq ι'] in
/-- Restricting the noise along an injection of the indices preserves the law. -/
lemma measurePreserving_restrict {f : ι' → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (g : ι × ι → ℝ) (p : ι' × ι') => g (Prod.map f f p)) (stdGaussianVec (ι × ι))
      (stdGaussianVec (ι' × ι')) := by
  have hm : Measurable fun (g : ι × ι → ℝ) (p : ι' × ι') => g (Prod.map f f p) :=
    Measurable.of_eval fun p => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  unfold stdGaussianVec
  refine (Measure.pi_eq fun s hs => ?_).symm
  set F : ι' × ι' → ι × ι := Prod.map f f with hF
  have hFi : Function.Injective F := hf.prodMap hf
  set t : ι × ι → Set ℝ := Function.extend F s fun _ => Set.univ with ht
  have e : (fun (g : ι × ι → ℝ) (p : ι' × ι') => g (F p)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ p, F p = i
      · obtain ⟨p, rfl⟩ := hi
        rw [ht, hFi.extend_apply]
        exact h p
      · rw [ht, Function.extend_apply' _ _ _ hi]
        exact Set.mem_univ _
    · intro h p
      have h1 := h (F p)
      rwa [ht, hFi.extend_apply] at h1
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e]
  rw [Measure.pi_pi]
  refine (Fintype.prod_of_injective F hFi _ _ (fun i hi => ?_) fun p => ?_).symm
  · rw [ht, Function.extend_apply' _ _ _ hi, measure_univ]
  · rw [ht, hFi.extend_apply]

omit [DecidableEq ι] in
lemma measurable_gauss (sd : ι → ι → ℝ) (a b : ι) : Measurable fun g => gaussMatOfNoise sd g a b := by
  have h : Continuous fun g => gaussMatOfNoise sd g a b :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_gauss sd))
  exact h.measurable

omit [Fintype ι] in
lemma gauss_piecewise_mem (sd : ι → ι → ℝ) {S : Finset (ι × ι)} {a b : ι} (h1 : (a, b) ∈ S) (h2 : (b, a) ∈ S)
    (g h : ι × ι → ℝ) : gaussMatOfNoise sd (S.piecewise h g) a b = gaussMatOfNoise sd h a b := by
  simp only [gaussMatOfNoise, Finset.piecewise_eq_of_mem _ _ _ h1, Finset.piecewise_eq_of_mem _ _ _ h2]

omit [Fintype ι] in
lemma gauss_piecewise_notMem (sd : ι → ι → ℝ) {S : Finset (ι × ι)} {a b : ι} (h1 : (a, b) ∉ S) (h2 : (b, a) ∉ S)
    (g h : ι × ι → ℝ) : gaussMatOfNoise sd (S.piecewise h g) a b = gaussMatOfNoise sd g a b := by
  simp only [gaussMatOfNoise, Finset.piecewise_eq_of_notMem _ _ _ h1, Finset.piecewise_eq_of_notMem _ _ _ h2]

end QD.M5Minors
