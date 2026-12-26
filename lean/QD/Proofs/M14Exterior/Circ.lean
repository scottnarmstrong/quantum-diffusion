module

public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Lemma 19.6, Step 4: the off-diagonal entries of a column are standard circular Gaussians

proof of Lemma 19.6 ("the columns of `W'` are independent circular Gaussian vectors"). An entry `H_{rc}`, `r ≠ c`,
of the Gaussian matrix of the noise `g` is `sd_{rc} ((g_{rc} + g_{cr}) + i(g_{rc} - g_{cr}))/2`; the normalized entries of a
column off its diagonal are independent standard circular Gaussians, with the law of `GaussBallClaim`: real and imaginary
parts
independent `N(0, 1/2)`. Characteristic functions give the law of one entry, and the coordinates of the noise used by the
column are distinct, so the entries are independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace QD.M14Exterior

/-- The standard circular Gaussian law of `GaussBallClaim`: real and imaginary parts independent `N(0, 1/2)`.
-/
noncomputable def circLaw : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I

/-- The normalized entry `((x + y) + i(x - y))/2` built from two noise coordinates. -/
noncomputable def circOf (x y : ℝ) : ℂ :=
  ((x + y : ℝ) : ℂ) / 2 + ((x - y : ℝ) : ℂ) / 2 * I

lemma continuous_circOf : Continuous fun q : ℝ × ℝ => circOf q.1 q.2 := by
  unfold circOf
  fun_prop

instance isProbabilityMeasure_circLaw : IsProbabilityMeasure circLaw := by
  unfold circLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- `∫ exp(i(a x + b y))` against two independent centred Gaussians of variance `v`. -/
lemma integral_exp_prod (v : ℝ≥0) (a b : ℝ) :
    ∫ q, cexp (((a * q.1 + b * q.2 : ℝ) : ℂ) * I) ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
      cexp (-((v : ℂ) * (a : ℂ) ^ 2 / 2)) * cexp (-((v : ℂ) * (b : ℂ) ^ 2 / 2)) := by
  have e : (fun q : ℝ × ℝ => cexp (((a * q.1 + b * q.2 : ℝ) : ℂ) * I)) =
      fun q => cexp ((a : ℂ) * (q.1 : ℂ) * I) * cexp ((b : ℂ) * (q.2 : ℂ) * I) := by
    funext q
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, integral_prod_mul (fun x : ℝ => cexp ((a : ℂ) * (x : ℂ) * I)) (fun y : ℝ => cexp ((b : ℂ) * (y : ℂ) * I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- Two independent standard real Gaussians give a standard circular Gaussian. -/
lemma map_circOf : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => circOf q.1 q.2) = circLaw := by
  have hm : Measurable fun q : ℝ × ℝ => circOf q.1 q.2 := continuous_circOf.measurable
  have hm1 : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [circLaw, charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_map hm1.aemeasurable (by fun_prop)]
  have e1 : ∀ q : ℝ × ℝ, (inner ℝ (circOf q.1 q.2) t : ℝ) = (t.re + t.im) / 2 * q.1 + (t.re - t.im) / 2 * q.2 := by
    intro q
    rw [Complex.inner, circOf]
    simp only [mul_re, conj_re, conj_im, add_re, add_im, div_re, div_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    norm_num
    ring
  have e2 : ∀ q : ℝ × ℝ, (inner ℝ ((q.1 : ℂ) + (q.2 : ℂ) * I) t : ℝ) = t.re * q.1 + t.im * q.2 := by
    intro q
    rw [Complex.inner]
    simp only [mul_re, conj_re, conj_im, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  simp only [e1, e2]
  rw [integral_exp_prod, integral_exp_prod, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Reading independent standard Gaussians along an injection gives independent standard Gaussians. -/
lemma measurePreserving_comp_injective {e : κ' → κ} (he : Function.Injective e) :
    MeasurePreserving (fun (g : κ → ℝ) (k : κ') => g (e k)) (Measure.pi fun _ : κ => gaussianReal 0 1)
      (Measure.pi fun _ : κ' => gaussianReal 0 1) := by
  classical
  have hm : Measurable fun (g : κ → ℝ) (k : κ') => g (e k) := Measurable.of_eval fun k => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  set t : κ → Set ℝ := Function.extend e s fun _ => Set.univ with ht
  have hpre : (fun (g : κ → ℝ) (k : κ') => g (e k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h k => ?_⟩
    · by_cases hi : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [ht, he.extend_apply]
        exact h k
      · rw [ht, Function.extend_apply' _ _ _ hi]
        exact Set.mem_univ _
    · have := h (e k)
      rwa [ht, he.extend_apply] at this
  have htm : ∀ i, MeasurableSet (t i) := by
    intro i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [ht, he.extend_apply]
      exact hs k
    · rw [ht, Function.extend_apply' _ _ _ hi]
      exact MeasurableSet.univ
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective e he _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [ht, Function.extend_apply' _ _ _ hi, measure_univ]
  · rw [ht, he.extend_apply]

/-- **The normalized column of the noise.** For a coordinate `c` and coordinates `r ≠ c`, the entries
`((g_{rc} + g_{cr}) + i(g_{rc} - g_{cr}))/2` of independent standard Gaussians `g` are independent standard circular
Gaussians. -/
lemma map_colNoise {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (R : Finset ι) (hc : c ∉ R) :
    (stdGaussianVec (ι × ι)).map (fun g (r : R) => circOf (g ((r : ι), c)) (g (c, (r : ι)))) =
      Measure.pi fun _ : R => circLaw := by
  classical
  set emb : R ⊕ R → ι × ι := Sum.elim (fun r => ((r : ι), c)) (fun r => (c, (r : ι))) with hemb
  have hinj : Function.Injective emb := by
    have hne : ∀ r : R, (r : ι) ≠ c := fun r h => hc (h ▸ r.2)
    rintro (a | a) (b | b) h <;> simp only [hemb, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h.1)
    · exact absurd h.1 (hne a)
    · exact absurd h.1.symm (hne b)
    · exact congrArg Sum.inr (Subtype.ext h.2)
  have h1 := measurePreserving_comp_injective (κ := ι × ι) hinj
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : R ⊕ R => gaussianReal 0 1)
  have h3 := MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ R (fun _ => gaussianReal 0 1) fun _ => gaussianReal 0 1)
  have h := h3.comp (h2.comp h1)
  have e : (fun g (r : R) => circOf (g ((r : ι), c)) (g (c, (r : ι)))) =
      (fun (x : R → ℝ × ℝ) (r : R) => circOf (x r).1 (x r).2) ∘
        ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ R).symm ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : R ⊕ R => ℝ) ∘
          fun (g : ι × ι → ℝ) (k : R ⊕ R) => g (emb k)) := by
    funext g r
    rfl
  have hf : Measurable fun (x : R → ℝ × ℝ) (r : R) => circOf (x r).1 (x r).2 :=
    Measurable.of_eval fun r => continuous_circOf.measurable.comp (measurable_pi_apply r)
  rw [e, ← Measure.map_map hf h.measurable, stdGaussianVec, h.map_eq,
    Measure.pi_map_pi (f := fun _ (q : ℝ × ℝ) => circOf q.1 q.2) fun _ => continuous_circOf.measurable.aemeasurable]
  simp only [map_circOf]

end QD.M14Exterior
