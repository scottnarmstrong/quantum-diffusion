module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Support

/-!
# Proposition 20.2: the squared window and the profile

"Where the integrand is nonzero, we have `|u - λ| ≤ δ'` and at least one of `u, λ` belongs to
`supp F`. Thus `u ∈ E + δ supp χ + [-δ', δ']` and `|F(u) - F(λ)| ≤ ‖χ'‖_∞ δ'/δ`. The squared window integrates to one in `λ`
against the indicated measure." Here: the mean value bound for the profile, the support of the window, the compact set
`E + δ supp χ + [-δ', δ']`, and Tonelli for the squared window against a finite measure.
-/

@[expose] public section

open MeasureTheory Function
open scoped ContDiff

namespace QD.Freeze

variable {f χ : ℝ → ℝ}

/-- The mean value bound `|χ(a) - χ(b)| ≤ ‖χ'‖_∞ |a - b|`, with `‖χ'‖_∞ = ⨆ θ, |χ'(θ)|`. -/
lemma abs_sub_le_profile (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (a b : ℝ) :
    |χ a - χ b| ≤ (⨆ θ, |deriv χ θ|) * |a - b| := by
  have hd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hbdd : BddAbove (Set.range fun θ => ‖deriv χ θ‖) :=
    hd.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (𝕜 := ℝ) (f := χ)
    (fun x _ => (hχ.differentiable (by simp)).differentiableAt) (fun x _ => le_ciSup hbdd x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using this

lemma iSup_abs_deriv_nonneg : 0 ≤ ⨆ θ, |deriv χ θ| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma hasCompactSupport_of_tsupport (hfs : tsupport f ⊆ Set.Ioo (-1) 1) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) (hfs.trans Set.Ioo_subset_Icc_self)

/-- Where the window `f((u - s)/δ')` is nonzero, `|u - s| < δ'`. -/
lemma abs_sub_lt_of_window (hs : tsupport f ⊆ Set.Ioo (-1) 1) {δ' : ℝ} (hδ' : 0 < δ') {u s : ℝ}
    (h : f ((u - s) / δ') ≠ 0) : |u - s| < δ' := by
  have hmem := hs (subset_tsupport f h)
  have h1 : |(u - s) / δ'| < 1 := abs_lt.2 hmem
  rwa [abs_div, abs_of_pos hδ', div_lt_one hδ'] at h1

/-- The set `E + δ supp χ + [-δ', δ']`. -/
def enlargedSupport (χ : ℝ → ℝ) (E δ δ' : ℝ) : Set ℝ :=
  {u | ∃ θ ∈ tsupport χ, ∃ v : ℝ, |v| ≤ δ' ∧ u = E + δ * θ + v}

lemma isCompact_enlargedSupport (hc : HasCompactSupport χ) (E δ δ' : ℝ) :
    IsCompact (enlargedSupport χ E δ δ') := by
  have h : enlargedSupport χ E δ δ' =
      (fun p : ℝ × ℝ => E + δ * p.1 + p.2) '' (tsupport χ ×ˢ Metric.closedBall 0 δ') := by
    ext u
    simp only [enlargedSupport, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, mem_closedBall_zero_iff,
      Real.norm_eq_abs, Prod.exists]
    constructor
    · rintro ⟨θ, hθ, v, hv, rfl⟩
      exact ⟨θ, v, ⟨hθ, hv⟩, rfl⟩
    · rintro ⟨θ, v, ⟨hθ, hv⟩, rfl⟩
      exact ⟨θ, hθ, v, hv, rfl⟩
  rw [h]
  exact (hc.isCompact.prod (isCompact_closedBall 0 δ')).image (by fun_prop)

lemma measurableSet_enlargedSupport (hc : HasCompactSupport χ) (E δ δ' : ℝ) :
    MeasurableSet (enlargedSupport χ E δ δ') :=
  (isCompact_enlargedSupport hc E δ δ').isClosed.measurableSet

/-- The squared window: `s ↦ f((u - s)/δ')²` is integrable with integral `δ' ∫ f²`. -/
lemma window_sq (hf : Continuous f) (hc : HasCompactSupport f) {δ' : ℝ} (hδ' : 0 < δ') (u : ℝ) :
    Integrable (fun s => f ((u - s) / δ') ^ 2) ∧ ∫ s, f ((u - s) / δ') ^ 2 = δ' * ∫ θ, f θ ^ 2 := by
  have hc2 : HasCompactSupport fun x => f x ^ 2 := hc.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hi : Integrable fun x => f x ^ 2 := (hf.pow 2).integrable_of_hasCompactSupport hc2
  refine ⟨(hi.comp_div hδ'.ne').comp_sub_left u, ?_⟩
  rw [integral_sub_left_eq_self (fun x => f (x / δ') ^ 2) volume u,
    Measure.integral_comp_div (fun x => f x ^ 2) δ', abs_of_pos hδ', smul_eq_mul]

/-- **Tonelli for the squared window** against a finite measure `ν` and a bounded measurable weight `w`:
`∫ ds ∫ f((u - s)/δ')² w(u) dν(u) = δ' (∫ f²) ∫ w dν`. -/
lemma window_tonelli (hf : Continuous f) (hc : HasCompactSupport f) {δ' : ℝ} (hδ' : 0 < δ') (ν : Measure ℝ)
    [IsFiniteMeasure ν] {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hB : ∀ u, |w u| ≤ B) :
    Integrable (fun s => ∫ u, f ((u - s) / δ') ^ 2 * w u ∂ν) ∧
      ∫ s, ∫ u, f ((u - s) / δ') ^ 2 * w u ∂ν = δ' * (∫ θ, f θ ^ 2) * ∫ u, w u ∂ν := by
  set K : ℝ → ℝ → ℝ := fun s u => f ((u - s) / δ') ^ 2 * w u with hKd
  have hfm := hf.measurable
  have hK : Measurable (uncurry K) := by
    change Measurable fun p : ℝ × ℝ => f ((p.2 - p.1) / δ') ^ 2 * w p.2
    fun_prop
  have hnorm : ∀ u, ∫ s, ‖K s u‖ = (δ' * ∫ θ, f θ ^ 2) * |w u| := fun u => by
    simp only [hKd, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, (window_sq hf hc hδ' u).2]
  have hprod : Integrable (uncurry K) (volume.prod ν) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun u => (window_sq hf hc hδ' u).1.mul_const (w u), ?_⟩
    refine Integrable.of_bound (hK.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
      ((δ' * ∫ θ, f θ ^ 2) * B) (Filter.Eventually.of_forall fun u => ?_)
    change ‖∫ s, ‖K s u‖‖ ≤ _
    have h0 : 0 ≤ δ' * ∫ θ, f θ ^ 2 := mul_nonneg hδ'.le (integral_nonneg fun _ => sq_nonneg _)
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB u) h0
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  simp only [hKd, integral_mul_const, fun u => (window_sq hf hc hδ' u).2]
  rw [integral_const_mul]

end QD.Freeze
