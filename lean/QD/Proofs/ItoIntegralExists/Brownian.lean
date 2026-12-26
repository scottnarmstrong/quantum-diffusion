module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Moments of the increments of a Brownian family

For `W` a Brownian family for `ℱ` (`QD.IsBrownianFamily`), `a ≤ b` and `ξ` an `ℱ a`-measurable random variable:
`𝔼[ξ (Wᵢ(b) - Wᵢ(a))] = 0` and `𝔼[ξ (Wᵢ(b) - Wᵢ(a)) (Wⱼ(b) - Wⱼ(a))] = δᵢⱼ (b - a) 𝔼[ξ]`
(`integral_mul_incr`, `integral_mul_incr_mul_incr`), with the integrability of these products.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem bm_prob (hW : IsBrownianFamily P ℱ W) : IsProbabilityMeasure P := hW.1

theorem bm_brownian (hW : IsBrownianFamily P ℱ W) (i : κ) : IsBrownianReal (W i) P :=
  hW.2.1 i

theorem bm_measurable (hW : IsBrownianFamily P ℱ W) (i : κ) (t : ℝ≥0) :
    Measurable[ℱ t] (W i t) :=
  hW.2.2.2.1 i t

theorem bm_memLp (hW : IsBrownianFamily P ℱ W) (i : κ) (t : ℝ≥0) {p : ℝ≥0∞}
    (hp : p ≠ ⊤) : MemLp (W i t) p P :=
  ((bm_brownian hW i).hasLaw_eval t).memLp (memLp_id_gaussianReal' p hp)

theorem bm_memLp_incr (hW : IsBrownianFamily P ℱ W) (i : κ) (s t : ℝ≥0) {p : ℝ≥0∞}
    (hp : p ≠ ⊤) : MemLp (fun ω ↦ W i t ω - W i s ω) p P :=
  (bm_memLp hW i t hp).sub (bm_memLp hW i s hp)

theorem bm_integral_incr (hW : IsBrownianFamily P ℱ W) (i : κ) (s t : ℝ≥0) :
    ∫ ω, (W i t ω - W i s ω) ∂P = 0 := by
  have := bm_prob hW
  rw [integral_sub ((bm_memLp hW i t ENNReal.one_ne_top).integrable le_rfl)
    ((bm_memLp hW i s ENNReal.one_ne_top).integrable le_rfl), (bm_brownian hW i).integral_eval,
    (bm_brownian hW i).integral_eval, sub_zero]

theorem bm_integral_incr_sq (hW : IsBrownianFamily P ℱ W) (i : κ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W i t ω - W i s ω) ^ 2 ∂P = (t : ℝ) - s := by
  have := bm_prob hW
  have hlaw := (bm_brownian hW i).hasLaw_sub t s
  have hv : Var[fun x : ℝ ↦ x; gaussianReal 0 (nndist t.1 s.1)] = nndist t.1 s.1 :=
    variance_fun_id_gaussianReal
  rw [variance_eq_integral aemeasurable_id'] at hv
  have hmean : ∫ x, x ∂gaussianReal 0 (nndist t.1 s.1) = 0 := integral_id_gaussianReal
  rw [hmean] at hv
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_def, Pi.sub_apply, sub_zero] at hcomp hv
  rw [hcomp, hv, coe_nndist, Real.dist_eq, abs_of_nonneg (by simpa using hst)]
  rfl

/-- The increments after `a`, as a random path. -/
def incrAfter (W : κ → ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) : κ → ℝ≥0 → ℝ := fun i u ↦ W i (a + u) ω - W i a ω

theorem incr_eq_incrAfter {a b : ℝ≥0} (hab : a ≤ b) (i : κ) (ω : Ω) :
    W i b ω - W i a ω = incrAfter W a ω i (b - a) := by
  simp only [incrAfter, add_tsub_cancel_of_le hab]

/-- A measurable function of the increments after `a` is independent of `ℱ a`. -/
theorem bm_indepFun_incr (hW : IsBrownianFamily P ℱ W) {a : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : Measurable[ℱ a] ξ) {g : (κ → ℝ≥0 → ℝ) → ℝ} (hg : Measurable g) :
    IndepFun ξ (fun ω ↦ g (incrAfter W a ω)) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hW.2.2.2.2 a).symm ?_) hξ.comap_le
  exact (hg.comp (comap_measurable _)).comap_le

theorem measurable_eval_incr (i : κ) (u : ℝ≥0) : Measurable fun x : κ → ℝ≥0 → ℝ ↦ x i u :=
  (measurable_pi_apply u).comp (measurable_pi_apply i)

/-- `𝔼[ξ g(increments after a)] = 𝔼[ξ] 𝔼[g(increments after a)]`. -/
theorem bm_integral_mul_incrFun (hW : IsBrownianFamily P ℱ W) {a : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : Measurable[ℱ a] ξ) {g : (κ → ℝ≥0 → ℝ) → ℝ} (hg : Measurable g)
    (hgW : AEStronglyMeasurable (fun ω ↦ g (incrAfter W a ω)) P) :
    ∫ ω, ξ ω * g (incrAfter W a ω) ∂P = (∫ ω, ξ ω ∂P) * ∫ ω, g (incrAfter W a ω) ∂P :=
  (bm_indepFun_incr hW hξ hg).integral_fun_mul_eq_mul_integral
    (hξ.mono (ℱ.le a) le_rfl).aestronglyMeasurable hgW

theorem bm_integral_mul_incr (hW : IsBrownianFamily P ℱ W) {a b : ℝ≥0} (hab : a ≤ b)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ a] ξ) (i : κ) :
    ∫ ω, ξ ω * (W i b ω - W i a ω) ∂P = 0 := by
  have h := bm_integral_mul_incrFun hW hξ (measurable_eval_incr i (b - a))
    ((bm_memLp_incr hW i a b ENNReal.one_ne_top).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun ω ↦ incr_eq_incrAfter hab i ω))
  simp only [← incr_eq_incrAfter hab] at h
  rw [h, bm_integral_incr hW, mul_zero]

theorem bm_integral_incr_mul_incr (hW : IsBrownianFamily P ℱ W) [DecidableEq κ] {a b : ℝ≥0}
    (hab : a ≤ b) (i j : κ) :
    ∫ ω, (W i b ω - W i a ω) * (W j b ω - W j a ω) ∂P = if i = j then (b : ℝ) - a else 0 := by
  split_ifs with hij
  · subst hij
    rw [← bm_integral_incr_sq hW i hab]
    congr 1
    funext ω
    ring
  · have hind : IndepFun (fun ω ↦ W i b ω - W i a ω) (fun ω ↦ W j b ω - W j a ω) P := by
      have h0 := hW.2.2.1.indepFun hij
      have hm : ∀ k : κ, Measurable fun x : ℝ≥0 → ℝ ↦ x b - x a := fun _ ↦
        (measurable_pi_apply b).sub (measurable_pi_apply a)
      exact h0.comp (hm i) (hm j)
    rw [hind.integral_fun_mul_eq_mul_integral
      (bm_memLp_incr hW i a b ENNReal.one_ne_top).aestronglyMeasurable (bm_memLp_incr hW j a b ENNReal.one_ne_top).aestronglyMeasurable]
    simp only [bm_integral_incr hW, mul_zero]

theorem bm_integral_mul_incr_mul_incr (hW : IsBrownianFamily P ℱ W) [DecidableEq κ]
    {a b : ℝ≥0} (hab : a ≤ b) {ξ : Ω → ℝ} (hξ : Measurable[ℱ a] ξ) (i j : κ) :
    ∫ ω, ξ ω * ((W i b ω - W i a ω) * (W j b ω - W j a ω)) ∂P =
      (if i = j then (b : ℝ) - a else 0) * ∫ ω, ξ ω ∂P := by
  have hg : Measurable fun x : κ → ℝ≥0 → ℝ ↦ x i (b - a) * x j (b - a) :=
    (measurable_eval_incr i _).mul (measurable_eval_incr j _)
  have h := bm_integral_mul_incrFun hW hξ hg
    (((bm_memLp_incr hW i a b ENNReal.one_ne_top).aestronglyMeasurable.mul (bm_memLp_incr hW j a b ENNReal.one_ne_top).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, incr_eq_incrAfter hab i ω, incr_eq_incrAfter hab j ω]))
  simp only [← incr_eq_incrAfter hab] at h
  rw [h, bm_integral_incr_mul_incr hW hab, mul_comm]

/-- `ξ (Wᵢ(b) - Wᵢ(a))` is integrable for integrable `ℱ a`-measurable `ξ`. -/
theorem bm_integrable_mul_incr (hW : IsBrownianFamily P ℱ W) {a b : ℝ≥0} (hab : a ≤ b)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ a] ξ) (hξi : Integrable ξ P) (i : κ) :
    Integrable (fun ω ↦ ξ ω * (W i b ω - W i a ω)) P := by
  have := bm_prob hW
  have hind := bm_indepFun_incr hW hξ (measurable_eval_incr i (b - a))
  have h := hind.integrable_mul hξi
    (((bm_memLp_incr hW i a b ENNReal.one_ne_top).integrable le_rfl).congr
      (Filter.Eventually.of_forall fun ω ↦ incr_eq_incrAfter hab i ω))
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply, incr_eq_incrAfter hab i ω]

/-- `ξ (Wᵢ(b) - Wᵢ(a)) (Wⱼ(b) - Wⱼ(a))` is integrable for integrable `ℱ a`-measurable `ξ`. -/
theorem bm_integrable_mul_incr_mul_incr (hW : IsBrownianFamily P ℱ W) {a b : ℝ≥0} (hab : a ≤ b)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ a] ξ) (hξi : Integrable ξ P) (i j : κ) :
    Integrable (fun ω ↦ ξ ω * ((W i b ω - W i a ω) * (W j b ω - W j a ω))) P := by
  have := bm_prob hW
  have hg : Measurable fun x : κ → ℝ≥0 → ℝ ↦ x i (b - a) * x j (b - a) :=
    (measurable_eval_incr i _).mul (measurable_eval_incr j _)
  have hind := bm_indepFun_incr hW hξ hg
  have hprod : Integrable (fun ω ↦ (W i b ω - W i a ω) * (W j b ω - W j a ω)) P :=
    (bm_memLp_incr hW i a b (p := 2) ENNReal.ofNat_ne_top).integrable_mul
      (bm_memLp_incr hW j a b (p := 2) ENNReal.ofNat_ne_top)
  have h := hind.integrable_mul hξi
    (hprod.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [incr_eq_incrAfter hab i ω, incr_eq_incrAfter hab j ω]))
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply, incr_eq_incrAfter hab i ω, incr_eq_incrAfter hab j ω]

end QD.ItoIntegralExists
