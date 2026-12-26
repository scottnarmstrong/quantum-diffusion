module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# The variance inequality for independent replacements

"Apply the variance inequality for independent replacements" (proof of Lemma 14.12): "The first inequality follows by
revealing the groups successively and applying Jensen's inequality to the independent copy". Here the coordinates have a product
law `μ`, the groups are the fibres of `gr`, and `mix A x y` takes the coordinates in `A` from the independent copy `y`. The
telescoping sum over the groups uses only that swapping a set of coordinates between `x` and `y` preserves `μ ⊗ μ`, and gives
`E|f|² ≤ ½ ∑_k E|f(x) - f(x^{(k)})|²` for `E f = 0`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace QD.M9Smoothing

variable {ι : Type*} {K : Type*} [DecidableEq K]

/-- The coordinates in `A` from `y`, the others from `x`. -/
def mix (A : ι → Prop) [DecidablePred A] (x y : ι → ℝ) : ι → ℝ :=
  fun i => if A i then y i else x i

/-- The exchange of the coordinates in `A` between a vector and its independent copy. -/
def swapOn (A : ι → Prop) [DecidablePred A] (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (mix A z.1 z.2, mix A z.2 z.1)

lemma measurable_mix (A : ι → Prop) [DecidablePred A] :
    Measurable fun z : (ι → ℝ) × (ι → ℝ) => mix A z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold mix
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

variable [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

lemma measurePreserving_swapOn (A : ι → Prop) [DecidablePred A] :
    MeasurePreserving (swapOn A) ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι ν ν
  have h2 : MeasurePreserving
      (fun (z : ι → ℝ × ℝ) (i : ι) => (fun p : ℝ × ℝ => if A i then p.swap else p) (z i))
      (Measure.pi fun i => (ν i).prod (ν i)) (Measure.pi fun i => (ν i).prod (ν i)) := by
    refine measurePreserving_pi (fun i => (ν i).prod (ν i)) (fun i => (ν i).prod (ν i))
      (f := fun i (p : ℝ × ℝ) => if A i then p.swap else p) fun i => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have e : swapOn A = MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι ∘
      (fun (z : ι → ℝ × ℝ) (i : ι) => (fun p : ℝ × ℝ => if A i then p.swap else p) (z i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm := by
    funext z
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    · simp only [swapOn, mix, Function.comp_apply, MeasurableEquiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk, Equiv.arrowProdEquivProdArrow]
      dsimp
      split_ifs <;> rfl
  rw [e]
  exact h.comp (h2.comp h.symm)

/-- A change of variables by the exchange of the coordinates in `A`. -/
lemma integral_swapOn (A : ι → Prop) [DecidablePred A] {F : (ι → ℝ) × (ι → ℝ) → ℂ}
    (hF : Measurable F) :
    ∫ z, F (swapOn A z) ∂(Measure.pi ν).prod (Measure.pi ν) = ∫ z, F z ∂(Measure.pi ν).prod (Measure.pi ν) := by
  have h := measurePreserving_swapOn (ν := ν) A
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hF.aestronglyMeasurable)).symm

variable (gr : ι → K) {f : (ι → ℝ) → ℂ} {C : ℝ}

/-- One step of the telescoping sum: the group `k` has not been replaced yet. -/
lemma variance_step (hf : Measurable f) (hb : ∀ v, ‖f v‖ ≤ C) {A : Finset K} {k : K} (hk : k ∉ A) :
    ‖∫ z, f z.1 * conj (f (mix (fun i => gr i ∈ A) z.1 z.2) - f (mix (fun i => gr i ∈ insert k A) z.1 z.2))
        ∂(Measure.pi ν).prod (Measure.pi ν)‖ ≤
      1 / 2 * ∫ z, ‖f z.1 - f (mix (fun i => gr i = k) z.1 z.2)‖ ^ 2 ∂(Measure.pi ν).prod (Measure.pi ν) := by
  set μ := (Measure.pi ν).prod (Measure.pi ν) with hμ
  set Δ : (ι → ℝ) × (ι → ℝ) → ℂ := fun z =>
    f (mix (fun i => gr i ∈ A) z.1 z.2) - f (mix (fun i => gr i ∈ insert k A) z.1 z.2) with hΔ
  set E : (ι → ℝ) × (ι → ℝ) → ℂ := fun z => f z.1 - f (mix (fun i => gr i = k) z.1 z.2) with hE
  have m1 : Measurable fun z : (ι → ℝ) × (ι → ℝ) => f z.1 := hf.comp measurable_fst
  have mm : ∀ (B : ι → Prop) [DecidablePred B], Measurable fun z : (ι → ℝ) × (ι → ℝ) => f (mix B z.1 z.2) :=
    fun B _ => hf.comp (measurable_mix B)
  have mΔ : Measurable Δ := (mm _).sub (mm _)
  have mE : Measurable E := m1.sub (mm _)
  have bsub : ∀ u v : ι → ℝ, ‖f u - f v‖ ≤ 2 * C := fun u v =>
    (norm_sub_le _ _).trans (by linarith [hb u, hb v])
  have bΔ : ∀ z, ‖Δ z‖ ≤ 2 * C := fun z => bsub _ _
  have bE : ∀ z, ‖E z‖ ≤ 2 * C := fun z => bsub _ _
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have int : ∀ (F : (ι → ℝ) × (ι → ℝ) → ℂ) (B : ℝ), Measurable F → (∀ z, ‖F z‖ ≤ B) → Integrable F μ :=
    fun F B hF h => Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ h)
  have mcΔ : Measurable fun z => conj (Δ z) := Complex.continuous_conj.measurable.comp mΔ
  have i1 : Integrable (fun z => f z.1 * conj (Δ z)) μ := by
    refine int _ (C * (2 * C)) (m1.mul mcΔ) fun z => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hb _) (bΔ z) (norm_nonneg _) C0
  have i2 : Integrable (fun z => f (mix (fun i => gr i = k) z.1 z.2) * conj (Δ z)) μ := by
    refine int _ (C * (2 * C)) ((mm _).mul mcΔ) fun z => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hb _) (bΔ z) (norm_nonneg _) C0
  have hanti : ∀ z, Δ (swapOn (fun i => gr i = k) z) = -Δ z := by
    intro z
    have e1 : mix (fun i => gr i ∈ A) (swapOn (fun i => gr i = k) z).1 (swapOn (fun i => gr i = k) z).2 =
        mix (fun i => gr i ∈ insert k A) z.1 z.2 := by
      funext i
      by_cases hi : gr i = k
      · simp [mix, swapOn, hi, hk]
      · simp [mix, swapOn, hi]
    have e2 : mix (fun i => gr i ∈ insert k A) (swapOn (fun i => gr i = k) z).1 (swapOn (fun i => gr i = k) z).2 =
        mix (fun i => gr i ∈ A) z.1 z.2 := by
      funext i
      by_cases hi : gr i = k
      · simp [mix, swapOn, hi, hk]
      · simp [mix, swapOn, hi]
    simp only [hΔ, e1, e2, neg_sub]
  have hsw : ∫ z, f z.1 * conj (Δ z) ∂μ = -∫ z, f (mix (fun i => gr i = k) z.1 z.2) * conj (Δ z) ∂μ := by
    rw [← integral_neg, hμ, ← integral_swapOn (fun i => gr i = k) (F := fun z => f z.1 * conj (Δ z)) (m1.mul mcΔ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hanti, map_neg, mul_neg]
    rfl
  have htwo : ∫ z, f z.1 * conj (Δ z) ∂μ = (1 / 2 : ℂ) * ∫ z, E z * conj (Δ z) ∂μ := by
    have h : ∫ z, E z * conj (Δ z) ∂μ =
        ∫ z, f z.1 * conj (Δ z) ∂μ - ∫ z, f (mix (fun i => gr i = k) z.1 z.2) * conj (Δ z) ∂μ := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [hE, sub_mul])
    rw [h, hsw]
    ring
  -- the second factor has the same second moment
  have hsq : ∫ z, ‖Δ z‖ ^ 2 ∂μ = ∫ z, ‖E z‖ ^ 2 ∂μ := by
    have hΔE : ∀ z, Δ z = E (swapOn (fun i => gr i ∈ A) z) := by
      intro z
      have e : mix (fun i => gr i = k) (swapOn (fun i => gr i ∈ A) z).1 (swapOn (fun i => gr i ∈ A) z).2 =
          mix (fun i => gr i ∈ insert k A) z.1 z.2 := by
        funext i
        by_cases hi : gr i = k
        · simp [mix, swapOn, hi, hk]
        · simp [mix, swapOn, hi]
      simp only [hΔ, hE, e]
      rfl
    have h := measurePreserving_swapOn (ν := ν) (fun i => gr i ∈ A)
    conv_rhs => rw [hμ, ← h.map_eq]
    rw [integral_map h.measurable.aemeasurable (mE.norm.pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [hΔE])
  have isq : ∀ F : (ι → ℝ) × (ι → ℝ) → ℂ, Measurable F → (∀ z, ‖F z‖ ≤ 2 * C) →
      Integrable (fun z => ‖F z‖ ^ 2) μ := by
    intro F hF h
    refine Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable ((2 * C) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2
  have hcs : ‖∫ z, E z * conj (Δ z) ∂μ‖ ≤ ∫ z, ‖E z‖ ^ 2 ∂μ := by
    refine (norm_integral_le_of_norm_le (g := fun z => (‖E z‖ ^ 2 + ‖Δ z‖ ^ 2) / 2)
      (((isq E mE bE).add (isq Δ mΔ bΔ)).div_const 2) (ae_of_all _ fun z => ?_)).trans_eq ?_
    · rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖E z‖ - ‖Δ z‖)]
    · rw [integral_div, integral_add (isq E mE bE) (isq Δ mΔ bΔ), hsq]
      ring
  change ‖∫ z, f z.1 * conj (Δ z) ∂μ‖ ≤ 1 / 2 * ∫ z, ‖E z‖ ^ 2 ∂μ
  rw [htwo, norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  exact mul_le_mul_of_nonneg_left hcs (by norm_num)

/-- The variance inequality for independent replacements. -/
lemma variance_le (hf : Measurable f) (hb : ∀ v, ‖f v‖ ≤ C) (h0 : ∫ v, f v ∂Measure.pi ν = 0) (s : Finset K)
    (hs : ∀ i, gr i ∈ s) :
    ∫ v, ‖f v‖ ^ 2 ∂Measure.pi ν ≤
      1 / 2 * ∑ k ∈ s, ∫ z, ‖f z.1 - f (mix (fun i => gr i = k) z.1 z.2)‖ ^ 2 ∂(Measure.pi ν).prod (Measure.pi ν) := by
  set μ := (Measure.pi ν).prod (Measure.pi ν) with hμ
  have m1 : Measurable fun z : (ι → ℝ) × (ι → ℝ) => f z.1 := hf.comp measurable_fst
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have int : ∀ F : (ι → ℝ) × (ι → ℝ) → ℂ, Measurable F → (∀ z, ‖F z‖ ≤ C) →
      Integrable (fun z => f z.1 * conj (f z.1 - F z)) μ := by
    intro F hF h
    refine Integrable.of_bound (m1.mul (Complex.continuous_conj.measurable.comp (m1.sub hF))).aestronglyMeasurable
      (C * (2 * C)) (ae_of_all _ fun z => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hb _) ((norm_sub_le _ _).trans (by linarith [hb z.1, h z])) (norm_nonneg _) C0
  have mm : ∀ (B : ι → Prop) [DecidablePred B], Measurable fun z : (ι → ℝ) × (ι → ℝ) => f (mix B z.1 z.2) :=
    fun B _ => hf.comp (measurable_mix B)
  have bsub : ∀ u v : ι → ℝ, ‖f u - f v‖ ≤ 2 * C := fun u v =>
    (norm_sub_le _ _).trans (by linarith [hb u, hb v])
  have key : ∀ A : Finset K, ‖∫ z, f z.1 * conj (f z.1 - f (mix (fun i => gr i ∈ A) z.1 z.2)) ∂μ‖ ≤
      1 / 2 * ∑ k ∈ A, ∫ z, ‖f z.1 - f (mix (fun i => gr i = k) z.1 z.2)‖ ^ 2 ∂μ := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have e : ∀ z : (ι → ℝ) × (ι → ℝ), mix (fun i => gr i ∈ (∅ : Finset K)) z.1 z.2 = z.1 := fun z => by
        funext i
        simp [mix]
      simp [e]
    | insert k A hk ih =>
      have i1 := int _ (mm (fun i => gr i ∈ A)) fun z => hb _
      have i2 : Integrable (fun z => f z.1 * conj (f (mix (fun i => gr i ∈ A) z.1 z.2) -
          f (mix (fun i => gr i ∈ insert k A) z.1 z.2))) μ := by
        refine Integrable.of_bound (m1.mul (Complex.continuous_conj.measurable.comp
          ((mm _).sub (mm _)))).aestronglyMeasurable (C * (2 * C)) (ae_of_all _ fun z => ?_)
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hb _) (bsub _ _) (norm_nonneg _) C0
      have e : ∫ z, f z.1 * conj (f z.1 - f (mix (fun i => gr i ∈ insert k A) z.1 z.2)) ∂μ =
          ∫ z, f z.1 * conj (f z.1 - f (mix (fun i => gr i ∈ A) z.1 z.2)) ∂μ +
            ∫ z, f z.1 * conj (f (mix (fun i => gr i ∈ A) z.1 z.2) -
              f (mix (fun i => gr i ∈ insert k A) z.1 z.2)) ∂μ := by
        rw [← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [map_sub]
        ring
      rw [e, Finset.sum_insert hk, mul_add, add_comm (1 / 2 * _)]
      exact (norm_add_le _ _).trans (add_le_add ih (variance_step gr hf hb hk))
  have e : ∫ z, f z.1 * conj (f z.1 - f (mix (fun i => gr i ∈ s) z.1 z.2)) ∂μ =
      ((∫ v, ‖f v‖ ^ 2 ∂Measure.pi ν : ℝ) : ℂ) := by
    have e1 : ∀ z : (ι → ℝ) × (ι → ℝ), mix (fun i => gr i ∈ s) z.1 z.2 = z.2 := fun z => by
      funext i
      simp [mix, hs i]
    have i1 : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => f z.1 * conj (f z.1)) μ := by
      refine Integrable.of_bound (m1.mul (Complex.continuous_conj.measurable.comp m1)).aestronglyMeasurable
        (C * C) (ae_of_all _ fun z => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hb _) (hb _) (norm_nonneg _) C0
    have i2 : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => f z.1 * conj (f z.2)) μ := by
      refine Integrable.of_bound (m1.mul (Complex.continuous_conj.measurable.comp
        (hf.comp measurable_snd))).aestronglyMeasurable (C * C) (ae_of_all _ fun z => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hb _) (hb _) (norm_nonneg _) C0
    have h2 : ∫ z, f z.1 * conj (f z.2) ∂μ = 0 := by
      rw [hμ, integral_prod_mul f fun y => conj (f y), h0, zero_mul]
    simp only [e1, map_sub, mul_sub]
    rw [integral_sub i1 i2, h2, sub_zero, hμ, integral_fun_fst fun v => f v * conj (f v), ← integral_complex_ofReal]
    simp only [probReal_univ, one_smul]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp only [Complex.mul_conj']
      norm_cast)
  have h := key s
  rw [e, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
  exact h

end QD.M9Smoothing
