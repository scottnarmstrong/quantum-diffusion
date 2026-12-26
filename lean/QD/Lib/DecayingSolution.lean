module

public import QD.Defs.M13.Solution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Library: decaying solutions of constant coefficient equations on `ℝ³` by their Fourier multiplier

* `fderiv_fourier_neg`, `contDiff_fourier_neg`, `secondPartial_fourier_neg`: derivatives of `y ↦ 𝓕 h (-y)` when the moments of
  `h` up to order `2` are integrable (`Moments`).
* `isDecayingSolution_fourier`: for `f ∈ C_c^∞` and `Re ζ > 0`, `y ↦ 𝓕 (symb a (ζρ) ρ f) (-y)` is a decaying solution of
  `(-div a∇ + ζρ)u = ρf`.
* `fourierR3_eq`: `QD.fourierR3` in Mathlib's normalization.
* `hasDerivAt_fourier_param`: the derivative of `𝓕 (F/(w + zh))` in the parameter `z` at `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix FourierTransform ContDiff RealInnerProductSpace

namespace QD.Lib.DecayingSolution

lemma continuous_quadForm (a : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (quadForm a) := by
  unfold quadForm
  have h : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w.ofLp := PiLp.continuous_ofLp 2 _
  exact h.dotProduct (continuous_const.matrix_mulVec h)

/-- The coordinate `j` of a point of `ℝ³`, multiplied by `2πi`. -/
noncomputable def dmul (j : Fin 3) (h : EuclideanSpace ℝ (Fin 3) → ℂ) (w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  2 * Real.pi * Complex.I * (w j : ℂ) * h w

/-- The moments up to order `2` of `h` are integrable. -/
def Moments (h : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  Continuous h ∧ ∀ k ≤ 2, Integrable fun w => ‖w‖ ^ k * ‖h w‖

lemma norm_dmul_le (j : Fin 3) (h : EuclideanSpace ℝ (Fin 3) → ℂ) (w : EuclideanSpace ℝ (Fin 3)) :
    ‖dmul j h w‖ ≤ 2 * Real.pi * (‖w‖ * ‖h w‖) := by
  have hj : |w j| ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w j
    rwa [Real.norm_eq_abs] at this
  have e : ‖dmul j h w‖ = 2 * Real.pi * (|w j| * ‖h w‖) := by
    simp only [dmul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) Real.two_pi_pos.le

lemma continuous_dmul (j : Fin 3) {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Continuous h) : Continuous (dmul j h) := by
  unfold dmul
  have : Continuous fun w : EuclideanSpace ℝ (Fin 3) => w j := PiLp.continuous_apply 2 _ j
  fun_prop

lemma integrable_dmul (j : Fin 3) {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Continuous h) (k : ℕ)
    (hi : Integrable fun w => ‖w‖ ^ (k + 1) * ‖h w‖) : Integrable fun w => ‖w‖ ^ k * ‖dmul j h w‖ := by
  refine (hi.const_mul (2 * Real.pi)).mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact ((continuous_norm.pow k).mul (continuous_dmul j hh).norm).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_dmul_le j h w) (by positivity)).trans (le_of_eq ?_)
  ring

lemma Moments.integrable {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Moments h) : Integrable h := by
  refine (integrable_norm_iff hh.1.aestronglyMeasurable).1 ?_
  simpa only [pow_zero, one_mul] using hh.2 0 (by norm_num)

/-- **Differentiation of the inverse Fourier integral** in the direction `e_j`. -/
lemma fderiv_fourier_neg {h : EuclideanSpace ℝ (Fin 3) → ℂ} (h0 : Integrable h)
    (h1 : Integrable fun w => ‖w‖ * ‖h w‖) (j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => 𝓕 h (-y)) y (EuclideanSpace.single j 1) = 𝓕 (dmul j h) (-y) := by
  have hd := (Real.hasFDerivAt_fourier h0 h1 (-y)).comp y (hasFDerivAt_id y).neg
  rw [show (fun y => 𝓕 h (-y)) = 𝓕 h ∘ Neg.neg from rfl, hd.fderiv, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hint : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) h) := by
    refine (h1.const_mul (2 * Real.pi * ‖innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))‖)).mono'
      h0.aestronglyMeasurable.fourierSMulRight (Eventually.of_forall fun w => ?_)
    refine (VectorFourier.norm_fourierSMulRight_le _ _ _).trans (le_of_eq ?_)
    ring
  rw [Real.fourier_eq, Real.fourier_eq,
    ContinuousLinearMap.integral_apply ((Real.fourierIntegral_convergent_iff (-y)).2 hint), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have e : VectorFourier.fourierSMulRight (innerSL ℝ) h v (EuclideanSpace.single j 1) = -dmul j h v := by
    rw [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp only [dmul, one_mul, conj_trivial, Complex.real_smul, smul_eq_mul]
    ring
  change -(Real.fourierChar (-⟪v, -y⟫) • VectorFourier.fourierSMulRight (innerSL ℝ) h v (EuclideanSpace.single j 1)) = _
  rw [e, smul_neg, neg_neg]

lemma contDiff_fourier_neg {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Moments h) :
    ContDiff ℝ 2 (fun y => 𝓕 h (-y)) := by
  have h2 : ContDiff ℝ ((2 : ℕ∞)) (𝓕 h) := by
    refine Real.contDiff_fourier fun k hk => ?_
    exact hh.2 k (by exact_mod_cast hk)
  exact h2.comp contDiff_neg

lemma secondPartial_fourier_neg {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Moments h) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : secondPartial (fun y => 𝓕 h (-y)) i j x = 𝓕 (dmul i (dmul j h)) (-x) := by
  have h1 : Integrable fun w => ‖w‖ * ‖h w‖ := by simpa only [pow_one] using hh.2 1 (by norm_num)
  have e : (fun y => fderiv ℝ (fun y => 𝓕 h (-y)) y (EuclideanSpace.single j 1)) = fun y => 𝓕 (dmul j h) (-y) :=
    funext fun y => fderiv_fourier_neg hh.integrable h1 j y
  unfold secondPartial
  rw [e]
  have hi0 : Integrable (dmul j h) := by
    refine (integrable_norm_iff (continuous_dmul j hh.1).aestronglyMeasurable).1 ?_
    simpa only [pow_zero, one_mul] using integrable_dmul j hh.1 0 (by simpa using h1)
  have hi1 : Integrable fun w => ‖w‖ * ‖dmul j h w‖ := by
    simpa only [pow_one] using integrable_dmul j hh.1 1 (hh.2 2 le_rfl)
  exact fderiv_fourier_neg hi0 hi1 i x

/-- The multiplier `ρ f̂ / (4π² wᵗaw + c)`, in Mathlib's normalization of the Fourier transform. -/
noncomputable def symb (a : Matrix (Fin 3) (Fin 3) ℝ) (c : ℂ) (ρ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (ρ : ℂ) / (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c) * 𝓕 f w

lemma re_le_norm_den {q : ℝ} (hq : 0 ≤ q) (c : ℂ) : c.re ≤ ‖(q : ℂ) + c‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_left hq

lemma le_norm_den (q : ℝ) {c : ℂ} (hc : 0 ≤ c.re) : q ≤ ‖(q : ℂ) + c‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re]
  exact le_add_of_nonneg_right hc

lemma den_ne {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {c : ℂ} (hc : 0 < c.re)
    (w : EuclideanSpace ℝ (Fin 3)) : ((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c ≠ 0 :=
  norm_pos_iff.1 (hc.trans_le (re_le_norm_den (mul_nonneg (by positivity) (ha w)) c))

lemma moments_symb {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {c : ℂ} (hc : 0 < c.re) (ρ : ℝ)
    (F : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) : Moments (symb a c ρ F) := by
  have hcont : Continuous (symb a c ρ F) := by
    unfold symb
    have h1 : Continuous fun w => (ρ : ℂ) / (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c) :=
      continuous_const.div ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_quadForm a))).add continuous_const) fun w => den_ne ha hc w
    refine h1.mul ?_
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 F).continuous
  refine ⟨hcont, fun k _ => ?_⟩
  refine (((𝓕 F).integrable_pow_mul volume k).const_mul (‖(ρ : ℂ)‖ / c.re)).mono'
    ((continuous_norm.pow k).mul hcont.norm).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity), symb, norm_mul, norm_div, SchwartzMap.fourier_coe]
  have h2 : ‖(ρ : ℂ)‖ / ‖((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c‖ ≤ ‖(ρ : ℂ)‖ / c.re :=
    div_le_div_of_nonneg_left (norm_nonneg _) hc (re_le_norm_den (mul_nonneg (by positivity) (ha w)) c)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)).trans
    (le_of_eq ?_)
  ring

/-- The sum `∑ a_ij ∂_i∂_j` acts on the Fourier side by `-4π² wᵗaw`. -/
lemma sum_secondPartial {a : Matrix (Fin 3) (Fin 3) ℝ} {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Moments h)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, ∑ j, ((a i j : ℝ) : ℂ) * secondPartial (fun y => 𝓕 h (-y)) i j x =
      -∫ w, Real.fourierChar (-⟪w, -x⟫) • (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) * h w) := by
  have hint : ∀ i j, Integrable fun w => Real.fourierChar (-⟪w, -x⟫) • dmul i (dmul j h) w := by
    intro i j
    refine (Real.fourierIntegral_convergent_iff (-x)).2 ?_
    refine (integrable_norm_iff (continuous_dmul i (continuous_dmul j hh.1)).aestronglyMeasurable).1 ?_
    have h1 := integrable_dmul j hh.1 1 (hh.2 2 le_rfl)
    simpa only [pow_zero, one_mul] using integrable_dmul i (continuous_dmul j hh.1) 0 h1
  have e2 : ∀ i j, ((a i j : ℝ) : ℂ) * secondPartial (fun y => 𝓕 h (-y)) i j x =
      ∫ w, ((a i j : ℝ) : ℂ) * (Real.fourierChar (-⟪w, -x⟫) • dmul i (dmul j h) w) := fun i j => by
    rw [secondPartial_fourier_neg hh, Real.fourier_eq, integral_const_mul]
  have e3 : ∀ i, ∑ j, ((a i j : ℝ) : ℂ) * secondPartial (fun y => 𝓕 h (-y)) i j x =
      ∫ w, ∑ j, ((a i j : ℝ) : ℂ) * (Real.fourierChar (-⟪w, -x⟫) • dmul i (dmul j h) w) := fun i => by
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => e2 i j
  simp only [e3]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hq : ((quadForm a w : ℝ) : ℂ) = ∑ i, ∑ j, ((a i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ) := by
    unfold quadForm dotProduct Matrix.mulVec dotProduct
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∑ i, ∑ j, ((a i j : ℝ) : ℂ) * dmul i (dmul j h) w =
      -(((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) * h w) := by
    push_cast
    rw [hq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dmul]
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((a i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ) * h w) * Complex.I_sq
  change ∑ i, ∑ j, ((a i j : ℝ) : ℂ) * (Real.fourierChar (-⟪w, -x⟫) • dmul i (dmul j h) w) = _
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← mul_neg, ← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The decaying solution** of `(-div a∇ + ζρ) u = ρ f` for a smooth compactly supported `f` and `Re ζ > 0`, by its
Fourier multiplier. -/
lemma isDecayingSolution_fourier {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ w, 0 ≤ quadForm a w) {ζ : ℂ} {ρ : ℝ}
    (hc : 0 < (ζ * ρ).re) {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    IsDecayingSolution a ρ ζ f (fun y => 𝓕 (symb a (ζ * ρ) ρ f) (-y)) := by
  set F : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hfs.toSchwartzMap hf with hF
  have hFf : ⇑F = f := rfl
  set c : ℂ := ζ * ρ with hcdef
  set g := symb a c ρ f with hg
  have hgm : Moments g := moments_symb ha hc ρ F
  refine ⟨contDiff_fourier_neg hgm, fun x => ?_, ?_⟩
  · have hFi : Integrable (𝓕 f) := by
      rw [← hFf, ← SchwartzMap.fourier_coe]
      exact (𝓕 F).integrable
    have hinv : 𝓕 (𝓕 f) (-x) = f x := by
      have h1 : FourierTransformInv.fourierInv (𝓕 F) = F := FourierTransform.fourierInv_fourier_eq F
      have h2 := congrArg (fun u : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ => u x) h1
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe] at h2
      exact h2
    have i1 : Integrable fun w => Real.fourierChar (-⟪w, -x⟫) • (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) * g w) := by
      refine (Real.fourierIntegral_convergent_iff (-x)).2 ?_
      refine (hFi.norm.const_mul ‖(ρ : ℂ)‖).mono' ?_ (Eventually.of_forall fun w => ?_)
      · exact ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_quadForm a))).mul hgm.1).aestronglyMeasurable
      have h4 : 0 ≤ 4 * Real.pi ^ 2 * quadForm a w := mul_nonneg (by positivity) (ha w)
      have hd : 0 < ‖((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c‖ := norm_pos_iff.2 (den_ne ha hc w)
      rw [hg, symb, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h4, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm ‖(ρ : ℂ)‖]
      exact mul_le_mul_of_nonneg_right (le_norm_den _ hc.le) (norm_nonneg _)
    have i2 : Integrable fun w => Real.fourierChar (-⟪w, -x⟫) • g w :=
      (Real.fourierIntegral_convergent_iff (-x)).2 hgm.integrable
    change -(∑ i, ∑ j, ((a i j : ℝ) : ℂ) * secondPartial (fun y => 𝓕 g (-y)) i j x) + ζ * (ρ : ℂ) * 𝓕 g (-x) =
      (ρ : ℂ) * f x
    rw [← hcdef, sum_secondPartial hgm, neg_neg, Real.fourier_eq g, ← integral_const_mul,
      ← integral_add i1 (i2.const_mul _), ← hinv, Real.fourier_eq (𝓕 f), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have e : (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + c) * g w = (ρ : ℂ) * 𝓕 f w := by
      rw [hg, symb, ← mul_assoc, mul_div_cancel₀ _ (den_ne ha hc w)]
    change Real.fourierChar (-⟪w, -x⟫) • (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) * g w) +
        c * (Real.fourierChar (-⟪w, -x⟫) • g w) = (ρ : ℂ) * (Real.fourierChar (-⟪w, -x⟫) • 𝓕 f w)
    simp only [Circle.smul_def, smul_eq_mul]
    linear_combination (Real.fourierChar (-⟪w, -x⟫) : ℂ) * e
  · exact (tendsto_integral_exp_inner_smul_cocompact g).comp (Homeomorph.neg (EuclideanSpace ℝ (Fin 3))).map_cocompact.le

lemma fourierR3_eq (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 3)) :
    fourierR3 f k = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [fourierR3, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫ = -⟪k, x⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
    field_simp
  simp only [smul_eq_mul, e]
  push_cast
  ring_nf

/-- The derivative of `𝓕 (F/(w + zh))` in the parameter `z` at `0`, when the denominators stay away from `0` for `z` near `0`. -/
lemma hasDerivAt_fourier_param {F h w : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : Continuous F) (hh : Continuous h)
    (hw : Continuous w) (hFi : Integrable F) (hFh : Integrable fun v => ‖F v‖ * ‖h v‖) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hlow : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ v, δ ≤ ‖w v + z * h v‖) (y : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun z : ℂ => 𝓕 (fun v => F v / (w v + z * h v)) y) (𝓕 (fun v => -(F v * h v) / w v ^ 2) y) 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ v, w v + z * h v ≠ 0 := fun z hz v =>
    norm_pos_iff.1 (hδ.trans_le (hlow z hz v))
  have hchar : Continuous fun v : EuclideanSpace ℝ (Fin 3) => (Real.fourierChar (-⟪v, y⟫) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hcont : ∀ z ∈ Metric.ball (0 : ℂ) r, Continuous fun v => F v / (w v + z * h v) := fun z hz =>
    hF.div (hw.add (continuous_const.mul hh)) (hne z hz)
  have hcont' : Continuous fun v => -(F v * h v) / (w v + 0 * h v) ^ 2 :=
    (hF.mul hh).neg.div ((hw.add (continuous_const.mul hh)).pow 2) fun v => pow_ne_zero _ (hne 0 h0 v)
  have hint : Integrable fun v => (Real.fourierChar (-⟪v, y⟫) : ℂ) * (F v / (w v + 0 * h v)) := by
    refine (hFi.norm.div_const δ).mono' (hchar.mul (hcont 0 h0)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hlow 0 h0 v)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z v => (Real.fourierChar (-⟪v, y⟫) : ℂ) * (F v / (w v + z * h v)))
    (F' := fun z v => (Real.fourierChar (-⟪v, y⟫) : ℂ) * (-(F v * h v) / (w v + z * h v) ^ 2)) (x₀ := (0 : ℂ))
    (s := Metric.ball (0 : ℂ) r) (bound := fun v => ‖F v‖ * ‖h v‖ / δ ^ 2) (μ := volume) (Metric.ball_mem_nhds _ hr)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
      exact (hchar.mul (hcont z hz)).aestronglyMeasurable)
    hint (hchar.mul hcont').aestronglyMeasurable
    (Eventually.of_forall fun v z hz => by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_div, norm_neg, norm_mul, norm_pow]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le (hlow z hz v) 2))
    (hFh.div_const _)
    (Eventually.of_forall fun v z hz => by
      have h1 : HasDerivAt (fun z : ℂ => w v + z * h v) (h v) z := by
        simpa using ((hasDerivAt_id z).mul_const (h v)).const_add (w v)
      refine (((h1.fun_inv (hne z hz v)).const_mul (F v)).const_mul
        (Real.fourierChar (-⟪v, y⟫) : ℂ)).congr_deriv ?_
      ring)).2
  have e1 : (fun z : ℂ => 𝓕 (fun v => F v / (w v + z * h v)) y) =
      fun z => ∫ v, (Real.fourierChar (-⟪v, y⟫) : ℂ) * (F v / (w v + z * h v)) := by
    funext z
    rw [Real.fourier_eq]
    rfl
  rw [e1]
  refine main.congr_deriv ?_
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero, Circle.smul_def, smul_eq_mul]

end QD.Lib.DecayingSolution
