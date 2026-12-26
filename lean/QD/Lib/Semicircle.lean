module

public import QD.Defs.Model.Semicircle
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Library: the semicircle equation `m² + z m + 1 = 0` and the bounds of `msc` in the bulk

For `Im z > 0` the integral `scStieltjes z` is computed by the substitution `s = 2 cos θ` and a contour integral on the unit circle:
it is the root of `m² + z m + 1 = 0` inside the unit disc. The last two lemmas give the values `msc(z)` on either side of the real
axis, at `Im z > 0`, `Im z < 0` and at the boundary, and the bounds which follow from the equation.
-/

public section

open MeasureTheory Complex intervalIntegral Set
open scoped ComplexConjugate Real

namespace QD.Lib.Semicircle

/-- The quadratic `m² + z m + 1 = 0` has a root inside the unit disc when `Im z > 0`. -/
lemma exists_small_root {z : ℂ} (hz : 0 < z.im) : ∃ m : ℂ, m * m + z * m + 1 = 0 ∧ ‖m‖ < 1 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (z * z - 4)
  set r : ℂ := (-z + d) / 2 with hr
  have hroot : r * r + z * r + 1 = 0 := by
    rw [hr]
    linear_combination (-1 / 4 : ℂ) * hd
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hroot
    simp at hroot
  have hroot' : r⁻¹ * r⁻¹ + z * r⁻¹ + 1 = 0 := by
    field_simp
    linear_combination hroot
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · exact ⟨r, hroot, h⟩
  · exfalso
    have hinv : r⁻¹ = conj r := Complex.inv_eq_conj h
    have hz' : z = -(r + r⁻¹) := by
      field_simp
      linear_combination hroot
    rw [hz', hinv] at hz
    simp at hz
  · refine ⟨r⁻¹, hroot', ?_⟩
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ h

/-- The partial fraction decomposition of the integrand on the unit circle. -/
lemma partial_fraction {m w : ℂ} (hm : m ≠ 0) (hw : w ≠ 0) (h1 : w + m ≠ 0) (h2 : w + m⁻¹ ≠ 0) :
    (w * w - 1) ^ 2 / (w ^ 2 * ((w + m) * (w + m⁻¹))) =
      1 + (w ^ 2)⁻¹ - (m + m⁻¹) * w⁻¹ + (m⁻¹ - m) * (w + m)⁻¹ + (m - m⁻¹) * (w + m⁻¹)⁻¹ := by
  have h3 : w * m + 1 ≠ 0 := by
    intro h
    apply h2
    field_simp
    linear_combination h
  field_simp
  ring

/-- The contour integral over the unit circle of the integrand. -/
lemma circleIntegral_rational {m : ℂ} (hm : m ≠ 0) (hm1 : ‖m‖ < 1) :
    (∮ w in C(0, 1), (w * w - 1) ^ 2 / (w ^ 2 * ((w + m) * (w + m⁻¹)))) = -(4 * π * I * m) := by
  have hinv : 1 < ‖m⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hm)).2 hm1
  have hne : ∀ w : ℂ, w ∈ Metric.sphere (0 : ℂ) 1 → w ≠ 0 ∧ w + m ≠ 0 ∧ w + m⁻¹ ≠ 0 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp at hw
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw
      exact absurd hw hm1.ne
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw
      exact absurd hw hinv.ne'
  have c1 : ContinuousOn (fun _ : ℂ => (1 : ℂ)) (Metric.sphere 0 1) := continuousOn_const
  have c2 : ContinuousOn (fun w : ℂ => (w ^ 2)⁻¹) (Metric.sphere 0 1) :=
    (continuousOn_id.pow 2).inv₀ fun w hw => pow_ne_zero 2 (hne w hw).1
  have c3 : ContinuousOn (fun w : ℂ => w⁻¹) (Metric.sphere 0 1) :=
    continuousOn_id.inv₀ fun w hw => (hne w hw).1
  have c4 : ContinuousOn (fun w : ℂ => (w + m)⁻¹) (Metric.sphere 0 1) :=
    (continuousOn_id.add continuousOn_const).inv₀ fun w hw => (hne w hw).2.1
  have c5 : ContinuousOn (fun w : ℂ => (w + m⁻¹)⁻¹) (Metric.sphere 0 1) :=
    (continuousOn_id.add continuousOn_const).inv₀ fun w hw => (hne w hw).2.2
  have i1 := c1.circleIntegrable (c := (0 : ℂ)) zero_le_one
  have i2 := c2.circleIntegrable (c := (0 : ℂ)) zero_le_one
  have i3 := (c3.const_smul (m + m⁻¹)).circleIntegrable (c := (0 : ℂ)) zero_le_one
  have i4 := (c4.const_smul (m⁻¹ - m)).circleIntegrable (c := (0 : ℂ)) zero_le_one
  have i5 := (c5.const_smul (m - m⁻¹)).circleIntegrable (c := (0 : ℂ)) zero_le_one
  simp only [Pi.smul_def, smul_eq_mul] at i3 i4 i5
  have v1 : (∮ _ in C(0, 1), (1 : ℂ)) = 0 := by
    have := circleIntegral.integral_sub_zpow_of_ne (n := 0) (by decide) (0 : ℂ) 0 1
    simpa using this
  have v2 : (∮ w in C(0, 1), (w ^ 2)⁻¹) = 0 := by
    have := circleIntegral.integral_sub_zpow_of_ne (n := -2) (by decide) (0 : ℂ) 0 1
    simpa [zpow_neg] using this
  have v3 : (∮ w in C(0, 1), w⁻¹) = 2 * π * I := by
    have := circleIntegral.integral_sub_center_inv (0 : ℂ) (one_ne_zero (α := ℝ))
    simpa using this
  have v4 : (∮ w in C(0, 1), (w + m)⁻¹) = 2 * π * I := by
    have := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := -m) (R := 1) (by simpa using hm1)
    simpa using this
  have v5 : (∮ w in C(0, 1), (w + m⁻¹)⁻¹) = 0 := by
    have hd : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ (fun w : ℂ => (w + m⁻¹)⁻¹) w := by
      intro w hw
      refine (differentiableAt_id.add_const _).inv ?_
      intro h
      rw [mem_closedBall_zero_iff] at hw
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw
      exact absurd hinv (not_lt.2 hw)
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt) fun w hw => hd w ?_
    exact Metric.ball_subset_closedBall hw.1
  have i12 : CircleIntegrable (fun w : ℂ => 1 + (w ^ 2)⁻¹) 0 1 := i1.add i2
  have i123 : CircleIntegrable (fun w : ℂ => 1 + (w ^ 2)⁻¹ - (m + m⁻¹) * w⁻¹) 0 1 := i12.sub i3
  have i1234 : CircleIntegrable (fun w : ℂ => 1 + (w ^ 2)⁻¹ - (m + m⁻¹) * w⁻¹ + (m⁻¹ - m) * (w + m)⁻¹) 0 1 :=
    i123.add i4
  rw [circleIntegral.integral_congr zero_le_one (g := fun w => 1 + (w ^ 2)⁻¹ - (m + m⁻¹) * w⁻¹ +
      (m⁻¹ - m) * (w + m)⁻¹ + (m - m⁻¹) * (w + m⁻¹)⁻¹)
      fun w hw => partial_fraction hm (hne w hw).1 (hne w hw).2.1 (hne w hw).2.2,
    circleIntegral.integral_add i1234 i5, circleIntegral.integral_add i123 i4,
    circleIntegral.integral_sub i12 i3, circleIntegral.integral_add i1 i2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    v1, v2, v3, v4, v5]
  ring

/-- The semicircle integral of `(s - z)⁻¹` after the substitution `s = 2 cos θ`. -/
lemma scStieltjes_eq_angle {z : ℂ} (hz : z.im ≠ 0) :
    scStieltjes z = ∫ θ in (0 : ℝ)..π,
      ((2 / π * Real.sin θ ^ 2 : ℝ) : ℂ) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ := by
  have hsub : ∀ s : ℝ, (s : ℂ) - z ≠ 0 := fun s h => hz <| by
    simpa using congrArg Complex.im h
  set F : ℝ → ℂ := fun s => ((Real.sqrt (4 - s ^ 2) / (2 * π) : ℝ) : ℂ) * ((s : ℂ) - z)⁻¹ with hF
  have hFc : Continuous F := by
    refine Continuous.mul ?_ ?_
    · fun_prop
    · exact (continuous_ofReal.sub continuous_const).inv₀ hsub
  have h1 : scStieltjes z = ∫ s, F s := by
    rw [scStieltjes, semicircleLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [hF]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have h2 : (∫ s, F s) = ∫ s in (-2 : ℝ)..2, F s := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro s hs
    have : 4 - s ^ 2 ≤ 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h <;> nlinarith
    simp [hF, Real.sqrt_eq_zero'.2 this]
  have h3 : (∫ θ in π..0, (-(2 * Real.sin θ)) • (F ∘ fun θ => 2 * Real.cos θ) θ) =
      ∫ s in (2 * Real.cos π)..(2 * Real.cos 0), F s := by
    refine intervalIntegral.integral_deriv_smul_comp (f := fun θ => 2 * Real.cos θ)
      (f' := fun θ => -(2 * Real.sin θ)) (fun θ _ => ?_) (by fun_prop) hFc
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul 2
  have e1 : (2 * Real.cos π : ℝ) = -2 := by rw [Real.cos_pi]; ring
  have e2 : (2 * Real.cos 0 : ℝ) = 2 := by rw [Real.cos_zero]; ring
  rw [e1, e2] at h3
  rw [h1, h2, ← h3, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsq : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      linear_combination (-4 : ℝ) * Real.sin_sq_add_cos_sq θ
    rw [this, Real.sqrt_sq (by positivity)]
  simp only [Function.comp, hF, hsq, Complex.real_smul]
  push_cast
  field_simp

/-- `scStieltjes z` is the root of `m² + z m + 1 = 0` inside the unit disc, for `Im z > 0`. -/
lemma scStieltjes_eq_small_root {z m : ℂ} (hz : 0 < z.im) (hroot : m * m + z * m + 1 = 0) (hm1 : ‖m‖ < 1) :
    scStieltjes z = m := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hroot
  have hz' : z = -(m + m⁻¹) := by
    field_simp
    linear_combination hroot
  set k : ℝ → ℂ := fun θ => ((Real.sin θ ^ 2 : ℝ) : ℂ) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ with hk
  have hsub : ∀ s : ℝ, (s : ℂ) - z ≠ 0 := fun s h => hz.ne' <| by
    simpa using congrArg Complex.im h
  have hkc : Continuous k := by
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun θ => hsub _)
  have hhalf : (∫ θ in π..(2 * π), k θ) = ∫ θ in (0 : ℝ)..π, k θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := π) (b := 2 * π) k (2 * π)
    rw [sub_self, show 2 * π - π = π by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hk]
    rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  have hfull : (∫ θ in (0 : ℝ)..(2 * π), k θ) = 2 * ∫ θ in (0 : ℝ)..π, k θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hkc.intervalIntegrable _ _)
      (hkc.intervalIntegrable _ _), hhalf, two_mul]
  have hcirc : (∫ θ in (0 : ℝ)..(2 * π), k θ) =
      (-1 / (4 * I)) * ∮ w in C(0, 1), (w * w - 1) ^ 2 / (w ^ 2 * ((w + m) * (w + m⁻¹))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul]
    set w : ℂ := circleMap 0 1 θ with hw
    have hwe : w = Complex.exp (θ * I) := by simp [hw, circleMap]
    have hw1 : ‖w‖ = 1 := by rw [hwe, Complex.norm_exp_ofReal_mul_I]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hw1
      simp at hw1
    have hwinv : Complex.exp (-(θ : ℂ) * I) = w⁻¹ := by
      rw [hwe, ← Complex.exp_neg, neg_mul]
    have hcos : ((2 * Real.cos θ : ℝ) : ℂ) = w + w⁻¹ := by
      rw [ofReal_mul, ofReal_cos, Complex.cos, hwinv, ← hwe]
      push_cast
      ring
    have hsin : ((Real.sin θ ^ 2 : ℝ) : ℂ) = -(w - w⁻¹) ^ 2 / 4 := by
      rw [ofReal_pow, ofReal_sin, Complex.sin, hwinv, ← hwe]
      linear_combination ((w⁻¹ - w) ^ 2 / 4) * Complex.I_sq
    have hden : w + w⁻¹ - z = (w + m) * (w + m⁻¹) / w := by
      rw [hz']
      field_simp
      ring
    have h1 : w + m ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw1
      exact hm1.ne hw1
    have h2 : w + m⁻¹ ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_inv, inv_eq_one] at hw1
      exact hm1.ne hw1
    have h3 : w * m + 1 ≠ 0 := by
      intro h
      apply h2
      field_simp
      linear_combination h
    simp only [hk]
    rw [hsin, hcos, hden]
    field_simp
  rw [scStieltjes_eq_angle hz.ne']
  have hsplit : (∫ θ in (0 : ℝ)..π, ((2 / π * Real.sin θ ^ 2 : ℝ) : ℂ) * (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹) =
      ((2 / π : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..π, k θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hk, ofReal_mul]
    ring
  rw [hsplit]
  have hval : 2 * (∫ θ in (0 : ℝ)..π, k θ) = π * m := by
    rw [← hfull, hcirc, circleIntegral_rational hm hm1]
    field_simp
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ofReal_div, ofReal_ofNat, div_mul_eq_mul_div, hval, mul_div_cancel_left₀ _ hpi]

/-- **The semicircle equation.** For `Im z > 0` the Stieltjes transform `m = scStieltjes z` of the semicircle law satisfies
`m² + z m + 1 = 0` and `‖m‖ < 1`. -/
theorem scStieltjes_equation {z : ℂ} (hz : 0 < z.im) :
    scStieltjes z * scStieltjes z + z * scStieltjes z + 1 = 0 ∧ ‖scStieltjes z‖ < 1 := by
  obtain ⟨m, hroot, hm1⟩ := exists_small_root hz
  rw [scStieltjes_eq_small_root hz hroot hm1]
  exact ⟨hroot, hm1⟩

/-- The Stieltjes transform of the semicircle law commutes with conjugation. -/
theorem scStieltjes_conj (z : ℂ) : scStieltjes (conj z) = conj (scStieltjes z) := by
  unfold scStieltjes
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp [map_inv₀]

/-- Each value of `msc` read by the statement is a root of the semicircle equation on the correct side. -/
lemma param_root {E η : ℝ} (hE : |E| < 2) (hη : 0 ≤ η) (up : Bool) (z m : ℂ)
    (hz : z = ⟨E, if up then η else -η⟩)
    (hm : m = if 0 < η then scStieltjes z else if up then mscBoundary E else conj (mscBoundary E)) :
    m * m + z * m + 1 = 0 ∧ 0 ≤ z.im * m.im ∧ m.im ≠ 0 ∧ (if up then 0 < m.im else m.im < 0) := by
  suffices h : m * m + z * m + 1 = 0 ∧ (if up then 0 < m.im else m.im < 0) by
    refine ⟨h.1, ?_, ?_, h.2⟩
    · rw [hz]
      cases up
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hη) (le_of_lt h.2)
      · exact mul_nonneg hη (le_of_lt h.2)
    · cases up
      · exact ne_of_lt h.2
      · exact ne_of_gt h.2
  have upper : 0 < η → ∀ w : ℂ, w = ⟨E, η⟩ →
      scStieltjes w * scStieltjes w + w * scStieltjes w + 1 = 0 ∧ 0 < (scStieltjes w).im := by
    intro hη' w hw
    have hwim : 0 < w.im := by rw [hw]; exact hη'
    obtain ⟨heq, hlt⟩ := scStieltjes_equation hwim
    refine ⟨heq, ?_⟩
    set r := scStieltjes w
    have hr : r ≠ 0 := by
      intro h
      rw [h] at heq
      simp at heq
    have hw' : w = -(r + r⁻¹) := by
      field_simp
      linear_combination heq
    have him : w.im = r.im * ((normSq r)⁻¹ - 1) := by
      rw [hw', neg_im, add_im, inv_im]
      ring
    have hN : 0 < normSq r := normSq_pos.2 hr
    have hN1 : normSq r < 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
    have hpos : 0 < (normSq r)⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hN).2 hN1)
    rw [him] at hwim
    exact pos_of_mul_pos_left hwim hpos.le
  by_cases hη' : 0 < η
  · rw [ite_eq_left hη'] at hm
    cases up
    · have hz' : z = conj (⟨E, η⟩ : ℂ) := by
        rw [hz]
        exact Complex.ext rfl rfl
      obtain ⟨heq, him⟩ := upper hη' _ rfl
      rw [hm, hz', scStieltjes_conj]
      refine ⟨?_, ?_⟩
      · have := congrArg conj heq
        simpa only [map_add, map_mul, map_one, map_zero] using this
      · simpa using him
    · have := upper hη' z (by rw [hz]; rfl)
      rw [hm]
      exact ⟨this.1, this.2⟩
  · have hη0 : η = 0 := le_antisymm (not_lt.1 hη') hη
    rw [ite_eq_right hη'] at hm
    have hE2 : 0 < 4 - E ^ 2 := by
      rw [abs_lt] at hE
      nlinarith
    set s := Real.sqrt (4 - E ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hE2
    have hs2 : (s : ℂ) ^ 2 = 4 - (E : ℂ) ^ 2 := by
      have : s ^ 2 = 4 - E ^ 2 := Real.sq_sqrt hE2.le
      exact_mod_cast this
    have hroot : mscBoundary E * mscBoundary E + (E : ℂ) * mscBoundary E + 1 = 0 := by
      rw [mscBoundary, ← hs]
      linear_combination (-1 / 4 : ℂ) * hs2 + ((s : ℂ) ^ 2 / 4) * I_sq
    have him : (mscBoundary E).im = s / 2 := by
      rw [mscBoundary, ← hs]
      simp
      ring
    have hzE : z = (E : ℂ) := by
      rw [hz, hη0]
      refine Complex.ext rfl ?_
      cases up <;> simp
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [hm, hzE]
      refine ⟨?_, ?_⟩
      · have := congrArg conj hroot
        simpa only [map_add, map_mul, map_one, map_zero, conj_ofReal] using this
      · rw [conj_im, him]
        linarith
    · simp only [↓reduceIte] at hm ⊢
      rw [hm, hzE, him]
      exact ⟨hroot, by positivity⟩

/-- The bounds which follow from the semicircle equation: `|m| ≤ 1`, `|m|⁻² = 1 + |Im z|/|Im m|` and a lower bound for `|Im m|`. -/
lemma root_bounds {z m : ℂ} {A : ℝ} (hroot : m * m + z * m + 1 = 0) (hre : |z.re| ≤ A) (hA : A < 2) (him1 : |z.im| ≤ 1)
    (hsign : 0 ≤ z.im * m.im) (hm0 : m.im ≠ 0) :
    ‖m‖ ≤ 1 ∧ (‖m‖ ^ 2)⁻¹ = 1 + |z.im| / |m.im| ∧ (4 - A ^ 2) / 64 ≤ m.im ^ 2 := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hm0 rfl
  have hz : z = -(m + m⁻¹) := by
    field_simp
    linear_combination hroot
  have hN : 0 < normSq m := normSq_pos.2 hm
  have hzim : z.im = m.im * ((normSq m)⁻¹ - 1) := by
    rw [hz, neg_im, add_im, inv_im]
    ring
  have hzre : z.re = -(m.re * (1 + (normSq m)⁻¹)) := by
    rw [hz, neg_re, add_re, inv_re]
    ring
  have hy : 0 < |m.im| := abs_pos.2 hm0
  have hk : 0 ≤ (normSq m)⁻¹ - 1 := by
    have h : 0 ≤ m.im ^ 2 * ((normSq m)⁻¹ - 1) := by
      rw [hzim] at hsign
      linear_combination hsign
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have habs : |z.im| = |m.im| * ((normSq m)⁻¹ - 1) := by
    rw [hzim, abs_mul, abs_of_nonneg hk]
  have hN1 : normSq m ≤ 1 := (one_le_inv₀ hN).1 (sub_nonneg.1 hk)
  have hnorm : ‖m‖ ^ 2 = normSq m := (normSq_eq_norm_sq m).symm
  have hm1 : ‖m‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rwa [hnorm]
  refine ⟨hm1, ?_, ?_⟩
  · rw [hnorm, habs, mul_div_cancel_left₀ _ hy.ne']
    ring
  have hz3 : ‖z‖ ≤ 3 := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    linarith
  have hlow : 1 / 4 ≤ ‖m‖ := by
    have h1 : m * (m + z) = -1 := by linear_combination hroot
    have h2 : ‖m‖ * ‖m + z‖ = 1 := by rw [← norm_mul, h1, norm_neg, norm_one]
    have h3 : ‖m + z‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg m)
    linarith
  have hNlow : 1 / 16 ≤ normSq m := by
    rw [← hnorm]
    nlinarith
  set N := normSq m with hNdef
  have hx : m.re * (N + 1) = -(z.re * N) := by
    rw [hzre]
    field_simp
  have hsum : N = m.re ^ 2 + m.im ^ 2 := by
    rw [hNdef, normSq_apply]
    ring
  have hre2 : z.re ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 hre).1 (abs_le.1 hre).2
  have hx2 : m.re ^ 2 ≤ A ^ 2 * N / 4 := by
    have h1 : m.re ^ 2 * (N + 1) ^ 2 = z.re ^ 2 * N ^ 2 := by
      rw [← mul_pow, hx]
      ring
    have h2 : m.re ^ 2 * (N + 1) ^ 2 ≤ (A ^ 2 * N / 4) * (N + 1) ^ 2 := by
      rw [h1]
      have h3 : z.re ^ 2 * N ^ 2 ≤ A ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_right hre2 (sq_nonneg _)
      have h4 : 0 ≤ A ^ 2 * N * (N - 1) ^ 2 := by positivity
      linear_combination h3 + (1 / 4 : ℝ) * h4
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have h4A : 0 ≤ 4 - A ^ 2 := by nlinarith
  have h5 : (1 / 16) * (4 - A ^ 2) ≤ N * (4 - A ^ 2) := mul_le_mul_of_nonneg_right hNlow h4A
  linear_combination (1 / 4 : ℝ) * h5 + hx2 + hsum

end QD.Lib.Semicircle
