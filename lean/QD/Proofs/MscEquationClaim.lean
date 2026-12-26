module

public import QD.Statements.P1.MscEquationClaim
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proof of `QD.MscEquationClaim.Stmt` (`MscEquationClaim`)

For `Im z > 0` let `w` be the root of `w + w⁻¹ = z` in the unit disc. The substitution `s = 2 cos θ` turns the Stieltjes
transform into `-(2π)⁻¹ ∫₀^π 4 sin² θ (z - 2 cos θ)⁻¹ dθ`, and the mean value property of `ζ ↦ (1 - w ζ)⁻¹` on the unit
circle gives `scStieltjes z = -w`. The equation and the sign of the imaginary part follow from the properties of `w`. On the
boundary, `(m - b) (m + E + b) = -iη m` with `b = mscBoundary E`, and `‖m + E + b‖ ≥ Im b > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped Real

namespace QD.MscEquationClaim

/-- For `Im z > 0` the equation `w + w⁻¹ = z` has a root in the open unit disc. -/
theorem exists_add_inv_eq {z : ℂ} (hz : 0 < z.im) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ w + w⁻¹ = z := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) two_pos
  have hmul : (z - r) / 2 * ((z + r) / 2) = 1 := by linear_combination (-1 / 4 : ℂ) * hr
  have key : ∀ a b : ℂ, a * b = 1 → a + b = z → ‖a‖ < 1 → ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ w + w⁻¹ = z := by
    intro a b hab hsum ha
    exact ⟨a, left_ne_zero_of_mul_eq_one hab, ha, by rw [inv_eq_of_mul_eq_one_right hab, hsum]⟩
  have hsum : (z - r) / 2 + (z + r) / 2 = z := by ring
  rcases lt_or_ge ‖(z - r) / 2‖ 1 with h1 | h1
  · exact key _ _ hmul hsum h1
  rcases lt_or_ge ‖(z + r) / 2‖ 1 with h2 | h2
  · exact key _ _ (by rw [mul_comm, hmul]) (by rw [add_comm, hsum]) h2
  exfalso
  have hn : ‖(z - r) / 2‖ * ‖(z + r) / 2‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have h1' : ‖(z - r) / 2‖ = 1 := by nlinarith
  have hconj : (z + r) / 2 = (starRingEnd ℂ) ((z - r) / 2) := by
    rw [← inv_eq_of_mul_eq_one_right hmul, inv_eq_conj h1']
  have him : z.im = 0 := by
    rw [← hsum, hconj, add_conj, ofReal_im]
  exact hz.ne' him

/-- The mean value property on the unit circle, folded onto `[0, π]`. -/
theorem integral_inv_one_sub_mul_exp {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ in (0 : ℝ)..π, ((1 - w * exp (θ * I))⁻¹ + (1 - w * (exp (θ * I))⁻¹)⁻¹) = 2 * π := by
  set f : ℂ → ℂ := fun ζ => (1 - w * ζ)⁻¹ with hf
  have hne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 1 - w * ζ ≠ 0 := by
    intro ζ hζ h
    have h1 : ‖w * ζ‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul] at h1
    nlinarith [norm_nonneg w, norm_nonneg ζ]
  have hcont : Continuous fun θ : ℝ => f (exp (θ * I)) := by
    refine Continuous.inv₀ (by fun_prop) fun θ => hne _ ?_
    rw [norm_exp_ofReal_mul_I]
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 |(1 : ℝ)|) := by
    refine DifferentiableOn.diffContOnCl fun ζ hζ => ?_
    rw [abs_one, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hζ
    exact DifferentiableAt.differentiableWithinAt (DifferentiableAt.inv (by fun_prop) (hne ζ hζ))
  have hmean : ∫ θ in (0 : ℝ)..2 * π, f (exp (θ * I)) = 2 * π := by
    have h := hdiff.circleAverage
    have h0 : f 0 = 1 := by simp [hf]
    rw [Real.circleAverage_def, h0] at h
    simp only [circleMap_zero, ofReal_one, one_mul] at h
    rw [inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
    rw [h, real_smul, mul_one]
    push_cast
    rfl
  have hper : Function.Periodic (fun θ : ℝ => f (exp (θ * I))) (2 * π) := by
    intro θ
    have : exp (((θ + 2 * π : ℝ) : ℂ) * I) = exp (θ * I) := by
      push_cast
      rw [add_mul]
      exact exp_periodic _
    simp only [this]
  have hneg : ∫ θ in (0 : ℝ)..π, f ((exp (θ * I))⁻¹) = ∫ θ in (-π)..0, f (exp (θ * I)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) fun θ : ℝ => f (exp (θ * I))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [ofReal_neg, neg_mul, exp_neg]
  have hcont' : Continuous fun θ : ℝ => f ((exp (θ * I))⁻¹) := by
    refine Continuous.inv₀ ?_ fun θ => hne _ ?_
    · exact continuous_const.sub (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => exp_ne_zero _))
    · rw [norm_inv, norm_exp_ofReal_mul_I, inv_one]
  change ∫ θ in (0 : ℝ)..π, (f (exp (θ * I)) + f ((exp (θ * I))⁻¹)) = 2 * π
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _), hneg, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h, hmean]

/-- `∫₀^π 4 sin² θ (z - 2 cos θ)⁻¹ dθ = 2π w` for `z = w + w⁻¹` with `w` in the unit disc. -/
theorem integral_sin_sq_div {z w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (hwz : w + w⁻¹ = z) :
    ∫ θ in (0 : ℝ)..π, ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (z - (2 * Real.cos θ : ℝ))⁻¹ = 2 * π * w := by
  have hne : ∀ ζ : ℂ, ‖ζ‖ = 1 → 1 - w * ζ ≠ 0 := by
    intro ζ hζ h
    have h1 : ‖w * ζ‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, hζ, mul_one] at h1
    exact hw.ne h1
  have hζ1 : ∀ θ : ℝ, 1 - w * exp (θ * I) ≠ 0 := fun θ => hne _ (norm_exp_ofReal_mul_I θ)
  have hζ2 : ∀ θ : ℝ, 1 - w * (exp (θ * I))⁻¹ ≠ 0 := fun θ =>
    hne _ (by rw [norm_inv, norm_exp_ofReal_mul_I, inv_one])
  set P : ℝ → ℂ := fun θ => (1 - w * exp (θ * I))⁻¹ + (1 - w * (exp (θ * I))⁻¹)⁻¹ with hP
  have hPc : Continuous P := by
    refine (Continuous.inv₀ (by fun_prop) hζ1).add (Continuous.inv₀ ?_ hζ2)
    exact continuous_const.sub (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ => exp_ne_zero _))
  have hpt : ∀ θ : ℝ, ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (z - (2 * Real.cos θ : ℝ))⁻¹
      = ((2 * Real.cos θ : ℝ) : ℂ) + z - (1 - w ^ 2) / w * (P θ - 1) := by
    intro θ
    have h1 := hζ1 θ
    have h2 := hζ2 θ
    have h0 : exp (θ * I) ≠ 0 := exp_ne_zero _
    have hcos : ((2 * Real.cos θ : ℝ) : ℂ) = exp (θ * I) + (exp (θ * I))⁻¹ := by
      push_cast
      rw [two_cos, neg_mul, exp_neg]
    have hsin : ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 4 - (exp (θ * I) + (exp (θ * I))⁻¹) ^ 2 := by
      rw [← hcos, Real.sin_sq]
      push_cast
      ring
    simp only [hP]
    rw [hsin, hcos, ← hwz]
    generalize exp (θ * I) = ζ at h0 h1 h2 ⊢
    have h3 : ζ - w ≠ 0 := by
      intro h
      apply h2
      rw [← sub_eq_zero.mp h, mul_inv_cancel₀ h0, sub_self]
    have h4 : w + w⁻¹ - (ζ + ζ⁻¹) ≠ 0 := by
      have e : w + w⁻¹ - (ζ + ζ⁻¹) = (1 - w * ζ) * (1 - w * ζ⁻¹) / w := by
        field_simp
        ring
      rw [e]
      exact div_ne_zero (mul_ne_zero h1 h2) hw0
    have e2 : 1 - w * ζ⁻¹ = (ζ - w) / ζ := by field_simp
    have e4 : w + w⁻¹ - (ζ + ζ⁻¹) = (1 - w * ζ) * (ζ - w) / (w * ζ) := by
      field_simp
      ring
    have h5 : 1 - ζ * w ≠ 0 := by rwa [mul_comm]
    rw [e2, e4, inv_div, inv_div]
    field_simp
    ring
  rw [intervalIntegral.integral_congr fun θ _ => hpt θ]
  have hc : Continuous fun θ : ℝ => ((2 * Real.cos θ : ℝ) : ℂ) := by fun_prop
  have hcos : ∫ θ in (0 : ℝ)..π, ((2 * Real.cos θ : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_cos]
    simp
  have hPi : ∫ θ in (0 : ℝ)..π, (P θ - 1) = π := by
    rw [intervalIntegral.integral_sub (hPc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [hP]
    rw [integral_inv_one_sub_mul_exp hw, intervalIntegral.integral_const, sub_zero, real_smul]
    ring
  have hQc : Continuous fun θ : ℝ => (1 - w ^ 2) / w * (P θ - 1) := continuous_const.mul (hPc.sub continuous_const)
  have hsc : Continuous fun θ : ℝ => ((2 * Real.cos θ : ℝ) : ℂ) + z := hc.add continuous_const
  rw [intervalIntegral.integral_sub (hsc.intervalIntegrable _ _) (hQc.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hcos, hPi, intervalIntegral.integral_const, sub_zero, real_smul, ← hwz]
  field_simp
  ring

/-- The Stieltjes transform of the semicircle law as an integral over `[-2, 2]`. -/
theorem scStieltjes_eq_intervalIntegral (z : ℂ) :
    scStieltjes z = ∫ s in (-2 : ℝ)..2, (Real.sqrt (4 - s ^ 2) / (2 * π)) • ((s : ℂ) - z)⁻¹ := by
  have h : scStieltjes z = ∫ s : ℝ, (Real.sqrt (4 - s ^ 2) / (2 * π)) • ((s : ℂ) - z)⁻¹ := by
    rw [scStieltjes, semicircleLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [ENNReal.toReal_ofReal (show 0 ≤ Real.sqrt (4 - s ^ 2) / (2 * π) by positivity)]
  rw [h, intervalIntegral.integral_of_le (by norm_num), setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro s hs
  have h4 : 4 - s ^ 2 ≤ 0 := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    rcases hs with hs | hs <;> nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos h4, zero_div, zero_smul]

/-- `m_sc(z) = -w` where `w` is the root of `w + w⁻¹ = z` in the unit disc. -/
theorem scStieltjes_eq_neg {z w : ℂ} (hz : z.im ≠ 0) (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (hwz : w + w⁻¹ = z) :
    scStieltjes z = -w := by
  set g : ℝ → ℂ := fun s => (Real.sqrt (4 - s ^ 2) / (2 * π)) • ((s : ℂ) - z)⁻¹ with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun s : ℝ => Real.sqrt (4 - s ^ 2) / (2 * π) := by fun_prop
    have h2 : Continuous fun s : ℝ => (s : ℂ) - z := by fun_prop
    refine h1.smul (h2.inv₀ fun s h => hz ?_)
    rw [← sub_eq_zero.mp h, ofReal_im]
  have hsub : ∫ θ in (0 : ℝ)..π, (-(2 * Real.sin θ)) • (g ∘ fun t => 2 * Real.cos t) θ
      = ∫ s in (2 * Real.cos 0)..(2 * Real.cos π), g s := by
    refine intervalIntegral.integral_deriv_smul_comp (fun θ _ => ?_) (by fun_prop) hgc
    simpa only [mul_neg] using (Real.hasDerivAt_cos θ).const_mul 2
  have hpt : Set.EqOn (fun θ => (-(2 * Real.sin θ)) • (g ∘ fun t => 2 * Real.cos t) θ)
      (fun θ => (2 * π : ℂ)⁻¹ * (((4 * Real.sin θ ^ 2 : ℝ) : ℂ) * (z - (2 * Real.cos θ : ℝ))⁻¹))
      (Set.uIcc 0 π) := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hsq : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
      rw [show 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 by rw [mul_pow, mul_pow, Real.sin_sq]; ring]
      exact Real.sqrt_sq (by positivity)
    have hinv : (((2 * Real.cos θ : ℝ) : ℂ) - z)⁻¹ = -(z - (2 * Real.cos θ : ℝ))⁻¹ := by
      rw [← inv_neg, neg_sub]
    simp only [hg, Function.comp_apply, hsq, hinv, real_smul]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, integral_sin_sq_div hw0 hw hwz,
    Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, intervalIntegral.integral_symm (-2 : ℝ) 2] at hsub
  rw [scStieltjes_eq_intervalIntegral]
  change ∫ s in (-2 : ℝ)..2, g s = -w
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hpi)] at hsub
  rw [hsub, neg_neg]

/-- The self-consistent equation of `m_sc`, the sign of its imaginary part, and `‖m_sc(z)‖ < 1`, for `Im z > 0`. -/
theorem scStieltjes_spec {z : ℂ} (hz : 0 < z.im) :
    scStieltjes z + (scStieltjes z)⁻¹ = -z ∧ 0 < (scStieltjes z).im ∧ ‖scStieltjes z‖ < 1 := by
  obtain ⟨w, hw0, hw, hwz⟩ := exists_add_inv_eq hz
  rw [scStieltjes_eq_neg hz.ne' hw0 hw hwz]
  refine ⟨by rw [inv_neg, ← neg_add, hwz], ?_, by rwa [norm_neg]⟩
  have hn0 : 0 < normSq w := normSq_pos.mpr hw0
  have hn1 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  have him : z.im * normSq w = w.im * (normSq w - 1) := by
    rw [← hwz, add_im, inv_im]
    field_simp
    ring
  rw [neg_im]
  by_contra h
  have : w.im * (normSq w - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith [mul_pos hz hn0]

/-- `m_sc(E + iη) → m_sc(E + i0)` as `η ↓ 0`, in the bulk. -/
theorem tendsto_scStieltjes {E : ℝ} (hE : -2 < E) (hE' : E < 2) :
    Tendsto (fun η : ℝ => scStieltjes ((E : ℂ) + (η : ℂ) * I)) (𝓝[>] 0) (𝓝 (mscBoundary E)) := by
  set r : ℝ := Real.sqrt (4 - E ^ 2) with hr
  have h4 : 0 < 4 - E ^ 2 := by nlinarith
  have hr0 : 0 < r := Real.sqrt_pos.mpr h4
  have hr2 : (r : ℂ) ^ 2 = 4 - (E : ℂ) ^ 2 := by
    have : r ^ 2 = 4 - E ^ 2 := Real.sq_sqrt h4.le
    exact_mod_cast this
  set b : ℂ := mscBoundary E with hb
  have hbim : b.im = r / 2 := by
    simp [hb, mscBoundary, ← hr]
    ring
  have hbeq : b ^ 2 + E * b + 1 = 0 := by
    rw [hb, mscBoundary, ← hr]
    linear_combination (I ^ 2 / 4) * hr2 + (1 - (E : ℂ) ^ 2 / 4) * I_sq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun η : ℝ => η / (r / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ => η / (r / 2)) (𝓝 0) (𝓝 (0 / (r / 2))) := tendsto_id.div_const _
    rw [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz : 0 < ((E : ℂ) + (η : ℂ) * I).im := by simpa using hη
  obtain ⟨heq, him, hnorm⟩ := scStieltjes_spec hz
  set m := scStieltjes ((E : ℂ) + (η : ℂ) * I) with hm
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at him
    simp at him
  have hmeq : m ^ 2 + ((E : ℂ) + (η : ℂ) * I) * m + 1 = 0 := by
    have h := congrArg (· * m) heq
    simp only [add_mul, inv_mul_cancel₀ hm0] at h
    linear_combination h
  have hprod : (m - b) * (m + E + b) = -((η : ℂ) * I * m) := by linear_combination hmeq - hbeq
  have hlow : r / 2 ≤ ‖m + E + b‖ := by
    refine le_trans ?_ (im_le_norm _)
    rw [add_im, add_im, ofReal_im, hbim]
    linarith
  have hn : ‖m - b‖ * ‖m + E + b‖ = η * ‖m‖ := by
    rw [← norm_mul, hprod, norm_neg, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.le]
  rw [le_div_iff₀ (half_pos hr0)]
  calc ‖m - b‖ * (r / 2) ≤ ‖m - b‖ * ‖m + E + b‖ := mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = η * ‖m‖ := hn
    _ ≤ η := mul_le_of_le_one_right hη.le hnorm.le

/-- Proof of the text claim `MscEquationClaim`. -/
theorem proof : QD.MscEquationClaim.Stmt := by
  refine ⟨fun z hz => ⟨(scStieltjes_spec hz).1, (scStieltjes_spec hz).2.1⟩, fun E hE hE' => ?_⟩
  have h4 : 0 < 4 - E ^ 2 := by nlinarith
  have hv : vStarReal E = Real.sqrt (4 - E ^ 2) / 2 := by
    simp [vStarReal, mscBoundary]
    ring
  refine ⟨tendsto_scStieltjes hE hE', ?_, hv, hv ▸ half_pos (Real.sqrt_pos.mpr h4)⟩
  have hre : (mscBoundary E).re = -(E / 2) := by simp [mscBoundary]
  have him : (mscBoundary E).im = Real.sqrt (4 - E ^ 2) / 2 := hv
  have hn : normSq (mscBoundary E) = 1 := by
    rw [normSq_apply, hre, him]
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt h4.le
  rw [norm_def, hn, Real.sqrt_one]

end QD.MscEquationClaim
