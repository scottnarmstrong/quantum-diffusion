module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Persistence, Step 2: integration with damping (deterministic part)

Proposition 8.11. A normalization `Ξ > 0` whose logarithm grows at least at a continuous rate
`r ≥ 0` (`∫_{t₁}^{t₂} r ≤ log Ξ(t₂) - log Ξ(t₁)`, the integrated form of (8.25)) satisfies `∫_a^b Ξ r ≤ Ξ(b) - Ξ(a)`: this is
the identity `∫ (Ξ_s/Ξ_{s'}) (log Ξ)' ds = 1 - Ξ_{s₁}/Ξ_{s'}` of the paper, as an inequality, for a normalization that is only
known to grow at least at the rate. Hence an unnormalized test `X = ΞY` with `X(b) = X(a) + ∫_a^b D + m` and drift
`D ≤ Ξ (c r + e)` satisfies `X(b) ≤ X(a) + c (Ξ(b) - Ξ(a)) + Ξ(b) ∫_a^b e₊ + m`.
-/

public section

open MeasureTheory Set intervalIntegral

namespace QD.Persist

/-- A normalization growing at least at a nonnegative rate is monotone. -/
lemma monotoneOn_of_rate {Ξ r : ℝ → ℝ} {a b : ℝ} (hr0 : ∀ t ∈ Icc a b, 0 ≤ r t)
    (hΞ : ∀ t ∈ Icc a b, 0 < Ξ t)
    (hrate : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) :
    MonotoneOn Ξ (Icc a b) := by
  intro t₁ h₁ t₂ h₂ h12
  have h0 : 0 ≤ ∫ t in t₁..t₂, r t :=
    intervalIntegral.integral_nonneg h12 fun t ht => hr0 t ⟨h₁.1.trans ht.1, ht.2.trans h₂.2⟩
  have := (h0.trans (hrate t₁ t₂ h₁.1 h12 h₂.2))
  have hl : Real.log (Ξ t₁) ≤ Real.log (Ξ t₂) := by linarith
  exact (Real.log_le_log_iff (hΞ t₁ h₁) (hΞ t₂ h₂)).1 hl

/-- `∫_a^b Ξ r ≤ Ξ(b) - Ξ(a)` for a normalization growing at least at the continuous rate `r ≥ 0`. -/
lemma integral_mul_rate_le {Ξ r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr0 : ∀ t ∈ Icc a b, 0 ≤ r t)
    (hr : ContinuousOn r (Icc a b)) (hΞ : ∀ t ∈ Icc a b, 0 < Ξ t)
    (hrate : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) :
    IntervalIntegrable (fun t => Ξ t * r t) volume a b ∧ ∫ t in a..b, Ξ t * r t ≤ Ξ b - Ξ a := by
  have hmono := monotoneOn_of_rate hr0 hΞ hrate
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hrI : IntervalIntegrable r volume a b := (hr.mono (by rw [huIcc])).intervalIntegrable
  have hΞI : IntervalIntegrable Ξ volume a b := (hmono.mono (by rw [huIcc])).intervalIntegrable
  have hprod : IntervalIntegrable (fun t => Ξ t * r t) volume a b :=
    hΞI.mul_continuousOn (hr.mono (by rw [huIcc]))
  refine ⟨hprod, ?_⟩
  -- the primitive `R` of the rate and the factor `exp R`
  set R : ℝ → ℝ := fun t => ∫ u in a..t, r u with hRdef
  have hRcont : ContinuousOn R (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hrI (left_mem_uIcc)
    rwa [huIcc] at this
  have hRderiv : ∀ t ∈ Ioo a b, HasDerivAt R (r t) t := by
    intro t ht
    have hint : IntervalIntegrable r volume a t :=
      hrI.mono_set (by rw [huIcc, uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)
    have hmeas : StronglyMeasurableAtFilter r (nhds t) volume :=
      (hr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hr t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hexpI : ∫ t in a..b, Real.exp (R t) * r t = Real.exp (R b) - Real.exp (R a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (Real.continuous_exp.comp_continuousOn hRcont)
      (fun t ht => ?_) ?_
    · exact (hRderiv t ht).exp
    · exact ((Real.continuous_exp.comp_continuousOn hRcont).mul hr).intervalIntegrable_of_Icc hab
  have hRa : R a = 0 := intervalIntegral.integral_same
  -- `log Ξ - R` is maximal at `b`
  have hF : ∀ t ∈ Icc a b, Real.log (Ξ t) - R t ≤ Real.log (Ξ b) - R b := by
    intro t ht
    have hsplit : R b = R t + ∫ u in t..b, r u := by
      simp only [hRdef]
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact hrI.mono_set (by rw [huIcc, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
      · exact hrI.mono_set (by rw [huIcc, uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)
    have := hrate t b ht.1 ht.2 le_rfl
    linarith
  set K : ℝ := Real.exp (Real.log (Ξ b) - R b) with hK
  have hbound : ∀ t ∈ Icc a b, Ξ t * r t ≤ K * (Real.exp (R t) * r t) := by
    intro t ht
    have hΞt : Ξ t = Real.exp (Real.log (Ξ t) - R t) * Real.exp (R t) := by
      rw [← Real.exp_add, sub_add_cancel, Real.exp_log (hΞ t ht)]
    rw [hΞt, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hF t ht))
      (mul_nonneg (Real.exp_pos _).le (hr0 t ht))
  have hle : ∫ t in a..b, Ξ t * r t ≤ ∫ t in a..b, K * (Real.exp (R t) * r t) := by
    refine intervalIntegral.integral_mono_on hab hprod ?_ hbound
    exact (((Real.continuous_exp.comp_continuousOn hRcont).mul hr).intervalIntegrable_of_Icc hab).const_mul K
  rw [intervalIntegral.integral_const_mul, hexpI, hRa, Real.exp_zero] at hle
  have hKb : K * Real.exp (R b) = Ξ b := by
    rw [hK, ← Real.exp_add, sub_add_cancel, Real.exp_log (hΞ b ⟨hab, le_rfl⟩)]
  have hKa : Ξ a ≤ K := by
    have h := hF a ⟨le_rfl, hab⟩
    rw [hRa, sub_zero] at h
    calc Ξ a = Real.exp (Real.log (Ξ a)) := (Real.exp_log (hΞ a ⟨le_rfl, hab⟩)).symm
      _ ≤ K := Real.exp_le_exp.2 h
  nlinarith [hKb, hKa]

/-- **Integration with damping.** If `X(b) = X(a) + ∫_a^b D + m`, with the drift `D ≤ Ξ (c r + e)` on `(a, b)` (`c ≥ 0`, `e`
integrable), and `Ξ` grows at least at the rate `r`, then `X(b) ≤ X(a) + c (Ξ(b) - Ξ(a)) + Ξ(b) ∫_a^b e₊ + m`. -/
lemma damped_le {Ξ r e D : ℝ → ℝ} {a b c X₀ X₁ m : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hr0 : ∀ t ∈ Icc a b, 0 ≤ r t)
    (hr : ContinuousOn r (Icc a b)) (hΞ : ∀ t ∈ Icc a b, 0 < Ξ t)
    (hrate : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁))
    (he : IntervalIntegrable e volume a b) (hD : IntervalIntegrable D volume a b)
    (hDle : ∀ t ∈ Ioo a b, D t ≤ Ξ t * (c * r t + e t)) (hX : X₁ = X₀ + (∫ t in a..b, D t) + m) :
    X₁ ≤ X₀ + c * (Ξ b - Ξ a) + Ξ b * (∫ t in a..b, max (e t) 0) + m := by
  obtain ⟨hprod, hint⟩ := integral_mul_rate_le hab hr0 hr hΞ hrate
  have hmono := monotoneOn_of_rate hr0 hΞ hrate
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hΞI : IntervalIntegrable Ξ volume a b := (hmono.mono (by rw [huIcc])).intervalIntegrable
  have hep : IntervalIntegrable (fun t => max (e t) 0) volume a b := ⟨he.1.pos_part, he.2.pos_part⟩
  -- `Ξ e₊` is integrable: `Ξ` is bounded by `Ξ(b)`
  have hΞe : IntervalIntegrable (fun t => Ξ t * max (e t) 0) volume a b := by
    have hm : AEStronglyMeasurable (fun t => Ξ t * max (e t) 0) (volume.restrict (uIoc a b)) :=
      hΞI.def'.aestronglyMeasurable.mul hep.def'.aestronglyMeasurable
    refine (intervalIntegrable_iff.2 ?_)
    refine Integrable.mono' (hep.def'.const_mul (Ξ b)) hm ?_
    rw [uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hΞt := hΞ t ⟨ht.1.le, ht.2⟩
    have hle := hmono ⟨ht.1.le, ht.2⟩ ⟨hab, le_rfl⟩ ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΞt.le (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_right hle (le_max_right _ _)
  have hstep : ∫ t in a..b, D t ≤ ∫ t in a..b, (c * (Ξ t * r t) + Ξ t * max (e t) 0) := by
    refine intervalIntegral.integral_mono_ae_restrict hab hD ((hprod.const_mul c).add hΞe) ?_
    have hIoo : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := Measure.ae_ne volume a
      have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := Measure.ae_ne volume b
      filter_upwards [h1, h2] with t ht1 ht2 ht
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht1), lt_of_le_of_ne ht.2 ht2⟩
    filter_upwards [hIoo] with t ht
    have hΞt := hΞ t (Ioo_subset_Icc_self ht)
    calc D t ≤ Ξ t * (c * r t + e t) := hDle t ht
      _ ≤ Ξ t * (c * r t + max (e t) 0) := by
          exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (e t) 0]) hΞt.le
      _ = c * (Ξ t * r t) + Ξ t * max (e t) 0 := by ring
  rw [intervalIntegral.integral_add (hprod.const_mul c) hΞe, intervalIntegral.integral_const_mul] at hstep
  have hΞe_le : ∫ t in a..b, Ξ t * max (e t) 0 ≤ Ξ b * ∫ t in a..b, max (e t) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hΞe (hep.const_mul _) fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (hmono ht ⟨hab, le_rfl⟩ ht.2) (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left hint hc
  linarith

end QD.Persist
