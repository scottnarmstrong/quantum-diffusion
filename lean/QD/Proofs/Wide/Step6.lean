module

public import QD.Proofs.Wide.Moments
public import QD.Proofs.Wide.Arith
public import QD.Lib.MomentCutoff

/-!
# Proposition 22.3, Step 6: the fourth moments

proof of Proposition 22.2. Cut `|x|⁴` at `A = 2r^ε` (`ε = β/4000`): the cut function is bounded and Lipschitz with
constant `4A⁴`, so its integrals differ by at most `4A⁴ d_BL`; the rest is the tail of `π_t` beyond `2r^ε` (Lemma 22.6, `≤ r^{-1}`)
and the tail of `Π_t`, at most `A^{-4} ∫ (1 + |x|)^8 dΠ_t`. With `d_BL ≤ K r^{-β/200}` the sum is at most `r^{-β/2000}`
for `r` large.
-/

@[expose] public section

open MeasureTheory

namespace QD.Wide

/-- The tail of the fourth moment through the eighth: `∫_{|x| > A} |x|⁴ ≤ A^{-4} ∫ (1 + |x|)^8`. -/
lemma setIntegral_pow_four_le_eight {ν : Measure R3} {A : ℝ} (hA : 0 < A)
    (hi : Integrable (fun x : R3 => (1 + ‖x‖) ^ 8) ν) :
    ∫ x in {x : R3 | A < ‖x‖}, ‖x‖ ^ 4 ∂ν ≤ (∫ x, (1 + ‖x‖) ^ 8 ∂ν) / A ^ 4 := by
  have hA4 : 0 < A ^ 4 := by positivity
  have hpt : ∀ x ∈ {x : R3 | A < ‖x‖}, ‖x‖ ^ 4 ≤ (1 + ‖x‖) ^ 8 / A ^ 4 := fun x hx => by
    have hx' : A < ‖x‖ := hx
    rw [le_div_iff₀ hA4]
    have h1 : A ^ 4 ≤ ‖x‖ ^ 4 := pow_le_pow_left₀ hA.le hx'.le 4
    have h2 : ‖x‖ ^ 4 * ‖x‖ ^ 4 ≤ (1 + ‖x‖) ^ 8 := by
      rw [← pow_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) 8
    nlinarith [pow_nonneg (norm_nonneg x) 4]
  have hs := measurableSet_norm_gt (E := R3) A
  have hi' : Integrable (fun x : R3 => (1 + ‖x‖) ^ 8 / A ^ 4) ν := hi.div_const _
  calc ∫ x in {x : R3 | A < ‖x‖}, ‖x‖ ^ 4 ∂ν ≤ ∫ x in {x : R3 | A < ‖x‖}, (1 + ‖x‖) ^ 8 / A ^ 4 ∂ν :=
        setIntegral_mono_on (Integrable.mono' hi'.integrableOn ((measurable_norm.pow_const 4).aestronglyMeasurable)
          ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx => by
            rw [Real.norm_of_nonneg (by positivity)]; exact hpt x hx))) hi'.integrableOn hs hpt
    _ ≤ ∫ x, (1 + ‖x‖) ^ 8 / A ^ 4 ∂ν :=
        setIntegral_le_integral hi' (Filter.Eventually.of_forall fun x => by positivity)
    _ = (∫ x, (1 + ‖x‖) ^ 8 ∂ν) / A ^ 4 := integral_div _ _

/-- **Step 6 on the event.** -/
theorem moment_event {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 10) {K B : ℝ} (hK : 0 ≤ K) :
    ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r → ∀ (ν₁ ν₂ : Measure R3), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      dBL ν₁ ν₂ ≤ K * r ^ (-(β / 200)) →
      IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ (4 : ℝ)) {x | 2 * r ^ (β / 4000) < ‖x‖} ν₁ →
      ∫ x in {x : R3 | 2 * r ^ (β / 4000) < ‖x‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂ν₁ ≤ r ^ (-(1 : ℝ)) →
      Integrable (fun x : R3 => (1 + ‖x‖) ^ 8) ν₂ → ∫ x, (1 + ‖x‖) ^ 8 ∂ν₂ ≤ B →
      Integrable (fun x : R3 => ‖x‖ ^ 4) ν₁ ∧ Integrable (fun x : R3 => ‖x‖ ^ 4) ν₂ ∧
      dBL ν₁ ν₂ + |∫ x, ‖x‖ ^ 4 ∂ν₁ - ∫ x, ‖x‖ ^ 4 ∂ν₂| ≤ r ^ (-(β / 2000)) := by
  obtain ⟨B', hB'⟩ : ∃ c, c = max B 0 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  set Kt := 65 * K + 1 + B' with hKt
  refine ⟨max 1 (max Kt 0 ^ (β / 2000)⁻¹), fun r hr ν₁ ν₂ hν₁ hν₂ hd htI htB hi hB => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = 2 * r ^ (β / 4000) := ⟨_, rfl⟩
  have hrε : 1 ≤ r ^ (β / 4000) := Real.one_le_rpow hr1 (by positivity)
  have hA1 : 1 ≤ A := by rw [hAd]; linarith
  have hA0 : 0 < A := by linarith
  rw [← hAd] at htI htB
  have hi₁ : Integrable (fun x : R3 => ‖x‖ ^ 4) ν₁ := QD.Lib.TailMoments.integrable_pow_four_of_tail htI
  have hi₂ : Integrable (fun x : R3 => ‖x‖ ^ 4) ν₂ :=
    hi.mono' ((measurable_norm.pow_const 4).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one_add_pow x (by norm_num))
  refine ⟨hi₁, hi₂, ?_⟩
  have hcut := QD.Lib.MomentCutoff.abs_integral_pow_four_sub_le hA1 hi₁ hi₂
  have ht₁ := (QD.Lib.TailMoments.setIntegral_pow_four_le_of_tail le_rfl htI).trans htB
  have ht₂ := setIntegral_pow_four_le_eight hA0 hi
  set c := β / 1000 with hc
  have hrc : 0 ≤ r ^ (-c) := by positivity
  -- each term is at most a constant times `r^{-β/1000}`
  have e1 : K * r ^ (-(β / 200)) ≤ K * r ^ (-c) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le hr1 (by rw [hc]; linarith)) hK
  have hA4 : A ^ 4 = 16 * r ^ (4 * (β / 4000)) := by
    rw [hAd, mul_pow, ← Real.rpow_natCast (r ^ (β / 4000)), ← Real.rpow_mul hr0.le]
    norm_num
    ring_nf
  have e2 : 4 * A ^ 4 * dBL ν₁ ν₂ ≤ 64 * K * r ^ (-c) := by
    have h0 : 0 ≤ 4 * A ^ 4 := by positivity
    calc 4 * A ^ 4 * dBL ν₁ ν₂ ≤ 4 * A ^ 4 * (K * r ^ (-(β / 200))) := mul_le_mul_of_nonneg_left hd h0
      _ = 64 * K * (r ^ (4 * (β / 4000)) * r ^ (-(β / 200))) := by rw [hA4]; ring
      _ = 64 * K * r ^ (4 * (β / 4000) + -(β / 200)) := by rw [Real.rpow_add hr0]
      _ ≤ 64 * K * r ^ (-c) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le hr1 (by rw [hc]; linarith))
          (by positivity)
  have e3 : r ^ (-(1 : ℝ)) ≤ r ^ (-c) := rpow_le_rpow_of_le hr1 (by rw [hc]; linarith)
  have e4 : (∫ x, (1 + ‖x‖) ^ 8 ∂ν₂) / A ^ 4 ≤ B' * r ^ (-c) := by
    rw [hA4, div_le_iff₀ (by positivity)]
    have h1 : r ^ (-c) * r ^ (4 * (β / 4000)) = 1 := by
      rw [← Real.rpow_add hr0, hc]; ring_nf; exact Real.rpow_zero r
    calc ∫ x, (1 + ‖x‖) ^ 8 ∂ν₂ ≤ B' := hB.trans (hB' ▸ le_max_left _ _)
      _ = B' * (r ^ (-c) * r ^ (4 * (β / 4000))) := by rw [h1, mul_one]
      _ ≤ B' * r ^ (-c) * (16 * r ^ (4 * (β / 4000))) := by
        have : 0 ≤ B' * r ^ (-c) * r ^ (4 * (β / 4000)) := by positivity
        nlinarith
  have htot : dBL ν₁ ν₂ + |∫ x, ‖x‖ ^ 4 ∂ν₁ - ∫ x, ‖x‖ ^ 4 ∂ν₂| ≤ Kt * r ^ (-c) := by
    rw [hKt]
    nlinarith
  refine htot.trans ?_
  have hKt' : Kt ≤ r ^ (c - β / 2000) := by
    have : c - β / 2000 = β / 2000 := by rw [hc]; ring
    rw [this]
    exact le_rpow_of_ge (by positivity) hr
  exact mul_rpow_neg_le hr0 hKt'

end QD.Wide
