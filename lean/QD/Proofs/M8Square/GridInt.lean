module

public import QD.Proofs.M8Square.StretchGood

/-!
# Lemma 13.10, item (8): the integrated stretch constants

Source: ("Using `∫_{h ≥ n_obs} h ds ≤ 2/n_obs`"). Deterministic. The sum of the stretch integrals from
the start `i₀` is the integral from `a_{i₀}` (`sum_ite_timeIntegral`); the drift `a(s) = C_f·128C_k²R⁶h(s)n_b²` integrates
to at most `256 C_f C_k² R⁶ n_b² / n` from a time where `h ≥ n` (`timeIntegral_stretchDrift_le`); the rate
`β(s) = (1 + 5C_f)β₀h(s)²` integrates to at most `(1 + 5C_f)β₀(2 log ℓ + 1)` over `[s_a, s_b]` with `1 + η - s_a ≤ 2`,
`ℓ^{-2} ≤ 1 + η - s_b` (`timeIntegral_stretchRate_le`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace QD.M8Square

/-- **The stretch integrals from `i₀` add up** to the integral from `a_{i₀}`. -/
lemma sum_ite_timeIntegral {f : ℝ≥0 → ℝ} {a : ℕ → ℝ≥0} {i₀ K : ℕ} (hK : i₀ ≤ K)
    (hint : ∀ i, IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume (a i) (a (i + 1))) :
    ∑ i ∈ range K, (if i₀ ≤ i then timeIntegral f (a i) (a (i + 1)) else 0) = timeIntegral f (a i₀) (a K) := by
  have hII : ∀ m, i₀ ≤ m → IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume (a i₀) (a m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact IntervalIntegrable.refl
    | succ m _ ihm => exact ihm.trans (hint m)
  induction K, hK using Nat.le_induction with
  | base =>
    rw [sum_eq_zero fun i hi => by
      simp only [mem_range] at hi
      simp only [show ¬ i₀ ≤ i by omega, ↓reduceIte]]
    unfold timeIntegral
    rw [intervalIntegral.integral_same]
  | succ K hK ih =>
    rw [sum_range_succ, ih]
    simp only [hK, ↓reduceIte]
    unfold timeIntegral
    rw [intervalIntegral.integral_add_adjacent_intervals (hII K hK) (hint K)]

/-- `∫_{s_a}^{s_b} (1 - s + η)^{-1/2} ds ≤ 2(1 - s_a + η)^{1/2}`. -/
lemma integral_height_le {η sa sb : ℝ} (hb : sb < 1 + η) :
    ∫ s in sa..sb, (1 - s + η) ^ (-(1 / 2 : ℝ)) ≤ 2 * (1 - sa + η) ^ (1 / 2 : ℝ) := by
  have e : (fun s : ℝ => (1 - s + η) ^ (-(1 / 2 : ℝ))) = fun s => (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) ((1 + η) - s) := by
    funext s
    ring_nf
  rw [e, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (1 + η),
    integral_rpow (Or.inl (by norm_num))]
  have h1 : (0 : ℝ) ≤ (1 + η - sb) ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg (by linarith) _
  have e2 : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [e2] at h1 ⊢
  have e3 : 1 - sa + η = 1 + η - sa := by ring
  rw [e3]
  linarith

/-- `(1 - s_a + η)^{1/2} ≤ 1/n` where `h(s_a) ≥ n > 0`. -/
lemma sqrt_le_of_height {η sa n : ℝ} (hu : 0 < 1 - sa + η) (hn : 0 < n) (hh : n ≤ heightLength (1 - sa) η) :
    (1 - sa + η) ^ (1 / 2 : ℝ) ≤ 1 / n := by
  unfold heightLength at hh
  rw [Real.rpow_neg hu.le] at hh
  have hp : 0 < (1 - sa + η) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu _
  rw [le_div_iff₀ hn]
  rw [le_inv_comm₀ hn hp] at hh
  calc (1 - sa + η) ^ (1 / 2 : ℝ) * n ≤ (1 - sa + η) ^ (1 / 2 : ℝ) * ((1 - sa + η) ^ (1 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left ((le_inv_comm₀ hp hn).1 hh) hp.le
    _ = 1 := mul_inv_cancel₀ hp.ne'

lemma timeIntegral_congr_Icc {f : ℝ≥0 → ℝ} {g : ℝ → ℝ} {sa sb : ℝ≥0} (hab : sa ≤ sb)
    (h : ∀ s : ℝ, (sa : ℝ) ≤ s → s ≤ sb → f s.toNNReal = g s) :
    timeIntegral f sa sb = ∫ s in (sa : ℝ)..(sb : ℝ), g s := by
  unfold timeIntegral
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hab)] at hs
  exact h s hs.1 hs.2

/-- **The integrated drift from a time where `h ≥ n`.** -/
theorem timeIntegral_stretchDrift_le {Cf Ck R η nb n : ℝ} (hCf : 0 ≤ Cf) (hn : 0 < n) {sa sb : ℝ≥0} (hab : sa ≤ sb)
    (hb : (sb : ℝ) < 1 + η) (hh : n ≤ heightLength (1 - sa) η) :
    timeIntegral (stretchDrift Cf Ck R η nb) sa sb ≤ 256 * Cf * Ck ^ 2 * R ^ 6 * nb ^ 2 / n := by
  rw [timeIntegral_congr_Icc hab (g := fun s => Cf * (128 * Ck ^ 2 * R ^ 6 * nb ^ 2) * (1 - s + η) ^ (-(1 / 2 : ℝ)))
    fun s h1 _ => by
      unfold stretchDrift heightLength
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg sa).trans h1)]
      ring]
  rw [intervalIntegral.integral_const_mul]
  have hsab : (sa : ℝ) ≤ sb := NNReal.coe_le_coe.2 hab
  have hI := integral_height_le (sa := (sa : ℝ)) hb
  have hS := sqrt_le_of_height (by linarith) hn hh
  have hC : 0 ≤ Cf * (128 * Ck ^ 2 * R ^ 6 * nb ^ 2) := by positivity
  calc Cf * (128 * Ck ^ 2 * R ^ 6 * nb ^ 2) * ∫ s in (sa : ℝ)..(sb : ℝ), (1 - s + η) ^ (-(1 / 2 : ℝ))
      ≤ Cf * (128 * Ck ^ 2 * R ^ 6 * nb ^ 2) * (2 * (1 / n)) :=
        mul_le_mul_of_nonneg_left (hI.trans (by linarith)) hC
    _ = 256 * Cf * Ck ^ 2 * R ^ 6 * nb ^ 2 / n := by ring

/-- `h(s)² = (1 - s + η)^{-1}`. -/
lemma heightLength_sq {η s : ℝ} (hu : 0 < 1 - s + η) : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
  unfold heightLength
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  norm_num [Real.rpow_neg_one]

/-- **The integrated rate.** -/
theorem timeIntegral_stretchRate_le {Cf β₀ η ℓ : ℝ} (hCf : 0 ≤ Cf) (hβ : 0 ≤ β₀) (hℓ : 0 < ℓ) {sa sb : ℝ≥0}
    (hab : sa ≤ sb) (hua : 1 + η - sa ≤ 2) (hub : ℓ ^ (-2 : ℝ) ≤ 1 + η - sb) :
    timeIntegral (stretchRate Cf β₀ η) sa sb ≤ (1 + 5 * Cf) * β₀ * (2 * Real.log ℓ + 1) := by
  have hsab : (sa : ℝ) ≤ sb := NNReal.coe_le_coe.2 hab
  have hℓ2 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ _
  rw [timeIntegral_congr_Icc hab (g := fun s => (1 + 5 * Cf) * β₀ * ((1 + η) - s)⁻¹) fun s h1 h2 => by
      unfold stretchRate
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg sa).trans h1), heightLength_sq (by linarith)]
      ring_nf]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) (1 + η),
    integral_inv_of_pos (by linarith) (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq : (1 + η - sa) / (1 + η - sb) ≤ 2 * ℓ ^ (2 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have e : ℓ ^ (2 : ℝ) * ℓ ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hℓ]
      norm_num
    have h2 := mul_le_mul_of_nonneg_left hub (Real.rpow_pos_of_pos hℓ (2 : ℝ)).le
    nlinarith
  have hpos : 0 < (1 + η - sa) / (1 + η - sb) := div_pos (by linarith) (by linarith)
  calc Real.log ((1 + η - sa) / (1 + η - sb)) ≤ Real.log (2 * ℓ ^ (2 : ℝ)) := Real.log_le_log hpos hq
    _ = Real.log 2 + 2 * Real.log ℓ := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hℓ _).ne', Real.log_rpow hℓ]
    _ ≤ 2 * Real.log ℓ + 1 := by linarith [Real.log_two_lt_d9]

lemma continuousOn_height {η : ℝ} {sa sb : ℝ≥0} (ha : (sa : ℝ) < 1 + η) (hb : (sb : ℝ) < 1 + η) :
    ContinuousOn (fun s : ℝ => heightLength (1 - (s.toNNReal : ℝ)) η) (Set.uIcc (sa : ℝ) sb) := by
  unfold heightLength
  refine ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun x hx => Or.inl ?_
  have hx2 : x ≤ max (sa : ℝ) sb := hx.2
  have hm : max (sa : ℝ) sb < 1 + η := max_lt ha hb
  have hle : ((x.toNNReal : ℝ)) < 1 + η := by
    rw [Real.coe_toNNReal']
    exact max_lt (hx2.trans_lt hm) (by linarith [NNReal.coe_nonneg sa])
  linarith

lemma intervalIntegrable_stretchDrift (Cf Ck R η nb : ℝ) {sa sb : ℝ≥0} (ha : (sa : ℝ) < 1 + η) (hb : (sb : ℝ) < 1 + η) :
    IntervalIntegrable (fun s : ℝ => stretchDrift Cf Ck R η nb s.toNNReal) volume sa sb := by
  unfold stretchDrift
  exact (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_height ha hb)).mul
    continuousOn_const)).intervalIntegrable

lemma intervalIntegrable_stretchRate (Cf β₀ η : ℝ) {sa sb : ℝ≥0} (ha : (sa : ℝ) < 1 + η) (hb : (sb : ℝ) < 1 + η) :
    IntervalIntegrable (fun s : ℝ => stretchRate Cf β₀ η s.toNNReal) volume sa sb := by
  unfold stretchRate
  exact (continuousOn_const.mul ((continuousOn_height ha hb).pow 2)).intervalIntegrable

/-- **The sum of the stretch drifts from `i₀`** (the `hDs` of the grid). -/
theorem sum_stretchDrift_le {Cf Ck R η nb n : ℝ} (hCf : 0 ≤ Cf) (hn : 0 < n) {a : ℕ → ℝ≥0} (ha : Monotone a)
    {i₀ K : ℕ} (hK : i₀ ≤ K) (hb : ∀ i, (a i : ℝ) < 1 + η) (hh : i₀ < K → n ≤ heightLength (1 - a i₀) η) :
    ∑ i ∈ range K, (if i₀ ≤ i then timeIntegral (stretchDrift Cf Ck R η nb) (a i) (a (i + 1)) else 0) ≤
      256 * Cf * Ck ^ 2 * R ^ 6 * nb ^ 2 / n := by
  rw [sum_ite_timeIntegral hK fun i => intervalIntegrable_stretchDrift Cf Ck R η nb (hb i) (hb (i + 1))]
  rcases hK.lt_or_eq with h | h
  · exact timeIntegral_stretchDrift_le hCf hn (ha hK) (hb K) (hh h)
  · subst h
    unfold timeIntegral
    rw [intervalIntegral.integral_same]
    positivity

/-- **The sum of the stretch rates from `i₀`** (the `hβs` of the grid). -/
theorem sum_stretchRate_le {Cf β₀ η ℓ : ℝ} (hCf : 0 ≤ Cf) (hβ : 0 ≤ β₀) (hℓ : 0 < ℓ) {a : ℕ → ℝ≥0}
    (ha : Monotone a) {i₀ K : ℕ} (hK : i₀ ≤ K) (hb : ∀ i, (a i : ℝ) < 1 + η) (hua : 1 + η - a i₀ ≤ 2)
    (hub : ℓ ^ (-2 : ℝ) ≤ 1 + η - a K) :
    ∑ i ∈ range K, (if i₀ ≤ i then timeIntegral (stretchRate Cf β₀ η) (a i) (a (i + 1)) else 0) ≤
      (1 + 5 * Cf) * β₀ * (2 * Real.log ℓ + 1) := by
  rw [sum_ite_timeIntegral hK fun i => intervalIntegrable_stretchRate Cf β₀ η (hb i) (hb (i + 1))]
  exact timeIntegral_stretchRate_le hCf hβ hℓ (ha hK) hua hub

end QD.M8Square
