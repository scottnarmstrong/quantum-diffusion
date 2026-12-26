module

public import QD.Lib.MomentDuhamel

/-!
# Lemma 13.8, Step 4: the numerics of the damping bound

"For one normalized error with entering value `u₀` and supremum `u_*` up to the time in question, the bound at that time, with
`b = ∫ h² ds` from the beginning of the interval, is `e^{-101b}u₀ + (1 - e^{-101b})/101 (10u_* + 1) + o(1)` ((13.21)).
… Starting below `1/4 + o(1)`, the supremum is less than `1/2`, even on an interval shortened by stopping. At the end of a full
doubling of `h̃` still in this range, `η_j ≤ 3τ` and `e^b = (4τ + η_j)/(τ + η_j) ≥ 7/4`. Thus the bound is less than `1/4` even
after the correction. The ratio `h̃/h` increases, so the estimate is never needed again once this range ends."

Deterministic facts only: the bound is a convex combination; the bound on an interval and at the end of a full doubling; the
range `h̃ ≤ 2h` is `η ≤ 3τ` and shrinks in time; `e^b` for `b = ∫ h²`.
-/

public section

namespace QD.M8Distances

open Real

/-- The damping bound `e^{-101b}u₀ + (1 - e^{-101b})/101 (10u_* + 1) + δ` is a convex combination plus `δ`. -/
lemma damp_le_max {u₀ ustar b δ : ℝ} (hb : 0 ≤ b) :
    exp (-(101 * b)) * u₀ + (1 - exp (-(101 * b))) / 101 * (10 * ustar + 1) + δ ≤
      max u₀ ((10 * ustar + 1) / 101) + δ := by
  have he0 : 0 ≤ exp (-(101 * b)) := (exp_pos _).le
  have he1 : exp (-(101 * b)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left u₀ ((10 * ustar + 1) / 101)) he0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right u₀ ((10 * ustar + 1) / 101)) (sub_nonneg.2 he1)
  have e : (1 - exp (-(101 * b))) / 101 * (10 * ustar + 1) =
      (1 - exp (-(101 * b))) * ((10 * ustar + 1) / 101) := by ring
  rw [e]
  linarith

/-- On an interval entered below `1/4 + κ`, with supremum at most one, the damping bound is at most `3/8` when `κ + δ ≤ 1/8`. -/
lemma damp_interval {u₀ ustar b δ κ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hu₀ : u₀ ≤ 1 / 4 + κ) (hus : ustar ≤ 1)
    (hκδ : κ + δ ≤ 1 / 8) :
    exp (-(101 * b)) * u₀ + (1 - exp (-(101 * b))) / 101 * (10 * ustar + 1) + δ ≤ 3 / 8 := by
  refine (damp_le_max hb).trans ?_
  have : max u₀ ((10 * ustar + 1) / 101) ≤ 1 / 4 + κ := by
    refine max_le hu₀ ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith

/-- `exp(-101b) ≤ 1/9` once `e^b ≥ 3/2` (in particular at the end of a full doubling, `e^b ≥ 7/4`). -/
lemma exp_neg_le_of_doubling {b : ℝ} (hb : 3 / 2 ≤ exp b) : exp (-(101 * b)) ≤ 1 / 9 := by
  have e : -(101 * b) = ((101 : ℕ) : ℝ) * (-b) := by push_cast; ring
  have h1 : exp (-b) ≤ 2 / 3 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos b) (by norm_num)]
    linarith
  have h0 : 0 ≤ exp (-b) := (exp_pos _).le
  rw [e, exp_nat_mul]
  calc exp (-b) ^ 101 ≤ (2 / 3 : ℝ) ^ 101 := pow_le_pow_left₀ h0 h1 _
    _ ≤ (2 / 3 : ℝ) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 1 / 9 := by norm_num

/-- Near the end of a full doubling (`e^b ≥ 3/2`), entered below `1/2` with supremum at most one, the damping bound is at most
`1/5` when `δ ≤ 1/100`. -/
lemma damp_doubling {u₀ ustar b δ : ℝ} (hb : 3 / 2 ≤ exp b) (hu0 : 0 ≤ u₀) (hu₀ : u₀ ≤ 1 / 2) (hus0 : 0 ≤ ustar)
    (hus : ustar ≤ 1) (hδ : δ ≤ 1 / 100) :
    exp (-(101 * b)) * u₀ + (1 - exp (-(101 * b))) / 101 * (10 * ustar + 1) + δ ≤ 1 / 5 := by
  have he := exp_neg_le_of_doubling hb
  have he0 : 0 ≤ exp (-(101 * b)) := (exp_pos _).le
  have h1 : exp (-(101 * b)) * u₀ ≤ 1 / 9 * (1 / 2) := mul_le_mul he hu₀ hu0 (by norm_num)
  have h2 : (1 - exp (-(101 * b))) / 101 * (10 * ustar + 1) ≤ 11 / 101 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]
    nlinarith
  linarith

/-! ### The range `h̃ ≤ 2h` and the damping time -/

/-- `h̃ ≤ 2h` is `η ≤ 3τ` (`τ = 1 - t > 0`, `η ≥ 0`). -/
lemma ratio_iff {t η : ℝ} (ht : 0 < 1 - t) (hη : 0 ≤ η) :
    heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η ↔ η ≤ 3 * (1 - t) := by
  have hb : 0 < 1 - t + η := by linarith
  have hb0 : 0 < 1 - t + 0 := by linarith
  have p0 := QD.Lib.Moment.heightLength_pos hb0
  have p1 := QD.Lib.Moment.heightLength_pos hb
  rw [← sq_le_sq₀ p0.le (by positivity), mul_pow, QD.Lib.Moment.heightLength_sq hb0,
    QD.Lib.Moment.heightLength_sq hb, add_zero, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ ht hb]
  constructor <;> intro h <;> linarith

/-- The range `h̃ ≤ 2h` shrinks in time: it holds at `t' ≤ t` if it holds at `t < 1`. -/
lemma ratio_of_le {t t' η : ℝ} (ht : 0 < 1 - t) (hη : 0 ≤ η) (htt : t' ≤ t)
    (h : heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) η) :
    heightLength (1 - t') 0 ≤ 2 * heightLength (1 - t') η := by
  have ht' : 0 < 1 - t' := by linarith
  rw [ratio_iff ht hη] at h
  rw [ratio_iff ht' hη]
  linarith

/-- `e^b = (1 - s + η)/(1 - t + η)` for `b = ∫_s^t h²`. -/
lemma exp_dampingTime {s t η : ℝ} (hst : s ≤ t) (ht : 0 < 1 - t + η) :
    exp (∫ u in s..t, heightLength (1 - u) η ^ 2) = (1 - s + η) / (1 - t + η) := by
  have hs : 0 < 1 - s + η := by linarith
  have e := QD.Lib.Moment.dampingTime_eq hst ht
  unfold M3.dampingTime at e
  have p0 := QD.Lib.Moment.heightLength_pos ht
  have p1 := QD.Lib.Moment.heightLength_pos hs
  rw [e, ← log_rpow (div_pos p0 p1), exp_log (by positivity), rpow_two, div_pow,
    QD.Lib.Moment.heightLength_sq ht, QD.Lib.Moment.heightLength_sq hs, inv_div_inv]

/-- Near the end of a full doubling: if `1 - s = 4(1 - t₁)`, `η ≤ 3(1 - t₁)` and `1 - t ≤ 5/3 (1 - t₁)`, then `e^b ≥ 3/2`
for `b = ∫_s^t h²`. The left value at `t₁` is then a limit of times with the bound `1/5` of `damp_doubling`. -/
lemma near_doubling_exp {s t t₁ η : ℝ} (hst : s ≤ t) (ht₁ : 0 < 1 - t₁) (htt : t ≤ t₁) (hη : 0 ≤ η)
    (hd : 1 - s = 4 * (1 - t₁)) (hr : η ≤ 3 * (1 - t₁)) (hnear : 1 - t ≤ 5 / 3 * (1 - t₁)) :
    3 / 2 ≤ exp (∫ u in s..t, heightLength (1 - u) η ^ 2) := by
  have hb : 0 < 1 - t + η := by linarith
  rw [exp_dampingTime hst hb, le_div_iff₀ hb, hd]
  linarith

end QD.M8Distances
