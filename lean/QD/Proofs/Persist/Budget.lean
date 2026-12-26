module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Persistence: the probability budget (Step 4)

Proposition 8.11 (Step 4: "each scalar martingale exceeds `L^{-0.000005}` with probability at most
`2 exp(-M L^{0.00005}/2)`", "the probability that one of them exceeds `L^{-0.000005}` is at most `exp(-L^{0.00004})` for large
`L`"). The common choices of the four parts: the variance budget `V = M⁻¹ L^{-6·10⁻⁵}` and the deviation `x = L^{-5·10⁻⁶}`, so that
`x²/(16V) = M L^{5·10⁻⁵}/16` (`budgetX_sq_div`) and `16 V ≤ x²` for large `L` (`eventually_budget_le`); a count
`≤ exp(A M L^{10⁻⁶})` of events of probability `2 exp(-x²/(16V))` sums to at most `exp(-L^{4·10⁻⁵})/4` (`eventually_count`); and
`2x(C log L + 1) ≤ 1/16` (`eventually_dev_log`).
-/

public section

open Filter Real

namespace QD.Persist

/-- The variance budget `V = M⁻¹ L^{-6·10⁻⁵}`. -/
@[expose] noncomputable def budgetV (M : ℕ) (L : ℝ) : ℝ := (M : ℝ)⁻¹ * L ^ (-(6 / 10 ^ 5 : ℝ))

/-- The deviation `x = L^{-5·10⁻⁶}`. -/
@[expose] noncomputable def budgetX (L : ℝ) : ℝ := L ^ (-(5 / 10 ^ 6 : ℝ))

lemma budgetV_pos {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) : 0 < budgetV M L := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  unfold budgetV
  positivity

lemma budgetX_pos {L : ℝ} (hL : 0 < L) : 0 < budgetX L := by
  unfold budgetX
  positivity

lemma budgetX_sq_div {M : ℕ} (hM : 1 ≤ M) {L : ℝ} (hL : 0 < L) :
    budgetX L ^ 2 / (16 * budgetV M L) = M * L ^ (5 / 10 ^ 5 : ℝ) / 16 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  unfold budgetX budgetV
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  have h1 : L ^ (5 / 10 ^ 5 : ℝ) * L ^ (-(6 / 10 ^ 5 : ℝ)) = L ^ (-(5 / 10 ^ 6 : ℝ) * ((2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hL]
    norm_num
  have h2 : 0 < L ^ (-(6 / 10 ^ 5 : ℝ)) := by positivity
  rw [← h1]
  field_simp

/-- Large powers: `L^a ≥ B` eventually. -/
lemma eventually_rpow_ge {a : ℝ} (ha : 0 < a) (B : ℝ) : ∀ᶠ L in atTop, B ≤ L ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop B

/-- `16 V ≤ x²` for large `L`, for every `M ≥ 1`. -/
lemma eventually_budget_le : ∀ᶠ L in atTop, ∀ M : ℕ, 1 ≤ M → 16 * budgetV M L ≤ budgetX L ^ 2 := by
  filter_upwards [eventually_rpow_ge (a := 5 / 10 ^ 5) (by norm_num) 16, eventually_gt_atTop 0] with L hL hL0 M hM
  have hV := budgetV_pos hM hL0
  have h := budgetX_sq_div hM hL0
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have : 1 ≤ budgetX L ^ 2 / (16 * budgetV M L) := by
    rw [h, le_div_iff₀ (by norm_num)]
    nlinarith
  rwa [le_div_iff₀ (by positivity), one_mul] at this

/-- **The count**: `cnt ≤ exp(A M L^{10⁻⁶})` events of probability `2 exp(-x²/(16V))` sum to at most `exp(-L^{4·10⁻⁵})/4`. -/
lemma eventually_count (A : ℝ) : ∀ᶠ L in atTop, ∀ M : ℕ, 1 ≤ M → ∀ cnt : ℝ,
    cnt ≤ Real.exp (A * M * L ^ (1 / 10 ^ 6 : ℝ)) →
    cnt * (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) ≤ Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4 := by
  filter_upwards [eventually_rpow_ge (a := 49 / 10 ^ 6) (by norm_num) (32 * |A| + 1),
    eventually_rpow_ge (a := 1 / 10 ^ 5) (by norm_num) 64,
    eventually_rpow_ge (a := 4 / 10 ^ 5) (by norm_num) (Real.log 8), eventually_gt_atTop 0] with L h1 h2 h3 hL0 M hM cnt hcnt
  rw [budgetX_sq_div hM hL0]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set u := L ^ (1 / 10 ^ 6 : ℝ) with hu
  set X := L ^ (5 / 10 ^ 5 : ℝ) with hX
  set Y := L ^ (4 / 10 ^ 5 : ℝ) with hY
  have hu0 : 0 < u := by positivity
  have hY0 : 0 < Y := by positivity
  have hXu : X = u * L ^ (49 / 10 ^ 6 : ℝ) := by
    rw [hX, hu, ← Real.rpow_add hL0]
    norm_num
  have hXY : X = Y * L ^ (1 / 10 ^ 5 : ℝ) := by
    rw [hX, hY, ← Real.rpow_add hL0]
    norm_num
  have hAu : A * u ≤ X / 32 := by
    rw [hXu]
    have : A ≤ |A| := le_abs_self A
    nlinarith [abs_nonneg A]
  have hX32 : Y + Real.log 8 ≤ X / 32 := by
    rw [hXY]
    nlinarith
  have hX0 : 0 ≤ X := by positivity
  have hexp : A * M * u - M * X / 16 ≤ -(Y + Real.log 8) := by
    have : A * M * u = M * (A * u) := by ring
    rw [this]
    have h4 : M * (A * u) ≤ M * (X / 32) := mul_le_mul_of_nonneg_left hAu (by linarith)
    have h5 : X / 32 ≤ M * (X / 32) := le_mul_of_one_le_left (by positivity) hM1
    nlinarith
  have hpos : 0 ≤ 2 * Real.exp (-(M * X / 16)) := by positivity
  calc cnt * (2 * Real.exp (-(M * X / 16))) ≤ Real.exp (A * M * u) * (2 * Real.exp (-(M * X / 16))) :=
        mul_le_mul_of_nonneg_right hcnt hpos
    _ = 2 * Real.exp (A * M * u - M * X / 16) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ 2 * Real.exp (-(Y + Real.log 8)) := by gcongr
    _ = Real.exp (-Y) / 4 := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 8), Real.exp_log (by norm_num)]
        ring

/-- **The deviations**: `2 x (C log L + 1) ≤ 1/16` for large `L`. -/
lemma eventually_dev_log (C : ℝ) : ∀ᶠ L in atTop, 2 * budgetX L * (C * Real.log L + 1) ≤ 1 / 16 := by
  have ho := (isLittleO_log_rpow_atTop (r := 5 / 10 ^ 6) (by norm_num)).bound
    (c := 1 / (64 * (|C| + 1))) (by positivity)
  filter_upwards [ho, eventually_rpow_ge (a := 5 / 10 ^ 6) (by norm_num) 64, eventually_ge_atTop 1]
    with L hlog hpow hL1
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set p := L ^ (5 / 10 ^ 6 : ℝ) with hp
  have hp0 : 0 < p := by positivity
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hp0.le] at hlog
  have hx : budgetX L = p⁻¹ := by
    rw [budgetX, Real.rpow_neg hL0.le]
  rw [hx]
  have hC : C * Real.log L ≤ (|C| + 1) * Real.log L := by
    nlinarith [le_abs_self C]
  have h1 : (|C| + 1) * Real.log L ≤ p / 64 := by
    have hc1 : 0 < |C| + 1 := by positivity
    calc (|C| + 1) * Real.log L ≤ (|C| + 1) * (1 / (64 * (|C| + 1)) * p) :=
          mul_le_mul_of_nonneg_left hlog hc1.le
      _ = p / 64 := by field_simp
  have h2 : 2 * p⁻¹ * (C * Real.log L + 1) ≤ 2 * p⁻¹ * (p / 64 + 1) := by
    gcongr
    linarith
  refine h2.trans ?_
  have : 2 * p⁻¹ * (p / 64 + 1) = 1 / 32 + 2 / p := by
    field_simp
    ring
  rw [this]
  have : 2 / p ≤ 1 / 32 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]
    linarith
  linarith

end QD.Persist
