module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The arithmetic of the two lines of (14.24) (proof of Lemma 14.15)

Here `r = q^{1/3}`, `J r³ ≤ A`, `g₀ = 1/(c_* J²)` and `X = B³/(c_* r²)`.
-/

@[expose] public section

namespace QD.M9Slopes

variable {J A r B cstar g₀ M E Gv W m δ LL G1 W2 : ℝ}

/-- The gradient sum `E` is at most `10⁵ B³ g₀ / r²`. -/
lemma gradSum_le (hA : 0 < A) (hr : 1 ≤ r) (hB : 1 ≤ B) (hg : 0 ≤ g₀) (hm0 : 0 ≤ m) (hm : m ≤ B) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ B / r) (hM : M ≤ 2 * B ^ 3 * (r ^ 4 / A ^ 2)) (hLL : LL ≤ (A ^ 2 * (r ^ 3) ^ 2)⁻¹ * g₀)
    (hG0 : 0 ≤ G1) (hG : G1 ≤ g₀) (hW0 : 0 ≤ W2) (hW : W2 ≤ A ^ 2 / (r ^ 3) ^ 2 * g₀) :
    4 * (3 * (11 * A) ^ 2 * (m * (64 * LL))) + 12 * δ ^ 2 * (m * (128 * G1)) + 6 * M * W2 ≤
      100000 * B ^ 3 * g₀ / r ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hB3 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
  have t1 : 4 * (3 * (11 * A) ^ 2 * (m * (64 * LL))) ≤ 92928 * (B ^ 3 * g₀ / r ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ 92928 * A ^ 2 * m by positivity)
    have h2 : ((r ^ 3) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le (le_self_pow₀ hr (by norm_num)) 2)
    have h3 : m * ((r ^ 3) ^ 2)⁻¹ ≤ B ^ 3 * (r ^ 2)⁻¹ := mul_le_mul (hm.trans hB3) h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 92928 * g₀ by positivity)
    have e1 : 92928 * A ^ 2 * m * ((A ^ 2 * (r ^ 3) ^ 2)⁻¹ * g₀) = 92928 * g₀ * (m * ((r ^ 3) ^ 2)⁻¹) := by
      field_simp
    have e2 : 92928 * g₀ * (B ^ 3 * (r ^ 2)⁻¹) = 92928 * (B ^ 3 * g₀ / r ^ 2) := by ring
    have e3 : 4 * (3 * (11 * A) ^ 2 * (m * (64 * LL))) = 92928 * A ^ 2 * m * LL := by ring
    rw [e3]
    linarith
  have t2 : 12 * δ ^ 2 * (m * (128 * G1)) ≤ 1536 * (B ^ 3 * g₀ / r ^ 2) := by
    have h1 := pow_le_pow_left₀ hδ0 hδ 2
    have h2 := mul_le_mul hm (mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ 128 by norm_num))
      (mul_nonneg (by norm_num) hG0) hB0.le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      (mul_nonneg hm0 (mul_nonneg (by norm_num) hG0)) (by positivity)).trans_eq ?_
    ring
  have t3 : 6 * M * W2 ≤ 12 * (B ^ 3 * g₀ / r ^ 2) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hW hW0 (by positivity)).trans_eq ?_
    field_simp
    ring
  have h5 : 0 ≤ B ^ 3 * g₀ / r ^ 2 := by positivity
  have e : 100000 * B ^ 3 * g₀ / r ^ 2 = 100000 * (B ^ 3 * g₀ / r ^ 2) := by ring
  rw [e]
  linarith

/-- The multiplier bounds `M ≲ q^{4/3}/A²` and `δ ≲ q^{-1/3}`. -/
lemma mult_le_of {C Kκ L : ℝ} (hA : 0 < A) (hr : 1 ≤ r) (hqA : r ^ 3 ≤ A) (hK : 0 ≤ Kκ) (hB : B = |C| + 30 * Kκ + 1)
    (hL : L = 10 * r ^ 2 / A * Kκ) (hm0 : 0 ≤ m) (hm : m ≤ B) (hM : M = 2 * m * (|C| / A + 3 * L) ^ 2)
    (hδ : δ = |C| / A * (A / (2 * r)) + L) :
    0 ≤ M ∧ M ≤ 2 * B ^ 3 * (r ^ 4 / A ^ 2) ∧ 0 ≤ δ ∧ δ ≤ B / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hC := abs_nonneg C
  have hL0 : 0 ≤ L := hL ▸ mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hA.le) hK
  have hB0 : 0 ≤ B := hm0.trans hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact mul_nonneg (mul_nonneg zero_le_two hm0) (sq_nonneg _)
  · have h1 : |C| / A + 3 * L ≤ B * r ^ 2 / A := by
      have e : |C| / A + 3 * L = (|C| + 30 * Kκ * r ^ 2) / A := by
        rw [hL]
        ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hA.le
      have h2 : |C| ≤ |C| * r ^ 2 := le_mul_of_one_le_right hC (one_le_pow₀ hr)
      have h3 : 0 ≤ r ^ 2 := sq_nonneg r
      rw [hB]
      nlinarith
    have h4 := pow_le_pow_left₀ (add_nonneg (div_nonneg hC hA.le) (mul_nonneg (by norm_num) hL0)) h1 2
    rw [hM]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hm zero_le_two) h4 (sq_nonneg _)
      (mul_nonneg zero_le_two hB0)).trans_eq ?_
    ring
  · rw [hδ]
    exact add_nonneg (mul_nonneg (div_nonneg hC hA.le) (div_nonneg hA.le (mul_nonneg zero_le_two hr0.le))) hL0
  · have e : |C| / A * (A / (2 * r)) = |C| / 2 / r := by field_simp
    have h1 : L ≤ 10 * Kκ / r := by
      have h2 : r ^ 2 / A ≤ 1 / r := by
        rw [div_le_div_iff₀ hA hr0, one_mul, ← pow_succ]
        exact hqA
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 10 * Kκ by positivity)
      refine (le_of_eq ?_).trans (h3.trans_eq (by ring))
      rw [hL]
      ring
    rw [hδ, e]
    refine (add_le_add le_rfl h1).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    linarith

/-- The three products that appear in both lines. -/
lemma common_le (hA : 0 < A) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hB : 1 ≤ B) (hcs : 0 < cstar) (hcs1 : cstar ≤ 1)
    (hJr : J * r ^ 3 ≤ A) (hg : g₀ = 1 / (cstar * J ^ 2)) (hM : M ≤ 2 * B ^ 3 * (r ^ 4 / A ^ 2))
    (hE : E ≤ 100000 * B ^ 3 * g₀ / r ^ 2) (hGv0 : 0 ≤ Gv) (hGv : Gv ≤ 4 * g₀) :
    J ^ 2 * E ≤ 100000 * (B ^ 3 / (cstar * r ^ 2)) ∧ M * J ^ 4 * Gv ≤ 8 * (B ^ 3 / (cstar * r ^ 2)) ∧
      M * J ^ 2 ≤ 2 * (B ^ 3 / (cstar * r ^ 2)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hJr' : J ^ 2 * r ^ 4 / A ^ 2 ≤ (r ^ 2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 := pow_le_pow_left₀ (mul_nonneg hJ0.le (pow_nonneg hr0.le 3)) hJr 2
    refine le_trans (le_of_eq ?_) h1
    ring
  have hMJ : M * J ^ 2 ≤ 2 * B ^ 3 / r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hM (sq_nonneg J)
    have h2 := mul_le_mul_of_nonneg_left hJr' (show 0 ≤ 2 * B ^ 3 by positivity)
    refine h1.trans ((le_of_eq (by ring)).trans (h2.trans_eq (by ring)))
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hE (sq_nonneg J)).trans_eq ?_
    rw [hg]
    field_simp
  · have h1 := mul_le_mul hMJ (mul_le_mul_of_nonneg_left hGv (sq_nonneg J))
      (mul_nonneg (sq_nonneg J) hGv0) (by positivity)
    refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
    rw [hg]
    field_simp
    ring
  · refine hMJ.trans ?_
    have e : 2 * (B ^ 3 / (cstar * r ^ 2)) = 2 * B ^ 3 / r ^ 2 / cstar := by field_simp
    rw [e, le_div_iff₀ hcs]
    exact mul_le_of_le_one_right (by positivity) hcs1

/-- The first line of (14.24). -/
lemma first_line_le {X S1 S2 : ℝ} (hJ : 1 ≤ J) (hX : 0 ≤ X) (hM0 : 0 ≤ M) (hE0 : 0 ≤ E) (hGv0 : 0 ≤ Gv)
    (hW : W ≤ 2) (hW0 : 0 ≤ W) (hJE : J ^ 2 * E ≤ 100000 * X) (hMG : M * J ^ 4 * Gv ≤ 8 * X)
    (hMW : M * J ^ 2 ≤ 2 * X) (h1 : S1 ≤ E)
    (h2 : S2 ≤ 12 * (2 * J + 2) ^ 2 * (E + M * (2 * J + 2) ^ 2 * Gv) + 2 * (M * (2 * J + 2) ^ 2) * W) :
    J ^ 2 * S1 + S2 ≤ 100000000000 * X := by
  have hN : (2 * J + 2) ^ 2 ≤ 16 * J ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg J)
  have h4 : 12 * (2 * J + 2) ^ 2 * (E + M * (2 * J + 2) ^ 2 * Gv) ≤
      192 * (J ^ 2 * E) + 3072 * (M * J ^ 4 * Gv) := by
    have h5 : E + M * (2 * J + 2) ^ 2 * Gv ≤ E + M * (16 * J ^ 2) * Gv :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hM0) hGv0)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) h5
      (add_nonneg hE0 (mul_nonneg (mul_nonneg hM0 (sq_nonneg _)) hGv0)) (by positivity)).trans_eq ?_
    ring
  have h6 : 2 * (M * (2 * J + 2) ^ 2) * W ≤ 64 * (M * J ^ 2) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hM0) zero_le_two) hW
      hW0 (by positivity)).trans_eq ?_
    ring
  linarith

/-- The second line of (14.24), before the number of steps. -/
lemma second_line_le {X : ℝ} (hJ : 1 ≤ J) (hX : 0 ≤ X) (hM0 : 0 ≤ M) (hE0 : 0 ≤ E) (hGv0 : 0 ≤ Gv)
    (hJE : J ^ 2 * E ≤ 100000 * X) (hMG : M * J ^ 4 * Gv ≤ 8 * X) :
    96 * (4 * J + 4) ^ 2 * E + 144 * (M * (4 * J + 4) ^ 4) * Gv ≤ 1000000000 * X := by
  have hN : 4 * J + 4 ≤ 8 * J := by linarith
  have h6 := pow_le_pow_left₀ (by positivity) hN 2
  have h7 := pow_le_pow_left₀ (by positivity) hN 4
  have h5 : 96 * (4 * J + 4) ^ 2 * E + 144 * (M * (4 * J + 4) ^ 4) * Gv ≤
      6144 * (J ^ 2 * E) + 589824 * (M * J ^ 4 * Gv) := by
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h6 (by norm_num)) le_rfl hE0 (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hM0)
        (by norm_num)) hGv0)).trans_eq ?_
    ring
  linarith

/-- The number of steps of the path enters with the fourth power. -/
lemma steps_le {p K S X : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 * (1 + K)) (hK : 0 ≤ K) (hX : 0 ≤ X) (hS0 : 0 ≤ S)
    (hS : S ≤ 1000000000 * X) : p ^ 4 * S ≤ (1 + K) ^ 4 * (100000000000 * X) := by
  have h9 := pow_le_pow_left₀ hp0 hp 4
  refine (mul_le_mul h9 hS hS0 (by positivity)).trans ?_
  rw [mul_pow, mul_comm ((3 : ℝ) ^ 4), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end QD.M9Slopes
