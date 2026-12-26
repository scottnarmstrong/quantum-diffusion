module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Numerics "for large `M`" in Lemma 14.21

`J_- = J_0^{1/B}` grows like `exp(M^{0.9}/B)`, so it exceeds every fixed power of `M`.
-/

@[expose] public section

open Filter

namespace QD.Lib.M9BaseCore

/-- `C y^b ≤ exp(c y^{0.9})` for large `y`. -/
lemma eventually_le_exp_rpow {c : ℝ} (hc : 0 < c) (C b : ℝ) :
    ∀ᶠ y : ℝ in atTop, C * y ^ b ≤ Real.exp (c * y ^ (0.9 : ℝ)) := by
  have h := (tendsto_exp_mul_div_rpow_atTop (b / 0.9) c hc).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9))
  filter_upwards [h.eventually_ge_atTop C, eventually_gt_atTop 0] with y hy hy0
  have e : (y ^ (0.9 : ℝ)) ^ (b / 0.9) = y ^ b := by
    rw [← Real.rpow_mul hy0.le]
    congr 1
    ring
  rw [Function.comp_apply, e, le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)] at hy
  exact hy

/-- The sizes needed for large `M`, with `J_- = exp(M^{0.9}/B)`. -/
lemma eventually_sizes {B ν₀ : ℝ} (hB : 0 < B) (hν : 0 < ν₀) (D b K : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ M : ℕ in atTop, 2 ≤ (M : ℝ) ∧ (M : ℝ) ^ (-0.47 : ℝ) ≤ t ∧ B ^ 3 + 1 ≤ (M : ℝ) ^ (0.05 : ℝ) ∧
      K ≤ Real.exp (B⁻¹ * (M : ℝ) ^ (0.9 : ℝ)) ∧ (M : ℝ) ^ b ≤ Real.exp (B⁻¹ * (M : ℝ) ^ (0.9 : ℝ)) ∧
      (M : ℝ) ≤ Real.exp (ν₀ / B * (M : ℝ) ^ (0.9 : ℝ)) ∧
      (B ^ 3 + 1) * M ≤ Real.exp ((10 : ℝ) ^ (-16 : ℤ) / B * (M : ℝ) ^ (0.9 : ℝ)) ∧
      (B ^ 3 + 1) * M ≤ Real.exp (ν₀ / B * (M : ℝ) ^ (0.9 : ℝ)) ∧
      D * B ^ 3 * M ≤ Real.exp (0.00003 / B * (M : ℝ) ^ (0.9 : ℝ)) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := hcast.eventually (eventually_le_exp_rpow (inv_pos.2 hB) K 0)
  have h2 := hcast.eventually (eventually_le_exp_rpow (inv_pos.2 hB) 1 b)
  have h3 := hcast.eventually (eventually_le_exp_rpow (div_pos hν hB) 1 1)
  have h4 := hcast.eventually (eventually_le_exp_rpow
    (div_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ)) hB) (B ^ 3 + 1) 1)
  have h5 := hcast.eventually (eventually_le_exp_rpow (div_pos hν hB) (B ^ 3 + 1) 1)
  have h6 := hcast.eventually (eventually_le_exp_rpow (div_pos (by norm_num : (0 : ℝ) < 0.00003) hB) (D * B ^ 3) 1)
  have h7 := hcast.eventually (eventually_ge_atTop 2)
  have h8 := hcast.eventually ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.47)).eventually_le_const ht)
  have h9 := hcast.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop (B ^ 3 + 1))
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with M h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at h1 h2 h3 h4 h5 h6
  exact ⟨h7, h8, h9, h1, h2, h3, h4, h5, h6⟩

/-- The sizes at one large `M`: `J = exp x`, `J_- = J^{1/B}` with `x = M^{0.9}`, on a cube of side `n`. -/
lemma sizes {B ν₀ D x J Jm : ℝ} {M n : ℕ} (hB : 1000 ≤ B) (hν1 : ν₀ ≤ 1) (hD : 0 ≤ D)
    (hx : x = (M : ℝ) ^ (0.9 : ℝ)) (hJ : J = Real.exp x) (hJm : Jm = Real.exp (B⁻¹ * x)) (hM2 : 2 ≤ (M : ℝ))
    (hM05 : B ^ 3 + 1 ≤ (M : ℝ) ^ (0.05 : ℝ)) (hMν : (M : ℝ) ≤ Real.exp (ν₀ / B * x))
    (hlog16 : (B ^ 3 + 1) * M ≤ Real.exp ((10 : ℝ) ^ (-16 : ℤ) / B * x))
    (hlogν : (B ^ 3 + 1) * M ≤ Real.exp (ν₀ / B * x)) (hDM : D * B ^ 3 * M ≤ Real.exp (0.00003 / B * x))
    (hn90 : J ^ (90 : ℝ) ≤ n) (hnB : (n : ℝ) ≤ J ^ (B ^ 3)) :
    J = Jm ^ B ∧ 1 ≤ Jm ∧ Jm ≤ J ∧ Jm ^ (40 : ℝ) ≤ J ∧ J ≤ n ∧ (M : ℝ) ≤ Jm ^ ν₀ ∧ 2 ≤ Jm ^ ν₀ ∧ (M : ℝ) ≤ Jm ∧
      Jm ^ (90 : ℝ) ≤ n ∧ Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) ∧
      Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧ Real.log ((n : ℝ) + M) ≤ Jm ^ ν₀ ∧
      Real.exp (-(Jm ^ (0.00003 : ℝ))) ≤ (n : ℝ) ^ (-D) := by
  have hB0 : 0 < B := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow hM1 (by norm_num)
  have hxM : x ≤ M := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one, ← hx] at this
  have hJmpow : ∀ y : ℝ, Jm ^ y = Real.exp (B⁻¹ * x * y) := fun y => by rw [hJm, ← Real.exp_mul]
  have hJJm : J = Jm ^ B := by
    rw [hJmpow, hJ]
    congr 1
    field_simp
  have hJm1 : 1 ≤ Jm := by
    rw [hJm]
    exact Real.one_le_exp (mul_nonneg (inv_nonneg.2 hB0.le) (by linarith))
  have hJmJ : Jm ≤ J := by
    rw [hJ, hJm]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by linarith)))
  have hJ1 : 1 ≤ J := hJm1.trans hJmJ
  have hJ0 : 0 < J := by linarith
  have hJm0 : 0 < Jm := by linarith
  have hJn : J ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
    rw [Real.rpow_one] at this
    exact this.trans hn90
  have hn1 : (1 : ℝ) ≤ n := hJ1.trans hJn
  have hn0 : (0 : ℝ) < n := by linarith
  have hJmν : Jm ^ ν₀ = Real.exp (ν₀ / B * x) := by
    rw [hJmpow]
    congr 1
    ring
  have hMJν : (M : ℝ) ≤ Jm ^ ν₀ := by rw [hJmν]; exact hMν
  have hMJm : (M : ℝ) ≤ Jm := by
    refine hMJν.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hJm1 hν1
    rwa [Real.rpow_one] at this
  have hlogn : Real.log n ≤ B ^ 3 * x := by
    have h := Real.log_le_log hn0 hnB
    rw [Real.log_rpow hJ0, hJ, Real.log_exp] at h
    exact h
  have hlognM : Real.log ((n : ℝ) + M) ≤ (B ^ 3 + 1) * x := by
    have h1 : (n : ℝ) + M ≤ 2 * n := by linarith [hMJm.trans (hJmJ.trans hJn)]
    have h2 := Real.log_le_log (by linarith : (0 : ℝ) < n + M) h1
    rw [Real.log_mul two_ne_zero hn0.ne'] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    linarith
  have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB0.le 3
  have hlogM : (B ^ 3 + 1) * x ≤ (B ^ 3 + 1) * M := mul_le_mul_of_nonneg_left hxM (by linarith)
  refine ⟨hJJm, hJm1, hJmJ, ?_, hJn, hMJν, hM2.trans hMJν, hMJm,
    (Real.rpow_le_rpow hJm0.le hJmJ (by norm_num)).trans hn90, ?_, ?_, ?_, ?_⟩
  · rw [hJJm]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith)
  · have h1 := Real.log_le_log (by linarith : (0 : ℝ) < n + 1) (by linarith : (n : ℝ) + 1 ≤ n + M)
    refine (h1.trans hlognM).trans ?_
    have e : (M : ℝ) ^ (0.95 : ℝ) = (M : ℝ) ^ (0.05 : ℝ) * x := by
      rw [hx, ← Real.rpow_add (by linarith : (0 : ℝ) < M)]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hM05 (by linarith)
  · refine (hlognM.trans hlogM).trans (hlog16.trans (le_of_eq ?_))
    rw [hJmpow]
    congr 1
    ring
  · rw [hJmν]
    exact (hlognM.trans hlogM).trans hlogν
  · rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    have h1 : Jm ^ (0.00003 : ℝ) = Real.exp (0.00003 / B * x) := by
      rw [hJmpow]
      congr 1
      ring
    rw [h1, mul_comm]
    refine (mul_le_mul_of_nonneg_left hlogn hD).trans (le_trans ?_ hDM)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hxM (mul_nonneg hD hB3)

/-- Four failure bounds `n^{-D_out}` are at most `δ n^{-D_raw}`. -/
lemma four_le {δ Draw Dout n : ℝ} (hδ : 0 < δ) (hn : 1 ≤ n) (h4 : 4 / δ ≤ n) (hD : Dout = max Draw 0 + 1) :
    4 * n ^ (-Dout) ≤ δ * n ^ (-Draw) := by
  have hn0 : 0 < n := by linarith
  have h1 : n ^ (-Dout) ≤ n ^ (-Draw) / n := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    have := le_max_left Draw 0
    linarith
  have h2 : 4 ≤ δ * n := by rwa [div_le_iff₀' hδ] at h4
  have h3 : 0 ≤ n ^ (-Draw) := Real.rpow_nonneg hn0.le _
  rw [le_div_iff₀ hn0] at h1
  refine le_of_mul_le_mul_right ?_ hn0
  have h5 := mul_le_mul_of_nonneg_right h2 h3
  linarith

end QD.Lib.M9BaseCore
