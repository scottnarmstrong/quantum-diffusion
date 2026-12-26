module

public import QD.Defs.M6.Profiles
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Library: two facts used with the diagonal argument (proof of Lemma 10.11)

* `sqProfile_le_inv`: the profile `f_h` is at most its decaying factor `(1 + |x - y|_∞)⁻¹` (§10.1);
* `eventually_tail_add`: under `log(n+1) ≤ M^{0.95}`, the exception `(n+M)^{-(D+1)}` of a path estimate and a further Gaussian
  exception `n^k e^{-M}` add up to at most `(n+M)^{-D}` for large `M`, for every polynomial degree `k`.
-/

@[expose] public section

open Filter

namespace QD.Lib.DiagonalTail

/-- `f_h(x, y) ≤ (1 + |x - y|_∞)⁻¹`. -/
lemma sqProfile_le_inv {Cpr q h : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ Cpr * q * h) (x y : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h x y ≤ (1 + (supDist x y : ℝ))⁻¹ := by
  have hdec : (1 + (supDist x y : ℝ) / (Cpr * q * h)) ^ (-q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL)) (neg_nonpos.2 hq)
  exact mul_le_of_le_one_right (inv_nonneg.2 (add_nonneg zero_le_one (Nat.cast_nonneg _))) hdec

/-- `log 2 + p log(n + M) ≤ M` for large `M`, uniformly over `n` with `log(n+1) ≤ M^{0.95}`. -/
lemma eventually_log_add_le (p : ℝ) (hp : 0 ≤ p) :
    ∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      Real.log 2 + p * Real.log ((n : ℝ) + M) ≤ M := by
  have hbig : ∀ᶠ M : ℕ in atTop, 3 * p + 1 ≤ (M : ℝ) ^ (0.05 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop 2] with M hM hM2
  refine ⟨hM2, fun n hn => ?_⟩
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hM0 : (0 : ℝ) < M := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set t : ℝ := (M : ℝ) ^ (0.95 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogM : Real.log M ≤ 2 * t := by
    refine (Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 0.95)).trans ?_
    rw [← ht, div_le_iff₀ (by norm_num)]
    linarith
  have hsum : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by nlinarith
  have hlogN : Real.log ((n : ℝ) + M) ≤ 3 * t := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ) + M) hsum
    rw [Real.log_mul (by positivity) hM0.ne'] at h
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsplit : (M : ℝ) ^ (0.05 : ℝ) * t = M := by
    rw [ht, ← Real.rpow_add hM0]
    norm_num
  calc Real.log 2 + p * Real.log ((n : ℝ) + M) ≤ t + p * (3 * t) :=
        add_le_add (hlog2.trans ht1) (mul_le_mul_of_nonneg_left hlogN hp)
    _ = (3 * p + 1) * t := by ring
    _ ≤ (M : ℝ) ^ (0.05 : ℝ) * t := mul_le_mul_of_nonneg_right hM (by linarith)
    _ = M := hsplit

/-- **The two exceptions** (proof of Lemma 10.11): confidence `D + 1` and a Gaussian exception `n^k e^{-M}` give
confidence `D`. -/
lemma eventually_tail_add (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      ENNReal.ofReal (((n : ℝ) + M) ^ (-(D + 1))) + ENNReal.ofReal ((n : ℝ) ^ k * Real.exp (-(M : ℝ))) ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
  filter_upwards [eventually_log_add_le (D + k) (add_nonneg hD (Nat.cast_nonneg k))] with M hM n hn
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM.1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkey := hM.2 n hn
  set N : ℝ := (n : ℝ) + M with hN
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hND : 0 < N ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have h1 : N ^ (-(D + 1)) ≤ N ^ (-D) / 2 := by
    rw [neg_add, Real.rpow_add hN0, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hN2) hND.le
  have h2 : (n : ℝ) ^ k * Real.exp (-(M : ℝ)) ≤ N ^ (-D) / 2 := by
    have hexp : 2 * N ^ (D + k) ≤ Real.exp M := by
      rw [Real.rpow_def_of_pos hN0, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    have hpow : (n : ℝ) ^ k * N ^ D ≤ N ^ (D + k) := by
      rw [Real.rpow_add hN0, Real.rpow_natCast, mul_comm (N ^ D)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 (by linarith) k) (Real.rpow_nonneg hN0.le _)
    rw [Real.exp_neg, Real.rpow_neg hN0.le, ← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos hN0 _) two_pos), one_mul]
    linarith
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hN0.le _) (mul_nonneg (pow_nonneg hn0 _) (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end QD.Lib.DiagonalTail
