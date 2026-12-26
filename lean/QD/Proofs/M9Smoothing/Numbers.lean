module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numbers of the moment argument

"Choose `p` odd with `5pγ₂/2 > b'(D_out + 4)`, then `D'` large enough to give `a_p ≤ C_p J₊^{-5pγ₂}`. Markov's inequality at
`J₊^{-5γ₂/4}`, the probability at most `n^{-D'}` of the complement of the event, where `Y = 0`" (proof of Lemma 14.12).
-/

@[expose] public section

namespace QD.M9Smoothing

/-- The error terms of the replacement estimate are negligible against `J₊^{-5γ}`. -/
lemma kappa_le {n Jp γ e c N P b : ℝ} (hn : 1 ≤ n) (hJp : 1 ≤ Jp) (h80 : Jp ^ 80 ≤ n) (hγ : γ ≤ 1)
    (hN : N = n ^ 3) (hP : P ≤ n ^ 3) (hb : 0 < b) (hbn : 1 / b ≤ n) :
    4 * (2 * (5 * 10 ^ 7) ^ 2 * (e * Jp ^ (-(5 * γ))) * (15 ^ 3 * (16 / c)) +
        2 * P * (n ^ (-(100 : ℝ)) * (16 + 32 * (1 + N) ^ 2 / b)) ^ 2) ≤
      4 * (2 * (5 * 10 ^ 7) ^ 2 * e * (15 ^ 3 * (16 / c)) + 41472) * Jp ^ (-(5 * γ)) := by
  have n0 : 0 < n := by linarith
  have J0 : 0 < Jp := by linarith
  have h100 : n ^ (-(100 : ℝ)) = (n ^ 100)⁻¹ := by
    rw [Real.rpow_neg n0.le, ← Real.rpow_natCast n 100, Nat.cast_ofNat]
  have htail : n ^ (-(100 : ℝ)) * (16 + 32 * (1 + N) ^ 2 / b) ≤ 144 * (n ^ 93)⁻¹ := by
    have h1 : 1 ≤ n ^ 3 := one_le_pow₀ hn
    have h2 : (1 + N) ^ 2 ≤ 4 * n ^ 6 := by
      rw [hN]
      have h3 : (1 + n ^ 3) ^ 2 ≤ (2 * n ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact h3.trans_eq (by ring)
    have h4 : 32 * (1 + N) ^ 2 / b ≤ 128 * n ^ 7 := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hbn (by positivity) (by positivity)).trans_eq
        (by ring)
    have h5 : 16 + 32 * (1 + N) ^ 2 / b ≤ 144 * n ^ 7 := by
      have h6 : 1 ≤ n ^ 7 := one_le_pow₀ hn
      linarith
    rw [h100]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    rw [show (100 : ℕ) = 93 + 7 from rfl, pow_add]
    have : n ^ 7 ≠ 0 := pow_ne_zero _ n0.ne'
    have : n ^ 93 ≠ 0 := pow_ne_zero _ n0.ne'
    field_simp
  have htail0 : 0 ≤ n ^ (-(100 : ℝ)) * (16 + 32 * (1 + N) ^ 2 / b) :=
    mul_nonneg (Real.rpow_nonneg n0.le _) (add_nonneg (by norm_num) (div_nonneg (by positivity) hb.le))
  have hsmall : 2 * P * (n ^ (-(100 : ℝ)) * (16 + 32 * (1 + N) ^ 2 / b)) ^ 2 ≤ 41472 * Jp ^ (-(5 * γ)) := by
    have h1 := pow_le_pow_left₀ htail0 htail 2
    have h2 : 2 * P * (n ^ (-(100 : ℝ)) * (16 + 32 * (1 + N) ^ 2 / b)) ^ 2 ≤ 2 * n ^ 3 * (144 * (n ^ 93)⁻¹) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) h1 (sq_nonneg _) (by positivity)
    have h3 : 2 * n ^ 3 * (144 * (n ^ 93)⁻¹) ^ 2 = 41472 * (n ^ 183)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul, show 93 * 2 = 183 + 3 from rfl, pow_add]
      have : n ^ 3 ≠ 0 := pow_ne_zero _ n0.ne'
      have : n ^ 183 ≠ 0 := pow_ne_zero _ n0.ne'
      field_simp
      ring
    have h4 : (n ^ 183)⁻¹ ≤ Jp ^ (-(5 * γ)) := by
      rw [Real.rpow_neg J0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos J0 _) ?_
      have h5 : Jp ^ (5 * γ) ≤ Jp ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJp (by linarith)
      have h6 : Jp ^ (80 : ℝ) = Jp ^ 80 := by rw [← Real.rpow_natCast Jp 80, Nat.cast_ofNat]
      refine h5.trans ?_
      rw [h6]
      exact h80.trans (le_self_pow₀ hn (by norm_num))
    refine h2.trans ?_
    rw [h3]
    exact mul_le_mul_of_nonneg_left h4 (by norm_num)
  nlinarith only [hsmall]

/-- Markov's inequality applied to the moment bound, in terms of `u = J₊^{-5γq/2}`. -/
lemma markov_alg {I N s m β nM κ K u X n : ℝ} {q : ℕ} (hN : N = n ^ 3) (hn : 0 ≤ n) (hs : s ≤ n ^ 3)
    (hm0 : 0 ≤ m) (hm : m ≤ 6 * nM * β) (hu : 0 < u) (hκ : κ ^ q = K ^ q * u ^ 2)
    (hX : 0 ≤ X) (hI : I ≤ N * (2 * (q : ℝ) ^ 2 * κ) ^ q + 2 * (q : ℝ) ^ 2 * (N * (X * (s * 256))) * m) :
    I / u ≤ (2 * (q : ℝ) ^ 2 * K) ^ q * n ^ 3 * u +
      2 * (q : ℝ) ^ 2 * (X * 256) * 6 * n ^ 6 * nM * β * u⁻¹ := by
  have n30 : 0 ≤ n ^ 3 := pow_nonneg hn 3
  have hnM : 0 ≤ nM * β := by linarith
  have h1 : N * (2 * (q : ℝ) ^ 2 * κ) ^ q = (2 * (q : ℝ) ^ 2 * K) ^ q * n ^ 3 * u * u := by
    rw [hN, mul_pow, hκ, mul_pow _ K]
    ring
  have h2 : 2 * (q : ℝ) ^ 2 * (N * (X * (s * 256))) * m ≤
      2 * (q : ℝ) ^ 2 * (X * 256) * 6 * n ^ 6 * nM * β := by
    have h3 : s * m ≤ n ^ 3 * (6 * nM * β) := mul_le_mul hs hm hm0 n30
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * (q : ℝ) ^ 2 * (X * 256) * n ^ 3 by positivity)
    rw [hN]
    calc 2 * (q : ℝ) ^ 2 * (n ^ 3 * (X * (s * 256))) * m = 2 * (q : ℝ) ^ 2 * (X * 256) * n ^ 3 * (s * m) := by ring
      _ ≤ 2 * (q : ℝ) ^ 2 * (X * 256) * n ^ 3 * (n ^ 3 * (6 * nM * β)) := h4
      _ = _ := by ring
  rw [div_le_iff₀ hu]
  have e : ((2 * (q : ℝ) ^ 2 * K) ^ q * n ^ 3 * u + 2 * (q : ℝ) ^ 2 * (X * 256) * 6 * n ^ 6 * nM * β * u⁻¹) * u =
      (2 * (q : ℝ) ^ 2 * K) ^ q * n ^ 3 * u * u + 2 * (q : ℝ) ^ 2 * (X * 256) * 6 * n ^ 6 * nM * β := by
    have := hu.ne'
    field_simp
  rw [e, ← h1]
  exact hI.trans (add_le_add le_rfl h2)

/-- The final bound `n^{-D_out}`. -/
lemma tail_le {n Jp b' γ Dout D' cN A1 A2 : ℝ} {q : ℕ} (hn : 1 ≤ n) (hJp : 1 ≤ Jp) (h80 : Jp ^ 80 ≤ n)
    (hnb : n ≤ Jp ^ b') (hb' : 0 < b') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hq : Dout + 4 < 5 * γ * q / (2 * b'))
    (hD : 7 + max 3 cN + q + |Dout| ≤ D') (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hbig : A1 + A2 + 2 ≤ n) :
    2 * n ^ (-D') + (A1 * n ^ 3 * Jp ^ (-(5 * γ * q / 2)) +
      A2 * n ^ 6 * n ^ (max 3 cN) * n ^ (-D') * (Jp ^ (-(5 * γ * q / 2)))⁻¹) ≤ n ^ (-Dout) := by
  have n0 : 0 < n := by linarith
  have J0 : 0 < Jp := by linarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have M3 : (3 : ℝ) ≤ max 3 cN := le_max_left _ _
  have hDa := le_abs_self Dout
  have hD0 := abs_nonneg Dout
  set w := n ^ (-Dout - 1) with hw
  have w0 : 0 ≤ w := Real.rpow_nonneg n0.le _
  have h1 : n ^ (-D') ≤ w := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : Jp ^ (-(5 * γ * q / 2)) ≤ n ^ (-(Dout + 4)) := by
    have e : Jp ^ (-(5 * γ * q / 2)) = (Jp ^ b') ^ (-(5 * γ * q / (2 * b'))) := by
      rw [← Real.rpow_mul J0.le]
      congr 1
      field_simp
    rw [e]
    refine (Real.rpow_le_rpow_of_nonpos n0 hnb ?_).trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    exact neg_nonpos.2 (div_nonneg (by positivity) (by positivity))
  have h3 : A1 * n ^ 3 * Jp ^ (-(5 * γ * q / 2)) ≤ A1 * w := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA1
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_add n0]
    congr 1
    push_cast
    ring
  have h4 : (Jp ^ (-(5 * γ * q / 2)))⁻¹ ≤ n ^ (q : ℝ) := by
    rw [Real.rpow_neg J0.le, inv_inv]
    have h5 : Jp ^ (5 * γ * q / 2) ≤ Jp ^ (((80 : ℕ) : ℝ) * q) := by
      refine Real.rpow_le_rpow_of_exponent_le hJp ?_
      have h6 : γ * q ≤ 1 * q := mul_le_mul_of_nonneg_right hγ1 q0
      push_cast
      linarith
    refine h5.trans ?_
    rw [Real.rpow_mul J0.le, Real.rpow_natCast Jp 80]
    exact Real.rpow_le_rpow (by positivity) h80 q0
  have h7 : A2 * n ^ 6 * n ^ (max 3 cN) * n ^ (-D') * (Jp ^ (-(5 * γ * q / 2)))⁻¹ ≤ A2 * w := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have e : A2 * n ^ 6 * n ^ (max 3 cN) * n ^ (-D') * n ^ (q : ℝ) =
        A2 * n ^ (((6 : ℕ) : ℝ) + max 3 cN + -D' + q) := by
      rw [Real.rpow_add n0, Real.rpow_add n0, Real.rpow_add n0, Real.rpow_natCast n 6]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn ?_) hA2
    push_cast
    linarith
  have h8 : (A1 + A2 + 2) * w ≤ n ^ (-Dout) := by
    refine (mul_le_mul_of_nonneg_right hbig w0).trans_eq ?_
    rw [hw]
    conv_lhs => enter [1]; rw [← Real.rpow_one n]
    rw [← Real.rpow_add n0]
    congr 1
    ring
  nlinarith only [h1, h3, h7, h8]

end QD.M9Smoothing
