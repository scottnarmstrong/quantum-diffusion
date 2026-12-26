module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 11.2: the scalar estimates behind the decay of the displaced blocks

proof of Lemma 11.2: inside the cutoff the displacement factor beats the volume; outside it the profile (base
family) or the exponential decay of the inverse (further families) does.
-/

public section

open Filter Topology

namespace QD.ContinuationInitial

/-- The base family: displacement times profile is small at every distance. -/
lemma base_decay {J Cpr hd : ℝ} {q q₀ : ℕ} (hJ : 16 ≤ J) (hCpr : 1 ≤ Cpr)
    (hK : 2 * Cpr * q₀ ≤ J ^ (1 / 10 ^ 9 : ℝ)) (hhd : J ^ (1 + 1 / 10 ^ 8 : ℝ) / 2 ≤ hd) (hq : 10 ^ 14 ≤ q)
    (hq₀ : 10 ^ 13 * (q + 1) ≤ q₀) (d : ℕ) :
    ((d : ℝ) / hd) ^ q * (1 + (d : ℝ) / (Cpr * q₀ * J)) ^ (-((q₀ : ℝ) / 2)) * (1 + (d : ℝ)) ^ 4 ≤
      J ^ (-200 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hqR : (10 : ℝ) ^ 14 ≤ q := by exact_mod_cast hq
  have hq₀R : (10 : ℝ) ^ 13 * ((q : ℝ) + 1) ≤ q₀ := by exact_mod_cast hq₀
  have hq₀1 : (1 : ℝ) ≤ q₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hCq : 1 ≤ Cpr * q₀ := one_le_mul_of_one_le_of_one_le hCpr hq₀1
  have hK2 : (2 : ℝ) ≤ J ^ (1 / 10 ^ 9 : ℝ) := le_trans (by nlinarith) hK
  have hCqK : Cpr * q₀ ≤ J ^ (1 / 10 ^ 9 : ℝ) := le_trans (by nlinarith) hK
  have hhd0 : 0 < hd := lt_of_lt_of_le (by positivity) hhd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set L : ℝ := Cpr * q₀ * J with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hCq hJ1
  have hL0 : 0 < L := by linarith
  have hdh : (d : ℝ) / hd ≤ 2 * d * J ^ (-(1 + 1 / 10 ^ 8) : ℝ) := by
    rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_div_iff₀ hhd0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hhd hd0]
  have ht0 : (0 : ℝ) ≤ d / L := div_nonneg hd0 hL0.le
  have ht1 : (1 : ℝ) ≤ 1 + d / L := by linarith
  have hp1 : (1 + (d : ℝ) / L) ^ (-((q₀ : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hp0 : 0 ≤ (1 + (d : ℝ) / L) ^ (-((q₀ : ℝ) / 2)) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt (d : ℝ) (J ^ (1 + 5 / 10 ^ 9 : ℝ)) with h | h
  · have h1 : (d : ℝ) / hd ≤ J ^ (-(4 / 10 ^ 9) : ℝ) := by
      refine hdh.trans ?_
      calc 2 * (d : ℝ) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)
          ≤ J ^ (1 / 10 ^ 9 : ℝ) * J ^ (1 + 5 / 10 ^ 9 : ℝ) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hK2 h hd0 (by positivity)) (by positivity)
        _ = J ^ (-(4 / 10 ^ 9) : ℝ) := by
          rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
          norm_num
    have h2 : ((d : ℝ) / hd) ^ q ≤ J ^ (-(4 / 10 ^ 9) * q : ℝ) := by
      rw [Real.rpow_mul_natCast hJ0.le]
      exact pow_le_pow_left₀ (div_nonneg hd0 hhd0.le) h1 q
    have h3 : (1 + (d : ℝ)) ^ 4 ≤ J ^ (6 : ℝ) := by
      have hr1 : (1 : ℝ) ≤ J ^ (1 + 5 / 10 ^ 9 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
      refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + (d : ℝ) ≤ 2 * J ^ (1 + 5 / 10 ^ 9 : ℝ)) 4).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hJ0.le]
      calc (2 : ℝ) ^ 4 * J ^ ((1 + 5 / 10 ^ 9) * (4 : ℕ) : ℝ)
          ≤ J ^ (1 : ℝ) * J ^ (5 : ℝ) := by
            refine mul_le_mul (by rw [Real.rpow_one]; linarith) (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
              (by positivity) (by positivity)
        _ = J ^ (6 : ℝ) := by
          rw [← Real.rpow_add hJ0]
          norm_num
    calc ((d : ℝ) / hd) ^ q * (1 + (d : ℝ) / L) ^ (-((q₀ : ℝ) / 2)) * (1 + (d : ℝ)) ^ 4
        ≤ J ^ (-(4 / 10 ^ 9) * q : ℝ) * 1 * J ^ (6 : ℝ) :=
          mul_le_mul (mul_le_mul h2 hp1 hp0 (by positivity)) h3 (by positivity) (by positivity)
      _ = J ^ (-(4 / 10 ^ 9) * q + 6 : ℝ) := by rw [mul_one, ← Real.rpow_add hJ0]
      _ ≤ J ^ (-200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  · set t : ℝ := d / L with ht
    have htd : (d : ℝ) = t * L := by rw [ht, div_mul_cancel₀ _ hL0.ne']
    have h1 : (d : ℝ) / hd ≤ t := by
      refine hdh.trans ?_
      have h2 : 2 * (Cpr * q₀ * J) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ) ≤ 1 := by
        calc 2 * (Cpr * q₀ * J) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)
            = 2 * Cpr * q₀ * (J ^ (1 : ℝ) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)) := by
              rw [Real.rpow_one]
              ring
          _ ≤ J ^ (1 / 10 ^ 9 : ℝ) * (J ^ (1 : ℝ) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)) :=
              mul_le_mul_of_nonneg_right hK (by positivity)
          _ = J ^ (-(9 / 10 ^ 9) : ℝ) := by
              rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
              norm_num
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
      calc 2 * (d : ℝ) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)
          = t * (2 * (Cpr * q₀ * J) * J ^ (-(1 + 1 / 10 ^ 8) : ℝ)) := by rw [htd, hL]; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht0
        _ = t := mul_one t
    have h2 : ((d : ℝ) / hd) ^ q ≤ (1 + t) ^ (q : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (div_nonneg hd0 hhd0.le) (h1.trans (by linarith)) q
    have h3 : (1 + (d : ℝ)) ^ 4 ≤ L ^ 4 * (1 + t) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ 4
      rw [htd]
      nlinarith
    have h4 : J ^ (4 / 10 ^ 9 : ℝ) ≤ 1 + t := by
      have h5 : J ^ (4 / 10 ^ 9 : ℝ) * L ≤ d := by
        refine le_trans ?_ h.le
        calc J ^ (4 / 10 ^ 9 : ℝ) * L = J ^ (4 / 10 ^ 9 : ℝ) * (Cpr * q₀) * J ^ (1 : ℝ) := by
              rw [hL, Real.rpow_one]
              ring
          _ ≤ J ^ (4 / 10 ^ 9 : ℝ) * J ^ (1 / 10 ^ 9 : ℝ) * J ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCqK (by positivity)) (by positivity)
          _ = J ^ (1 + 5 / 10 ^ 9 : ℝ) := by
              rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
              norm_num
      have h6 : J ^ (4 / 10 ^ 9 : ℝ) ≤ t := by
        rw [ht, le_div_iff₀ hL0]
        exact h5
      linarith
    have h7 : (1 + t) ^ (-((q₀ : ℝ) / 4)) ≤ J ^ (-((q₀ : ℝ) / 10 ^ 9)) := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h4 (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul hJ0.le]
      congr 1
      ring
    have h8 : L ^ 4 ≤ J ^ (5 : ℝ) := by
      have h9 : L ≤ J ^ (1 / 10 ^ 9 + 1 : ℝ) := by
        rw [Real.rpow_add hJ0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hCqK hJ0.le
      refine (pow_le_pow_left₀ hL0.le h9 4).trans ?_
      rw [← Real.rpow_mul_natCast hJ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    calc ((d : ℝ) / hd) ^ q * (1 + t) ^ (-((q₀ : ℝ) / 2)) * (1 + (d : ℝ)) ^ 4
        ≤ (1 + t) ^ (q : ℝ) * (1 + t) ^ (-((q₀ : ℝ) / 2)) * (L ^ 4 * (1 + t) ^ (4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 hp0) h3 (by positivity) (by positivity)
      _ = L ^ 4 * (1 + t) ^ ((q : ℝ) + -((q₀ : ℝ) / 2) + 4) := by
          rw [Real.rpow_add (by linarith : (0 : ℝ) < 1 + t), Real.rpow_add (by linarith : (0 : ℝ) < 1 + t)]
          ring
      _ ≤ J ^ (5 : ℝ) * J ^ (-((q₀ : ℝ) / 10 ^ 9)) :=
          mul_le_mul h8 ((Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith)).trans h7)
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = J ^ ((5 : ℝ) + -((q₀ : ℝ) / 10 ^ 9)) := (Real.rpow_add hJ0 _ _).symm
      _ ≤ J ^ (-200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by nlinarith)

/-- A further family inside the cutoff `J⁵`. -/
lemma further_decay_near {J hd : ℝ} {q : ℕ} (hJ : 2 ≤ J) (hhd : J ^ 9 / 2 ≤ hd) (hq : 10 ^ 14 ≤ q) (d : ℕ)
    (hd5 : (d : ℝ) ≤ J ^ 5) : ((d : ℝ) / hd) ^ q * (1 + (d : ℝ)) ^ 4 ≤ J ^ (-200 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hqR : (10 : ℝ) ^ 14 ≤ q := by exact_mod_cast hq
  have hhd0 : 0 < hd := lt_of_lt_of_le (by positivity) hhd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (d : ℝ) / hd ≤ J ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hJ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ hhd0 (by positivity), one_mul]
    have h2 : (d : ℝ) * J ^ 3 ≤ J ^ 5 * J ^ 3 := mul_le_mul_of_nonneg_right hd5 (by positivity)
    have h3 : J ^ 5 * J ^ 3 * 2 ≤ J ^ 9 := by
      rw [← pow_add, pow_succ J 8]
      exact mul_le_mul_of_nonneg_left hJ (by positivity)
    linarith
  have h2 : ((d : ℝ) / hd) ^ q ≤ J ^ (-3 * q : ℝ) := by
    rw [Real.rpow_mul_natCast hJ0.le]
    exact pow_le_pow_left₀ (div_nonneg hd0 hhd0.le) h1 q
  have h3 : (1 + (d : ℝ)) ^ 4 ≤ J ^ (24 : ℝ) := by
    have h5 : (1 : ℝ) ≤ J ^ 5 := one_le_pow₀ hJ1
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + (d : ℝ) ≤ 2 * J ^ 5) 4).trans ?_
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul,
      show 24 = 4 + 5 * 4 by norm_num, pow_add J 4]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hJ 4) (by positivity)
  refine (mul_le_mul h2 h3 (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hJ0]
  exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)

/-- A further family outside the cutoff `J⁵`: the exponential decay beats every power. -/
lemma further_decay_far {J hd b : ℝ} {q N : ℕ} (hJ : 2 ≤ J) (hhd : 1 ≤ hd) (hb : 0 ≤ b) (hqN : q + 4 ≤ N)
    (hY : ∀ y, J ≤ y → y ^ (5 * N + 200) * Real.exp (-(b * y)) ≤ Real.exp (-b)) (d : ℕ) (hd5 : J ^ 5 < (d : ℝ)) :
    ((d : ℝ) / hd) ^ q * Real.exp (-(b * d / J ^ 4)) * (1 + (d : ℝ)) ^ 4 ≤ J ^ (-200 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set x : ℝ := 1 + d with hx
  have hx0 : 0 < x := by linarith
  set y : ℝ := x ^ ((5 : ℕ) : ℝ)⁻¹ with hy
  have hy5 : y ^ 5 = x := Real.rpow_inv_natCast_pow hx0.le (by norm_num)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have hJy : J ≤ y := le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) hy0 (by linarith [hy5])
  have hy1 : 1 ≤ y := by linarith
  have hy00 : 0 < y := by linarith
  have h1 : ((d : ℝ) / hd) ^ q * x ^ 4 ≤ y ^ (5 * N) := by
    have h2 : (d : ℝ) / hd ≤ x := (div_le_self hd0 hhd).trans (by linarith)
    rw [pow_mul, hy5]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hd0 (by linarith)) h2 q) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) hqN
  have h3 : b * (y - 1) ≤ b * d / J ^ 4 := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    have h4 : J ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hJ0.le hJy 4
    have h5 : (y - 1) * J ^ 4 ≤ (y - 1) * y ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : 1 ≤ y ^ 4 := one_le_pow₀ hy1
    have h7 : (y - 1) * y ^ 4 = y ^ 5 - y ^ 4 := by ring
    linarith
  have h8 : Real.exp (-(b * d / J ^ 4)) ≤ Real.exp b * Real.exp (-(b * y)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h9 : y ^ (5 * N) * (Real.exp b * Real.exp (-(b * y))) ≤ J ^ (-200 : ℝ) := by
    have h10 : y ^ (5 * N) * (Real.exp b * Real.exp (-(b * y))) * y ^ 200 ≤ 1 := by
      calc y ^ (5 * N) * (Real.exp b * Real.exp (-(b * y))) * y ^ 200
          = Real.exp b * (y ^ (5 * N + 200) * Real.exp (-(b * y))) := by
            rw [pow_add]
            ring
        _ ≤ Real.exp b * Real.exp (-b) := mul_le_mul_of_nonneg_left (hY y hJy) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h11 : J ^ 200 ≤ y ^ 200 := pow_le_pow_left₀ hJ0.le hJy 200
    rw [Real.rpow_neg hJ0.le, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div,
      le_div_iff₀ (pow_pos hJ0 _)]
    refine le_trans (mul_le_mul_of_nonneg_left h11 ?_) h10
    exact mul_nonneg (pow_nonneg hy0 _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc ((d : ℝ) / hd) ^ q * Real.exp (-(b * d / J ^ 4)) * x ^ 4
      = (((d : ℝ) / hd) ^ q * x ^ 4) * Real.exp (-(b * d / J ^ 4)) := by ring
    _ ≤ y ^ (5 * N) * (Real.exp b * Real.exp (-(b * y))) :=
        mul_le_mul h1 h8 (Real.exp_pos _).le (pow_nonneg hy0 _)
    _ ≤ J ^ (-200 : ℝ) := h9

/-- The threshold needed by `further_decay_far`. -/
lemma eventually_pow_mul_exp {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∀ᶠ J : ℝ in atTop, ∀ y, J ≤ y → y ^ m * Real.exp (-(b * y)) ≤ Real.exp (-b) := by
  have h : ∀ᶠ y : ℝ in atTop, y ^ m * Real.exp (-(b * y)) ≤ Real.exp (-b) := by
    filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) b hb).eventually_le_const
      (Real.exp_pos (-b))] with y hy
    rwa [Real.rpow_natCast, neg_mul] at hy
  exact eventually_forall_ge_atTop.2 h

end QD.ContinuationInitial
