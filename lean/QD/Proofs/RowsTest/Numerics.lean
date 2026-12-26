module

public import QD.Proofs.RowsTest.Path

/-!
# Lemma 18.6, the numbers

With `J = e^{l_J}`, `r = e^{l_r}`, `r ≥ J^{200}` and `J^{-ν₁} ≤ r²η`:

* `drift_num`: `r^{-2} τ_b · driftBd ≤ J^{-0.2}` (the drift integral over the last interval);
* `var_num`: `varBd · τ_b ≤ (x J^{-19.3})²` with `x = r²J^{-0.2}/2` (so the exponential martingale bound is
  `4 exp(-J^{38.6}/2)`);
* `count_num`: `count · 4 exp(-J^{38.6}/2) ≤ 4 r^{-3}` for the size of the union bound.

Every quantity is written `exp` of a linear form in `l_r, l_J`, and the exponents are compared by `linarith`.
-/

public section

namespace QD.RowsTest

open Real

lemma sqrt_exp (t : ℝ) : √(exp t) = exp (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf

lemma exp_pow_two (t : ℝ) : exp t ^ 2 = exp (t + t) := by rw [sq, ← Real.exp_add]

lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

lemma add_one_le_exp_succ {t : ℝ} (ht : 0 ≤ t) : exp t + 1 ≤ exp (t + 1) := by
  rw [Real.exp_add]
  nlinarith [Real.one_le_exp ht, two_le_exp_one]

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) two_le_exp_one n

variable {C lr lJ ν₀ ν₁ ν₂ η : ℝ}

/-- The factor bounds, as exponentials of linear forms. -/
lemma factor_bounds (hlJ : 0 ≤ lJ) (hr : 200 * lJ ≤ lr) (hη : 0 < η)
    (hlo : exp lJ ^ (-ν₁) ≤ exp lr ^ 2 * η) (hτ : 0 ≤ lastTau (exp lr) (exp lJ) ν₂ η)
    (hν₀ : 0 ≤ ν₀) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) :
    0 ≤ hEta η ∧ hEta η ≤ exp (lr + lJ * (ν₁ / 2)) ∧
      lastTau (exp lr) (exp lJ) ν₂ η ≤ exp ((lr + lJ * -ν₂) * -2) ∧
      lastLength (exp lr) (exp lJ) ν₂ ^ (-0.1 : ℝ) = exp ((lr + lJ * -ν₂) * -0.1) ∧
      0 ≤ factorQ (exp lr) (exp lJ) ν₀ ν₂ η ∧
      factorQ (exp lr) (exp lJ) ν₀ ν₂ η ≤ exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2) ∧
      0 ≤ fl2 (exp lr) (exp lJ ^ ν₁) ∧ fl2 (exp lr) (exp lJ ^ ν₁) ≤ exp ((5 + 3 * lr + 5 * (lJ * ν₁)) / 2) := by
  have hlr : 0 ≤ lr := by linarith
  have hL : lastLength (exp lr) (exp lJ) ν₂ = exp (lr + lJ * -ν₂) := by
    unfold lastLength; rw [← Real.exp_mul, ← Real.exp_add]
  have hτle : lastTau (exp lr) (exp lJ) ν₂ η ≤ exp ((lr + lJ * -ν₂) * -2) := by
    unfold lastTau; rw [hL, ← Real.exp_mul]; linarith
  have hinv : 1 / η ≤ exp (lr + lr + lJ * ν₁) := by
    rw [div_le_iff₀ hη]
    rw [← Real.exp_mul, exp_pow_two] at hlo
    calc (1 : ℝ) = exp (lJ * ν₁) * exp (lJ * -ν₁) := by rw [← Real.exp_add]; simp
      _ ≤ exp (lJ * ν₁) * (exp (lr + lr) * η) := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add (lr + lr)]; ring
  have ha0 : 0 ≤ aBd (exp lJ) ν₀ η := by unfold aBd; positivity
  have ha : aBd (exp lJ) ν₀ η ≤ exp (lJ * ν₀ + 1) * exp (lr + lr + lJ * ν₁) := by
    unfold aBd
    rw [div_eq_mul_one_div]
    refine mul_le_mul ?_ hinv (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_mul, ← Real.exp_mul]
    refine le_trans ?_ (add_one_le_exp_succ (mul_nonneg hlJ hν₀))
    gcongr
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hQ : factorQ (exp lr) (exp lJ) ν₀ ν₂ η ≤ exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2) := by
    unfold factorQ
    have h1 : lastTau (exp lr) (exp lJ) ν₂ η * aBd (exp lJ) ν₀ η ≤
        exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 1) := by
      refine (mul_le_mul hτle ha ha0 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 := add_one_le_exp_succ (t := lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 1) (by positivity)
    rw [show lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 1 + 1 = lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2 by ring] at h2
    linarith
  have hK1 : 1 ≤ exp lJ ^ ν₁ := Real.one_le_rpow (Real.one_le_exp hlJ) hν₁
  have hr1 : 1 ≤ exp lr := Real.one_le_exp hlr
  have hfl : fl2 (exp lr) (exp lJ ^ ν₁) ≤ exp ((5 + 3 * lr + 5 * (lJ * ν₁)) / 2) := by
    unfold fl2
    rw [← sqrt_exp]
    apply Real.sqrt_le_sqrt
    have hK : exp lJ ^ ν₁ = exp (lJ * ν₁) := by rw [← Real.exp_mul]
    rw [hK] at hK1 ⊢
    have h3 : 2 * (exp lr * exp (lJ * ν₁)) + 1 ≤ 3 * (exp lr * exp (lJ * ν₁)) := by nlinarith
    have h27 : (27 : ℝ) ≤ exp 5 := by
      have := two_pow_le_exp 5
      norm_num at this ⊢; linarith
    calc exp (lJ * ν₁) ^ 2 * (2 * (exp lr * exp (lJ * ν₁)) + 1) ^ 3
        ≤ exp (lJ * ν₁) ^ 2 * (3 * (exp lr * exp (lJ * ν₁))) ^ 3 := by gcongr
      _ = 27 * (exp lr ^ 3 * exp (lJ * ν₁) ^ 5) := by ring
      _ ≤ exp 5 * (exp lr ^ 3 * exp (lJ * ν₁) ^ 5) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
  have hE := hEta_le (Real.exp_pos lr) (Real.exp_pos lJ) hlo
  rw [← Real.exp_mul, ← Real.exp_add] at hE
  refine ⟨Real.rpow_nonneg hη.le _, hE, hτle, by rw [hL, ← Real.exp_mul], ?_, hQ, Real.sqrt_nonneg _, hfl⟩
  unfold factorQ; positivity

/-- **The drift over the last interval**: `r^{-2} τ_b driftBd ≤ J^{-0.2}`. -/
lemma drift_num (hC : 1 ≤ C) (hlJ : 2 * Real.log C + 20 ≤ lJ) (hr : 200 * lJ ≤ lr) (hη : 0 < η)
    (hlo : exp lJ ^ (-ν₁) ≤ exp lr ^ 2 * η) (hτ : 0 ≤ lastTau (exp lr) (exp lJ) ν₂ η)
    (hν₀ : 0 ≤ ν₀) (hν₀' : ν₀ ≤ 1 / 100) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 1 / 1000) (hν₂ : 0 ≤ ν₂)
    (hν₂' : ν₂ ≤ 1 / 1000) :
    (exp lr ^ 2)⁻¹ * (lastTau (exp lr) (exp lJ) ν₂ η * driftBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η) ≤
      exp lJ ^ (-0.2 : ℝ) := by
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlJ0 : 0 ≤ lJ := by linarith
  obtain ⟨hE0, hE, hτle, hL01, hQ0, hQ, hF0, hF⟩ := factor_bounds hlJ0 hr hη hlo hτ hν₀ hν₁ hν₂
  have hCe : C = exp (Real.log C) := (Real.exp_log (by linarith)).symm
  have hJ0 : exp lJ ^ ν₀ + 1 ≤ exp (lJ * ν₀ + 1) := by
    rw [← Real.exp_mul]; exact add_one_le_exp_succ (mul_nonneg hlJ0 hν₀)
  have hJ1 : exp lJ ^ ν₁ = exp (lJ * ν₁) := by rw [← Real.exp_mul]
  have hsq : √(hEta η) ≤ exp ((lr + lJ * (ν₁ / 2)) / 2) := by rw [← sqrt_exp]; exact Real.sqrt_le_sqrt hE
  have h2 : hEta η ^ 2 ≤ exp ((lr + lJ * (ν₁ / 2)) + (lr + lJ * (ν₁ / 2))) := by
    rw [← exp_pow_two]; exact pow_le_pow_left₀ hE0 hE 2
  have h37 : hEta η ^ (3.7 : ℝ) ≤ exp ((lr + lJ * (ν₁ / 2)) * 3.7) := by
    rw [Real.exp_mul]; exact Real.rpow_le_rpow hE0 hE (by norm_num)
  have hD : driftBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η ≤
      exp (lJ * ν₀ + 1) * (exp (Real.log C) * exp ((lr + lJ * (ν₁ / 2)) / 2)) *
        ((exp (Real.log C) * exp ((lr + lJ * -ν₂) * -0.1) * exp ((lr + lJ * (ν₁ / 2)) + (lr + lJ * (ν₁ / 2)))) *
          (exp ((5 + 3 * lr + 5 * (lJ * ν₁)) / 2) * exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2))) +
      exp (Real.log C) * exp ((lr + lJ * (ν₁ / 2)) * 3.7) *
        (exp (lJ * ν₁) * exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2)) := by
    unfold driftBd
    rw [hL01, hJ1]
    rw [hJ1] at hF hF0
    rw [← hCe]
    gcongr
  have hτ' : (exp lr ^ 2)⁻¹ * lastTau (exp lr) (exp lJ) ν₂ η ≤ exp (-(lr + lr)) * exp ((lr + lJ * -ν₂) * -2) := by
    rw [exp_pow_two, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left hτle (Real.exp_pos _).le
  have hDnn : 0 ≤ driftBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η := by
    unfold driftBd
    rw [hL01]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (pow_nonneg hE0 2)) (mul_nonneg hF0 hQ0)))
      (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hE0 _)) (mul_nonneg (by positivity) hQ0))
  have hDle := mul_le_mul hτ' hD hDnn (by positivity)
  simp only [← Real.exp_add, mul_add] at hDle
  rw [← Real.exp_mul]
  have hν₀l : lJ * ν₀ ≤ lJ / 100 := by nlinarith
  have hν₁l : lJ * ν₁ ≤ lJ / 1000 := by nlinarith
  have hν₂l : lJ * ν₂ ≤ lJ / 1000 := by nlinarith
  have h0₀ : 0 ≤ lJ * ν₀ := mul_nonneg hlJ0 hν₀
  have h0₁ : 0 ≤ lJ * ν₁ := mul_nonneg hlJ0 hν₁
  have h0₂ : 0 ≤ lJ * ν₂ := mul_nonneg hlJ0 hν₂
  have e1 : exp (-(lr + lr) + (lr + lJ * -ν₂) * -2 + (lJ * ν₀ + 1 + (Real.log C + (lr + lJ * (ν₁ / 2)) / 2) +
      (Real.log C + (lr + lJ * -ν₂) * -0.1 + (lr + lJ * (ν₁ / 2) + (lr + lJ * (ν₁ / 2))) +
        ((5 + 3 * lr + 5 * (lJ * ν₁)) / 2 + (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2))))) ≤ exp (lJ * -0.2 + -1) :=
    Real.exp_le_exp.2 (by linarith)
  have e2 : exp (-(lr + lr) + (lr + lJ * -ν₂) * -2 + (Real.log C + (lr + lJ * (ν₁ / 2)) * 3.7 +
      (lJ * ν₁ + (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2)))) ≤ exp (lJ * -0.2 + -1) :=
    Real.exp_le_exp.2 (by linarith)
  have e3 : exp (lJ * -0.2 + -1) + exp (lJ * -0.2 + -1) ≤ exp (lJ * -0.2) := by
    rw [Real.exp_add (lJ * -0.2) (-1), Real.exp_neg]
    have h := two_le_exp_one
    have hp := Real.exp_pos (lJ * -0.2)
    rw [← two_mul, ← mul_assoc, mul_comm 2, mul_assoc]
    refine mul_le_of_le_one_right hp.le ?_
    rw [mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith
  calc _ = (exp lr ^ 2)⁻¹ * lastTau (exp lr) (exp lJ) ν₂ η * driftBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η := by ring
    _ ≤ _ := hDle
    _ ≤ _ := add_le_add e1 e2
    _ ≤ _ := e3

/-- **The variance over the last interval**: `varBd τ_b ≤ (x J^{-19.3})²`, `x = r²J^{-0.2}/2`. -/
lemma var_num (hC : 1 ≤ C) (hlJ : 2 * Real.log C + 20 ≤ lJ) (hr : 200 * lJ ≤ lr) (hη : 0 < η)
    (hlo : exp lJ ^ (-ν₁) ≤ exp lr ^ 2 * η) (hτ : 0 ≤ lastTau (exp lr) (exp lJ) ν₂ η)
    (hν₀ : 0 ≤ ν₀) (hν₀' : ν₀ ≤ 1 / 100) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 1 / 1000) (hν₂ : 0 ≤ ν₂)
    (hν₂' : ν₂ ≤ 1 / 1000) :
    varBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η * lastTau (exp lr) (exp lJ) ν₂ η ≤
      (exp lr ^ 2 * exp lJ ^ (-0.2 : ℝ) / 2 * exp lJ ^ (-19.3 : ℝ)) ^ 2 := by
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlJ0 : 0 ≤ lJ := by linarith
  obtain ⟨hE0, hE, hτle, -, hQ0, hQ, hF0, hF⟩ := factor_bounds hlJ0 hr hη hlo hτ hν₀ hν₁ hν₂
  have hCe : C = exp (Real.log C) := (Real.exp_log (by linarith)).symm
  have h28 : hEta η ^ (2.8 : ℝ) ≤ exp ((lr + lJ * (ν₁ / 2)) * 2.8) := by
    rw [Real.exp_mul]; exact Real.rpow_le_rpow hE0 hE (by norm_num)
  have hV : varBd C (exp lr) (exp lJ) ν₀ ν₁ ν₂ η * lastTau (exp lr) (exp lJ) ν₂ η ≤
      exp (Real.log C) * exp ((lr + lJ * (ν₁ / 2)) * 2.8) *
        (exp ((5 + 3 * lr + 5 * (lJ * ν₁)) / 2) * exp (lJ * (2 * ν₂) + lJ * ν₀ + lJ * ν₁ + 2)) ^ 2 *
          exp ((lr + lJ * -ν₂) * -2) := by
    unfold varBd
    rw [← hCe]
    gcongr
  simp only [← Real.exp_add] at hV
  rw [exp_pow_two] at hV
  simp only [← Real.exp_add] at hV
  have hR : exp (4 * lr - 39 * lJ - 2) ≤ (exp lr ^ 2 * exp lJ ^ (-0.2 : ℝ) / 2 * exp lJ ^ (-19.3 : ℝ)) ^ 2 := by
    rw [← Real.exp_mul, ← Real.exp_mul, exp_pow_two]
    have h4 : (4 : ℝ) ≤ exp 2 := by exact_mod_cast two_pow_le_exp 2
    have e : (exp (lr + lr) * exp (lJ * -0.2) / 2 * exp (lJ * -19.3)) ^ 2 =
        exp (4 * lr - 39 * lJ) / 4 := by
      have : exp (4 * lr - 39 * lJ) = exp (lr + lr) * exp (lr + lr) * (exp (lJ * -0.2) * exp (lJ * -0.2)) *
          (exp (lJ * -19.3) * exp (lJ * -19.3)) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [e, Real.exp_sub _ 2, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
    exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  refine hV.trans (le_trans ?_ hR)
  have hν₀l : lJ * ν₀ ≤ lJ / 100 := by nlinarith
  have hν₁l : lJ * ν₁ ≤ lJ / 1000 := by nlinarith
  have hν₂l : lJ * ν₂ ≤ lJ / 1000 := by nlinarith
  have h0₂ : 0 ≤ lJ * ν₂ := mul_nonneg hlJ0 hν₂
  exact Real.exp_le_exp.2 (by linarith)

/-- **The size of the union bound**: `1024 r^{4k+24} 9^{4M} · 4 exp(-1/(2 (J^{-19.3})²)) ≤ 4 r^{-3}`. -/
lemma count_num {J r B : ℝ} {k M : ℕ} (hJ : 40 ≤ J) (hlog : 200 * B * (4 * k + 27) * Real.log J ≤ J)
    (hr1 : 1 ≤ r) (hrB : r < J ^ (200 * B)) (hM : (M : ℝ) ≤ J) :
    1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) * (4 * exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2)))) ≤ 4 * r ^ (-3 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := by linarith
  have hlr : Real.log r ≤ 200 * B * Real.log J := by
    have := Real.log_lt_log hr0 hrB
    rw [Real.log_rpow hJ0] at this; exact this.le
  have hlJ : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have h1 : r ^ (4 * k + 27) ≤ exp J := by
    rw [← Real.exp_log hr0, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have := Real.log_nonneg hr1
    nlinarith
  have h2 : (9 : ℝ) ^ (4 * M) ≤ exp (16 * J) := by
    calc (9 : ℝ) ^ (4 * M) ≤ 16 ^ (4 * M) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (16 * M) := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
      _ ≤ exp ((16 * M : ℕ) : ℝ) := two_pow_le_exp _
      _ ≤ exp (16 * J) := Real.exp_le_exp.2 (by push_cast; linarith)
  have h3 : (1024 : ℝ) ≤ exp 10 := by
    have := two_pow_le_exp 10
    norm_num at this ⊢; linarith
  have h4 : exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))) ≤ exp (-(20 * J)) := by
    apply Real.exp_le_exp.2
    have ha : J ^ (-19.3 : ℝ) ≤ J⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have ha0 : 0 < J ^ (-19.3 : ℝ) := Real.rpow_pos_of_pos hJ0 _
    have hb : 1 / (2 * J⁻¹ ^ 2) ≤ 1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hc : 1 / (2 * J⁻¹ ^ 2) = J ^ 2 / 2 := by field_simp
    rw [hc] at hb
    nlinarith
  rw [Real.rpow_neg hr0.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr3 : 0 < r ^ 3 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hr3]
  have key : r ^ 3 * (1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) * exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2)))) ≤ 1 := by
    calc _ = 1024 * r ^ (4 * k + 27) * 9 ^ (4 * M) * exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))) := by ring
      _ ≤ exp 10 * exp J * exp (16 * J) * exp (-(20 * J)) := by gcongr
      _ = exp (10 - 3 * J) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [key]

/-- `drift_num` for `r, J` themselves. -/
lemma drift_num' {r J : ℝ} (hC : 1 ≤ C) (hJ : 1 ≤ J) (hlJ : 2 * Real.log C + 20 ≤ Real.log J)
    (hr : J ^ (200 : ℝ) ≤ r) (hη : 0 < η) (hlo : J ^ (-ν₁) ≤ r ^ 2 * η) (hτ : 0 ≤ lastTau r J ν₂ η)
    (hν₀ : 0 ≤ ν₀) (hν₀' : ν₀ ≤ 1 / 100) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 1 / 1000) (hν₂ : 0 ≤ ν₂)
    (hν₂' : ν₂ ≤ 1 / 1000) :
    (r ^ 2)⁻¹ * (lastTau r J ν₂ η * driftBd C r J ν₀ ν₁ ν₂ η) ≤ J ^ (-0.2 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hrl : 200 * Real.log J ≤ Real.log r := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hJ0 _) hr
    rwa [Real.log_rpow hJ0] at this
  rw [← Real.exp_log hr0, ← Real.exp_log hJ0] at hlo hτ ⊢
  exact drift_num hC hlJ hrl hη hlo hτ hν₀ hν₀' hν₁ hν₁' hν₂ hν₂'

/-- `var_num` for `r, J` themselves. -/
lemma var_num' {r J : ℝ} (hC : 1 ≤ C) (hJ : 1 ≤ J) (hlJ : 2 * Real.log C + 20 ≤ Real.log J)
    (hr : J ^ (200 : ℝ) ≤ r) (hη : 0 < η) (hlo : J ^ (-ν₁) ≤ r ^ 2 * η) (hτ : 0 ≤ lastTau r J ν₂ η)
    (hν₀ : 0 ≤ ν₀) (hν₀' : ν₀ ≤ 1 / 100) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 1 / 1000) (hν₂ : 0 ≤ ν₂)
    (hν₂' : ν₂ ≤ 1 / 1000) :
    varBd C r J ν₀ ν₁ ν₂ η * lastTau r J ν₂ η ≤ (r ^ 2 * J ^ (-0.2 : ℝ) / 2 * J ^ (-19.3 : ℝ)) ^ 2 := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hrl : 200 * Real.log J ≤ Real.log r := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hJ0 _) hr
    rwa [Real.log_rpow hJ0] at this
  rw [← Real.exp_log hr0, ← Real.exp_log hJ0] at hlo hτ ⊢
  exact var_num hC hlJ hrl hη hlo hτ hν₀ hν₀' hν₁ hν₁' hν₂ hν₂'

/-- `s_b ≤ 1` for `r²η ≤ J^{ν₁}` and `ν₁ ≤ 2ν₂`. -/
lemma lastTime_le_one {r J : ℝ} (hr : 0 < r) (hJ : 1 ≤ J) (hν : ν₁ ≤ 2 * ν₂) (hhi : r ^ 2 * η ≤ J ^ ν₁) :
    lastTime r J ν₂ η ≤ 1 := by
  have hJ0 : 0 < J := by linarith
  unfold lastTime lastTau lastLength
  have e : (r * J ^ (-ν₂)) ^ (-2 : ℝ) = (r ^ 2)⁻¹ * J ^ (2 * ν₂) := by
    rw [Real.mul_rpow hr.le (Real.rpow_nonneg hJ0.le _), ← Real.rpow_mul hJ0.le, Real.rpow_neg hr.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [e]
  have h1 : J ^ ν₁ ≤ J ^ (2 * ν₂) := Real.rpow_le_rpow_of_exponent_le hJ hν
  have h2 : η ≤ (r ^ 2)⁻¹ * J ^ (2 * ν₂) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  linarith

end QD.RowsTest
