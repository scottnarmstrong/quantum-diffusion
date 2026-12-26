module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 19.7: the exponents

The ladder `ν_h(i+1) = 100 (k_max+1) ν_h(i)` and
`(2ν'' - 2ν' - 7ν_e)(|𝒜| + 3/4) - 2ν'' |𝒜| > ν''`, with the constants of ((19.5)) and of the net absorbed into
powers of `J` (`net_term_le`; here `9 ν_e` in place of `7 ν_e`).
-/

@[expose] public section

namespace QD.M14Hopping

/-- **The union bound over one net**: the number of net points times the bound for one of them. -/
lemma net_term_le {J νe ν ν' cstar D' Ncard : ℝ} {M a K n : ℕ} (hJ : 1 ≤ J) (hνe : 0 < νe) (hν : 200 * νe ≤ ν)
    (hν' : ν' = 100 * (K + 1) * ν) (ha : 1 ≤ a) (haK : a ≤ K) (hM : 1 ≤ M) (hD : D' ≤ M * ν) (hc : 0 < cstar)
    (hX : 8 * Real.exp 1 / cstar + 9 ≤ J ^ νe) (hn2 : 4 * (a * M) + 3 * M ≤ 4 * n)
    (hN : Ncard ≤ (1 + 2 / J ^ (-ν')) ^ (2 * (a * M))) :
    Ncard * (Real.exp 1 * J ^ (-(2 * ν') + 7 * νe) / (n * (cstar * J ^ (-(2 * ν)) / (8 * M) * J ^ (-νe)))) ^ n ≤
      J ^ (-D') := by
  have hJ0 : 0 < J := by linarith
  have hK : (1 : ℝ) ≤ (K : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg K)
  have hν0 : 0 < ν := by linarith
  have hνν' : ν ≤ ν' := by
    rw [hν']
    exact le_mul_of_one_le_left hν0.le (by linarith)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haKR : (a : ℝ) ≤ K := by exact_mod_cast haK
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnM : M ≤ n := by
    have : M ≤ a * M := Nat.le_mul_of_pos_left M ha
    omega
  have hnMR : (M : ℝ) ≤ n := by exact_mod_cast hnM
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2R : (M : ℝ) * (a + 3 / 4) ≤ n := by
    have : (4 : ℝ) * (a * M) + 3 * M ≤ 4 * n := by exact_mod_cast hn2
    linarith
  set γ : ℝ := 2 * ν' - 2 * ν - 9 * νe with hγ
  have hγ0 : 0 ≤ γ := by
    have h1 : 100 * ν ≤ ν' := by
      rw [hν']
      nlinarith
    linarith
  have hce : 0 < 8 * Real.exp 1 / cstar := div_pos (mul_pos (by norm_num) (Real.exp_pos 1)) hc
  have hX1 : 8 * Real.exp 1 / cstar ≤ J ^ νe := by linarith
  have hX2 : 9 ≤ J ^ νe := by linarith
  set β := Real.exp 1 * J ^ (-(2 * ν') + 7 * νe) / (n * (cstar * J ^ (-(2 * ν)) / (8 * M) * J ^ (-νe))) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβγ : β ≤ J ^ (-γ) := by
    have e : β = 8 * Real.exp 1 / cstar * ((M : ℝ) / n) * J ^ (-γ - νe) := by
      have h1 : J ^ (-γ - νe) = J ^ (-(2 * ν') + 7 * νe) / (J ^ (-(2 * ν)) * J ^ (-νe)) := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_sub hJ0, hγ]
        congr 1
        ring
      have h2 : 0 < J ^ (-(2 * ν)) := Real.rpow_pos_of_pos hJ0 _
      have h3 : 0 < J ^ (-νe) := Real.rpow_pos_of_pos hJ0 _
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      rw [hβ, h1]
      field_simp
    have h1 : (M : ℝ) / n ≤ 1 := (div_le_one hn0).2 hnMR
    have h2 : 8 * Real.exp 1 / cstar * ((M : ℝ) / n) ≤ J ^ νe :=
      (mul_le_of_le_one_right hce.le h1).trans hX1
    rw [e]
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
    rw [← Real.rpow_add hJ0]
    congr 1
    ring
  have hpow : β ^ n ≤ J ^ (-γ * (M * (a + 3 / 4))) := by
    refine (pow_le_pow_left₀ hβ0 hβγ n).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hJ ?_
    have := mul_le_mul_of_nonneg_left hn2R hγ0
    linarith
  have hcard : Ncard ≤ J ^ ((2 * ν' + νe) * (a * M)) := by
    have h1 : 1 ≤ J ^ ν' := Real.one_le_rpow hJ (by linarith)
    have h2 : 1 + 2 / J ^ (-ν') ≤ 3 * J ^ ν' := by
      rw [Real.rpow_neg hJ0.le, div_inv_eq_mul]
      linarith
    have h3 : (1 + 2 / J ^ (-ν')) ^ 2 ≤ J ^ (2 * ν' + νe) := by
      have h4 : 0 ≤ 1 + 2 / J ^ (-ν') := by positivity
      refine (pow_le_pow_left₀ h4 h2 2).trans ?_
      have e : J ^ (2 * ν' + νe) = (J ^ ν') ^ 2 * J ^ νe := by
        rw [Real.rpow_add hJ0, mul_comm 2 ν', Real.rpow_mul hJ0.le, Real.rpow_two]
      rw [e, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    refine hN.trans ?_
    rw [pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h3 (a * M)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, Nat.cast_mul]
  have hexp : (2 * ν' + νe) * (a * M) + -γ * (M * (a + 3 / 4)) ≤ -D' := by
    have h1 : (2 * ν' + νe) * a - γ * (a + 3 / 4) ≤ -ν' := by
      have e : (2 * ν' + νe) * a - γ * (a + 3 / 4) = νe * a + (2 * ν + 9 * νe) * (a + 3 / 4) - 3 / 2 * ν' := by
        rw [hγ]
        ring
      have h2 : νe * a ≤ ν / 200 * K := mul_le_mul (by linarith) haKR (by positivity) (by positivity)
      have h3 : (2 * ν + 9 * νe) * (a + 3 / 4) ≤ (409 / 200 * ν) * (K + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      rw [e, hν']
      nlinarith [mul_nonneg hν0.le (Nat.cast_nonneg (α := ℝ) K)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M)
    have h3 := mul_le_mul_of_nonneg_left hνν' (Nat.cast_nonneg (α := ℝ) M)
    linarith
  refine (mul_le_mul hcard hpow (pow_nonneg hβ0 n) (Real.rpow_nonneg hJ0.le _)).trans ?_
  rw [← Real.rpow_add hJ0]
  exact Real.rpow_le_rpow_of_exponent_le hJ hexp

end QD.M14Hopping
