module

public import QD.Proofs.ContinuationLocal.Levels

/-!
# Lemma 11.3: the numbers of the first approximation

Step 3-4 at the scale `h₀`: with the width `w = h₀^{1 + 2·10⁻⁷}` the polynomial block bound
`𝖻(h_d/|x-y|_∞)^{q_*}`, `h_d ≤ h₀^{1 + 10⁻⁷}`, gives the precision `h₀^{-111000}`, and the final radius is below `n'/100`,
`n' = h₀^{1 + 10⁻⁶}`, for `h₀` large.
-/

@[expose] public section

open Filter Topology

namespace QD.ContinuationLocal

/-- The numbers of the first approximation, for `h₀ = x` large. -/
theorem near_numbers (C K Cd Cgrid : ℝ) (hK : 0 < K) (q : ℕ)
    (hq : 10 ^ 14 ≤ q) :
    ∃ H : ℝ, 8 ≤ H ∧ C ≤ H ∧ ∀ x : ℝ, H ≤ x →
      (∀ b hd : ℝ, 0 ≤ b → b ≤ 2 * x → 0 < hd → hd ≤ 2 * x * (Cd + (2 * x) ^ (1 / 10 ^ 8 : ℝ)) →
        864 * b * hd ^ 4 * (hd / x ^ ((1 : ℝ) + 2 / 10 ^ 7)) ^ (q - 4) ≤ x ^ 5 * x ^ (-(111000 : ℝ))) ∧
      32 * (2 * (111000 * Real.log x * K) + 5) ^ 2 * (x ^ ((1 : ℝ) + 2 / 10 ^ 7) + 1) + 5 * (2 * Cgrid * x) ≤
        x ^ ((1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) / 100 := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 10 ^ 7 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; norm_num
  have A1 := ev_mul_rpow_le (4 * Cd) (a := 0) (b := e) he0
  have A2 := ev_mul_rpow_le 4 (a := 2 / 10 ^ 8) (b := e) (by rw [he]; norm_num)
  have A3 := ev_mul_rpow_le 1728 (a := 5 + 4 * e - 10 ^ 6) (b := 5 - 111000) (by rw [he]; norm_num)
  have A4 := ev_log_le (c := 1 / (444000 * K)) (a := e) (by positivity) he0
  have A5 := ev_mul_rpow_le 10 (a := 0) (b := e) he0
  have A6 := ev_mul_rpow_le 12800 (a := 1 + 4 * e) (b := (1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) (by rw [he]; norm_num)
  have A7 := ev_mul_rpow_le (2000 * Cgrid) (a := 1) (b := (1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (A1.and (A2.and (A3.and (A4.and (A5.and (A6.and A7))))))
  refine ⟨max a (max 8 C), (le_max_right _ _).trans' (le_max_left _ _), (le_max_right _ _).trans' (le_max_right _ _),
    fun x hx => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha x ((le_max_left _ _).trans hx)
  have hx8 : 8 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  rw [Real.rpow_zero, mul_one] at a1 a5
  rw [Real.rpow_one] at a7
  have hxe1 : 1 ≤ x ^ e := Real.one_le_rpow hx1 he0.le
  refine ⟨fun b hd hb0 hb hd0 hdle => ?_, ?_⟩
  · -- `h_d ≤ x^{1+e}`
    have h2x : (2 * x) ^ (1 / 10 ^ 8 : ℝ) ≤ x ^ (2 / 10 ^ 8 : ℝ) := by
      have h1 : (2 * x) ^ (1 / 10 ^ 8 : ℝ) ≤ (x ^ (2 : ℝ)) ^ (1 / 10 ^ 8 : ℝ) := by
        refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
        rw [Real.rpow_two]
        nlinarith
      rw [← Real.rpow_mul hx0.le] at h1
      convert h1 using 2
      norm_num
    have hhd : hd ≤ x ^ (1 + e) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
      have : 2 * (Cd + (2 * x) ^ (1 / 10 ^ 8 : ℝ)) ≤ x ^ e := by
        generalize (2 * x) ^ (1 / 10 ^ 8 : ℝ) = A at h2x ⊢
        generalize x ^ (2 / 10 ^ 8 : ℝ) = B at h2x a2
        linarith
      calc hd ≤ 2 * x * (Cd + (2 * x) ^ (1 / 10 ^ 8 : ℝ)) := hdle
        _ = x * (2 * (Cd + (2 * x) ^ (1 / 10 ^ 8 : ℝ))) := by ring
        _ ≤ x * x ^ e := mul_le_mul_of_nonneg_left this hx0.le
    have hw : x ^ ((1 : ℝ) + 2 / 10 ^ 7) = x ^ (1 + 2 * e) := by rw [he]; norm_num
    rw [hw]
    have hwpos : 0 < x ^ (1 + 2 * e) := Real.rpow_pos_of_pos hx0 _
    have hr : hd / x ^ (1 + 2 * e) ≤ x ^ (-e) := by
      rw [div_le_iff₀ hwpos, ← Real.rpow_add hx0]
      convert hhd using 2
      ring
    have hq4 : (10 ^ 6 : ℝ) ≤ e * ((q - 4 : ℕ) : ℝ) := by
      have h1 : 99999999999996 ≤ q - 4 := by omega
      have h2 : (99999999999996 : ℝ) ≤ ((q - 4 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [he]
      linarith
    have hT : (hd / x ^ (1 + 2 * e)) ^ (q - 4) ≤ x ^ (-(10 ^ 6 : ℝ)) := by
      refine (pow_le_pow_left₀ (div_nonneg hd0.le hwpos.le) hr _).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hd4 : hd ^ 4 ≤ x ^ (4 + 4 * e) := by
      refine (pow_le_pow_left₀ hd0.le hhd 4).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    have hT0 : 0 ≤ (hd / x ^ (1 + 2 * e)) ^ (q - 4) := pow_nonneg (div_nonneg hd0.le hwpos.le) _
    calc 864 * b * hd ^ 4 * (hd / x ^ (1 + 2 * e)) ^ (q - 4)
        ≤ 864 * (2 * x) * x ^ (4 + 4 * e) * x ^ (-(10 ^ 6 : ℝ)) := by
          gcongr
      _ = 1728 * (x ^ (1 : ℝ) * x ^ (4 + 4 * e) * x ^ (-(10 ^ 6 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 1728 * x ^ (5 + 4 * e - 10 ^ 6) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
      _ ≤ x ^ (5 - 111000 : ℝ) := a3
      _ = x ^ 5 * x ^ (-(111000 : ℝ)) := by
          rw [show (5 : ℝ) - 111000 = (5 : ℕ) + -(111000 : ℝ) by norm_num, Real.rpow_add hx0, Real.rpow_natCast]
  · have hL : 2 * (111000 * Real.log x * K) + 5 ≤ x ^ e := by
      have h1 : 2 * (111000 * Real.log x * K) ≤ x ^ e / 2 := by
        have := mul_le_mul_of_nonneg_left a4 (by positivity : (0 : ℝ) ≤ 222000 * K)
        have e1 : 222000 * K * (1 / (444000 * K) * x ^ e) = x ^ e / 2 := by field_simp; ring
        linarith
      linarith
    have hL0 : 0 ≤ 2 * (111000 * Real.log x * K) + 5 := by
      have := Real.log_nonneg hx1
      positivity
    have hsq : (2 * (111000 * Real.log x * K) + 5) ^ 2 ≤ x ^ (2 * e) := by
      refine (pow_le_pow_left₀ hL0 hL 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      ring_nf
    have hw : x ^ ((1 : ℝ) + 2 / 10 ^ 7) = x ^ (1 + 2 * e) := by rw [he]; norm_num
    rw [hw]
    have hw1 : 1 ≤ x ^ (1 + 2 * e) := Real.one_le_rpow hx1 (by positivity)
    have h64 : 32 * (2 * (111000 * Real.log x * K) + 5) ^ 2 * (x ^ (1 + 2 * e) + 1) ≤ 64 * x ^ (1 + 4 * e) := by
      have e1 : x ^ (1 + 4 * e) = x ^ (2 * e) * x ^ (1 + 2 * e) := by rw [← Real.rpow_add hx0]; ring_nf
      rw [e1]
      have := mul_le_mul hsq (show x ^ (1 + 2 * e) + 1 ≤ 2 * x ^ (1 + 2 * e) by linarith) (by linarith)
        (Real.rpow_nonneg hx0.le _)
      nlinarith
    generalize x ^ ((1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ)) = Z at a6 a7 ⊢
    generalize x ^ (1 + 4 * e) = Y at a6 h64
    linarith

end QD.ContinuationLocal
