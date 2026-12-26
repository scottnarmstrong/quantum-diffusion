module

public import QD.Proofs.Persist.Budget
public import QD.Proofs.Persist.Upsilon
public import QD.Proofs.Persist.Count

/-!
# Persistence: the numerical choices common to the four parts (Steps 3 and 4)

Proposition 8.11. For constants `C`, `D ≥ 0`, `C_cor`, `A` fixed before `L`, and `Υ = √D L^{-1/50}`
(an upper bound of `υ^{1/2}` in both systems: `υ ≤ 2C_d L^{-2/5}` for the continuation, `υ = L^{-1/25}` with jumps), for large `L`
and every `ν₀ ∈ (0, 10⁻¹⁶]`, `R = L^{ν₀}`, `M ≥ 1` (**`eventually_part_budget`**):
* the drift error: `C R^p Υ · 2R ≤ 1/16` for `p ≤ 300` (with `∫_{s_in}^{t} h² ≤ 2 log n ≤ 2R` up to the exit);
* the variance: `2 (C R M⁻¹ Υ) R ≤ V = budgetV M L` (`integral_varCut_le` gives `∫ v ≤ 2K'R`);
* the deviations: `2x(C_cor log L + 1) ≤ 1/16`, and `16V ≤ x²`;
* the count: `cnt ≤ exp(A M L^{10⁻⁶})` events of probability `2 exp(-x²/(16V))` sum to at most `exp(-L^{4·10⁻⁵})/4`;
* `R ≤ L^{10⁻⁶}`, `R² ≤ L^{10⁻⁶}`, `C_cor log L + 1 ≤ L^{10⁻⁶}`, `1 ≤ L^{10⁻⁶}`, `2 ≤ L`.
`upsilon_le_budget`: `2 C_d L^{-2/5} ≤ (2|C_d| + 1) L^{-1/25}` and `L^{-1/25} ≤ (2|C_d|+1) L^{-1/25}`; `sqrt_rpow_budget`:
`(D L^{-1/25})^{1/2} = √D L^{-1/50}`.
-/

public section

open Filter

namespace QD.Persist

/-- `υ ≤ D L^{-1/25}` in both systems, `D = 2|C_d| + 1`. -/
lemma upsilon_le_budget {Cd L : ℝ} (hL : 1 ≤ L) :
    2 * Cd * L ^ (-(2 / 5 : ℝ)) ≤ (2 * |Cd| + 1) * L ^ (-(1 / 25 : ℝ)) ∧
      L ^ (-(1 / 25 : ℝ)) ≤ (2 * |Cd| + 1) * L ^ (-(1 / 25 : ℝ)) := by
  have hp : L ^ (-(2 / 5 : ℝ)) ≤ L ^ (-(1 / 25 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h0 : 0 ≤ L ^ (-(2 / 5 : ℝ)) := by positivity
  have h1 : 0 ≤ L ^ (-(1 / 25 : ℝ)) := by positivity
  refine ⟨?_, le_mul_of_one_le_left h1 (by linarith [abs_nonneg Cd])⟩
  calc 2 * Cd * L ^ (-(2 / 5 : ℝ)) ≤ (2 * |Cd| + 1) * L ^ (-(2 / 5 : ℝ)) := by
        gcongr
        linarith [le_abs_self Cd]
    _ ≤ (2 * |Cd| + 1) * L ^ (-(1 / 25 : ℝ)) := by gcongr

/-- `(D L^{-1/25})^{1/2} = √D L^{-1/50}`. -/
lemma sqrt_rpow_budget {D L : ℝ} (hD : 0 ≤ D) (hL : 0 < L) :
    (D * L ^ (-(1 / 25 : ℝ))) ^ (1 / 2 : ℝ) = Real.sqrt D * L ^ (-(1 / 50 : ℝ)) := by
  rw [Real.mul_rpow hD (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
  norm_num

/-- **The numerical choices of the parts.** -/
lemma eventually_part_budget (C D Ccor A : ℝ) : ∀ᶠ L in atTop, 2 ≤ L ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
    let R := M3.lengthR L ν₀
    let Υ := Real.sqrt D * L ^ (-(1 / 50 : ℝ))
    (∀ p : ℕ, p ≤ 300 → C * R ^ p * Υ * (2 * R) ≤ 1 / 16) ∧
    (∀ M : ℕ, 1 ≤ M → 2 * (C * R * (M : ℝ)⁻¹ * Υ) * R ≤ budgetV M L) ∧
    2 * budgetX L * (Ccor * Real.log L + 1) ≤ 1 / 16 ∧ (∀ M : ℕ, 1 ≤ M → 16 * budgetV M L ≤ budgetX L ^ 2) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ cnt : ℝ, cnt ≤ Real.exp (A * M * L ^ (1 / 10 ^ 6 : ℝ)) →
      cnt * (2 * Real.exp (-(budgetX L ^ 2 / (16 * budgetV M L)))) ≤ Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ))) / 4) ∧
    R ≤ L ^ (1 / 10 ^ 6 : ℝ) ∧ R ^ 2 ≤ L ^ (1 / 10 ^ 6 : ℝ) ∧ Ccor * Real.log L + 1 ≤ L ^ (1 / 10 ^ 6 : ℝ) ∧
    1 ≤ L ^ (1 / 10 ^ 6 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_mul_rpow_le (2 * |C| * Real.sqrt D) (a := 302 / 10 ^ 16 - 1 / 50) (b := 0) (by norm_num)
      (ε := 1 / 16) (by norm_num),
    eventually_mul_rpow_le (2 * |C| * Real.sqrt D) (a := 2 / 10 ^ 16 - 1 / 50) (b := -(6 / 10 ^ 5)) (by norm_num)
      (ε := 1) (by norm_num),
    eventually_dev_log Ccor, eventually_budget_le, eventually_count A, eventually_log_le Ccor]
    with L hL2 h1 h2 h3 h4 h5 h6
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  refine ⟨hL2, fun ν₀ hν0 hν => ?_⟩
  intro R Υ
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  have hR0 : 0 ≤ R := by linarith
  have hΥ0 : 0 ≤ Υ := by positivity
  have hpowR : ∀ k : ℕ, R ^ k ≤ L ^ ((k : ℝ) / 10 ^ 16) := by
    intro k
    calc R ^ k ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ k := pow_le_pow_left₀ hR0 hR k
      _ = L ^ ((k : ℝ) / 10 ^ 16) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hsmall : ∀ k : ℕ, k ≤ 302 → R ^ k ≤ L ^ (302 / 10 ^ 16 : ℝ) := by
    intro k hk
    refine (hpowR k).trans (Real.rpow_le_rpow_of_exponent_le hL1 ?_)
    have : (k : ℝ) ≤ 302 := by exact_mod_cast hk
    linarith
  have h1L : 1 ≤ L ^ (1 / 10 ^ 6 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hR6 : R ≤ L ^ (1 / 10 ^ 6 : ℝ) :=
    hR.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hR26 : R ^ 2 ≤ L ^ (1 / 10 ^ 6 : ℝ) :=
    (hpowR 2).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  refine ⟨fun p hp => ?_, fun M hM => ?_, h3, h4, h5, hR6, hR26, h6, h1L⟩
  · -- the drift error
    have hRp : R ^ (p + 1) ≤ L ^ (302 / 10 ^ 16 : ℝ) := hsmall (p + 1) (by omega)
    have e1 : C * R ^ p * Υ * (2 * R) ≤ 2 * |C| * Real.sqrt D * (R ^ (p + 1) * L ^ (-(1 / 50 : ℝ))) := by
      have : C * R ^ p * Υ * (2 * R) = 2 * C * Real.sqrt D * (R ^ (p + 1) * L ^ (-(1 / 50 : ℝ))) := by
        simp only [Υ]; ring
      rw [this]
      have : 0 ≤ Real.sqrt D * (R ^ (p + 1) * L ^ (-(1 / 50 : ℝ))) := by positivity
      nlinarith [le_abs_self C]
    refine e1.trans ?_
    have e2 : R ^ (p + 1) * L ^ (-(1 / 50 : ℝ)) ≤ L ^ (302 / 10 ^ 16 - 1 / 50 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
    have hc : 0 ≤ 2 * |C| * Real.sqrt D := by positivity
    calc 2 * |C| * Real.sqrt D * (R ^ (p + 1) * L ^ (-(1 / 50 : ℝ)))
        ≤ 2 * |C| * Real.sqrt D * L ^ (302 / 10 ^ 16 - 1 / 50 : ℝ) := mul_le_mul_of_nonneg_left e2 hc
      _ ≤ 1 / 16 * L ^ (0 : ℝ) := h1
      _ = 1 / 16 := by rw [Real.rpow_zero, mul_one]
  · -- the variance
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have e1 : 2 * (C * R * (M : ℝ)⁻¹ * Υ) * R = (M : ℝ)⁻¹ * (2 * C * Real.sqrt D * (R ^ 2 * L ^ (-(1 / 50 : ℝ)))) := by
      simp only [Υ]; ring
    rw [e1, budgetV]
    gcongr
    have e2 : R ^ 2 * L ^ (-(1 / 50 : ℝ)) ≤ L ^ (2 / 10 ^ 16 - 1 / 50 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
      exact (hpowR 2).trans_eq (by norm_num)
    have hc : 0 ≤ 2 * |C| * Real.sqrt D := by positivity
    calc 2 * C * Real.sqrt D * (R ^ 2 * L ^ (-(1 / 50 : ℝ)))
        ≤ 2 * |C| * Real.sqrt D * (R ^ 2 * L ^ (-(1 / 50 : ℝ))) := by
          have : 0 ≤ Real.sqrt D * (R ^ 2 * L ^ (-(1 / 50 : ℝ))) := by positivity
          nlinarith [le_abs_self C]
      _ ≤ 2 * |C| * Real.sqrt D * L ^ (2 / 10 ^ 16 - 1 / 50 : ℝ) := mul_le_mul_of_nonneg_left e2 hc
      _ ≤ 1 * L ^ (-(6 / 10 ^ 5) : ℝ) := h2
      _ = L ^ (-(6 / 10 ^ 5 : ℝ)) := by rw [one_mul]

end QD.Persist
