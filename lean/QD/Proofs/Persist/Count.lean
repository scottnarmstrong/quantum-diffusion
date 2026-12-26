module

public import QD.Defs.M1.Lattice
public import QD.Lib.PersistShared
public import Mathlib.Data.Pi.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Persistence: counting the scalar martingales (Step 4)

Proposition 8.11 ("For the continuation there are at most `(n+M)^C 21^{4M} ≤ e^{CR}` of them, and
with jumps at most `L^C 21^{4M} ≤ L^C e^{13M}`, ..., since `M|Λ| ≤ L^{10⁻⁵ q_pol}`"). The net is finer here (mesh
`ε = 1/(100R²)`), so `|N| ≤ (1 + 200R²)^{2M} ≤ exp(400 M R²)` (`net_card_le_exp`); `|Λ| = n³ ≤ exp(3R)` from `log(n + M) ≤ R`
(`card_le_exp_of_log`); with jumps `|Λ| ≤ L^{q_pol/10⁵}` (`card_le_of_jump`); `C log L + 1 ≤ L^{10⁻⁶}` for large `L`
(`eventually_log_le`).
-/

public section

open Filter

namespace QD.Persist

/-- `|Λ| = n³ ≤ exp(3R)` when `log(n + M) ≤ R`. -/
lemma card_le_exp_of_log {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {R : ℝ} (h : IsCubeOfSide Λ n) (hM : 1 ≤ M)
    (hR : Real.log ((n : ℝ) + M) ≤ R) : (Λ.card : ℝ) ≤ Real.exp (3 * R) := by
  rw [QD.Lib.PersistShared.card_cube h]
  have hpos : (0 : ℝ) < n + M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    positivity
  have hn : (n : ℝ) ≤ Real.exp R := by
    calc (n : ℝ) ≤ n + M := by simp
      _ = Real.exp (Real.log ((n : ℝ) + M)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp R := Real.exp_le_exp.2 hR
  push_cast
  calc (n : ℝ) ^ 3 ≤ Real.exp R ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 3
    _ = Real.exp (3 * R) := by rw [← Real.exp_nat_mul]; norm_num

/-- **The net**: `|N| ≤ (1 + 2/ε)^{2M}` with `ε = 1/(100R²)` gives `|N| ≤ exp(400 M R²)`. -/
lemma net_card_le_exp {N M : ℕ} {R : ℝ} (hN : (N : ℝ) ≤ (1 + 2 / (1 / (100 * R ^ 2))) ^ (2 * M)) :
    (N : ℝ) ≤ Real.exp (400 * M * R ^ 2) := by
  have h1 : 1 + 2 / (1 / (100 * R ^ 2)) = 200 * R ^ 2 + 1 := by
    field_simp
    ring
  rw [h1] at hN
  refine hN.trans ?_
  calc (200 * R ^ 2 + 1) ^ (2 * M) ≤ Real.exp (200 * R ^ 2) ^ (2 * M) :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp (400 * M * R ^ 2) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf

/-- **Logarithms**: `C log L + 1 ≤ L^{10⁻⁶}` for large `L`. -/
lemma eventually_log_le (C : ℝ) : ∀ᶠ L in atTop, C * Real.log L + 1 ≤ L ^ (1 / 10 ^ 6 : ℝ) := by
  have ho := (isLittleO_log_rpow_atTop (r := 1 / 10 ^ 6) (by norm_num)).bound
    (c := 1 / (2 * (|C| + 1))) (by positivity)
  filter_upwards [ho, (tendsto_rpow_atTop (y := 1 / 10 ^ 6) (by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with L hlog hpow hL1
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set p := L ^ (1 / 10 ^ 6 : ℝ)
  have hp0 : 0 < p := by linarith
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hp0.le] at hlog
  have hc1 : 0 < |C| + 1 := by positivity
  have h1 : (|C| + 1) * Real.log L ≤ p / 2 := by
    calc (|C| + 1) * Real.log L ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * p) :=
          mul_le_mul_of_nonneg_left hlog hc1.le
      _ = p / 2 := by field_simp
  nlinarith [le_abs_self C]

end QD.Persist
