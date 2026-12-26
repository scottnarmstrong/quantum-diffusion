module

public import QD.Lib.AuxRanks
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Library: the size of the multiplier bounds and of the coordinate paths of §14.7 (proof of Lemma 14.15)
-/

@[expose] public section

namespace QD.Lib.AltSlopes

open Finset

variable {J A r B cstar g₀ M E Gv W m δ LL G1 W2 : ℝ}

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

/-- The path to the offset `k` has at most `3(1 + |k|)` steps. -/
lemma plen_le (k : Fin 3 → ℤ) : (plen k : ℝ) ≤ 3 * (1 + ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ)) := by
  have h1 : ∀ i, (k i).natAbs ≤ Finset.univ.sup fun i => (k i).natAbs := fun i =>
    Finset.le_sup (f := fun i => (k i).natAbs) (mem_univ i)
  have h2 : plen k ≤ 3 * Finset.univ.sup fun i => (k i).natAbs := by
    unfold plen
    have := h1 0
    have := h1 1
    have := h1 2
    omega
  have h3 : (plen k : ℝ) ≤ 3 * ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

end QD.Lib.AltSlopes
