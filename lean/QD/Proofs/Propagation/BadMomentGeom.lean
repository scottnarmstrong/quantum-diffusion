module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Proposition 11.1, Step 2: the deterministic part of the `o_M(1)` bound

Source: ("`Y_end ≤ (2^{-202} + 10/91) Y_in + o_M(1) ≤ Y_in/4 + o_M(1)`. By the time `h ≥ J^{40}` there
have been at least `⌊39 log₂ J⌋` full doublings. Summing the geometric series and using the supremum bound on the last fraction
proves the assertion"). Along one path and one coordinate:

* `geom_le`: from `y_{k+1} ≤ y_k/4 + δ` (`M3MomentconsClaim` (b) at each full doubling), `y_k ≤ 4^{-k} y_0 + (4/3) δ`;
* `le_div_of_sup_bound`: (7.49) of Lemma 7.12 holds for every upper bound `m_*` of `𝗆_i` on the interval,
  `𝗆_i(s) ≤ A + q m_*` (`A = 𝗆_in + ε₃/101 + Δ`, `q = 10/101`); with a finite upper bound (`𝗆_i < 1/2`, Tracked (iii)) this
  gives `𝗆_i ≤ A/(1 - q) = (101/91) A` on the last fraction;
* `four_pow_neg_le`: `4^{-K} ≤ J^{-78}` once `K ≥ 39 log₂ J`.
-/

@[expose] public section

namespace QD.Propagation

/-- **The supremum bound on the last fraction**: a bound `𝗆 ≤ A + q m_*` for every upper bound `m_*`, with `q < 1` and
some upper bound, gives `𝗆 ≤ A / (1 - q)`. -/
lemma le_div_of_sup_bound {ι : Type*} {m : ι → ℝ} {A q : ℝ} (hq : q < 1) (hb : BddAbove (Set.range m))
    (h : ∀ mstar, (∀ i, m i ≤ mstar) → ∀ i, m i ≤ A + q * mstar) (i : ι) : m i ≤ A / (1 - q) := by
  have : Nonempty ι := ⟨i⟩
  have hs : ∀ j, m j ≤ ⨆ j, m j := fun j => le_ciSup hb j
  have hsup : (⨆ j, m j) ≤ A + q * ⨆ j, m j := ciSup_le fun j => h _ hs j
  have h1 : 0 < 1 - q := by linarith only [hq]
  rw [le_div_iff₀ h1]
  have := hs i
  have h2 : m i * (1 - q) ≤ (⨆ j, m j) * (1 - q) := mul_le_mul_of_nonneg_right this h1.le
  linarith only [h2, hsup]

/-- `4^{-K} ≤ J^{-78}` once `39 log₂ J ≤ K` (`J ≥ 1`). -/
lemma four_pow_neg_le {J : ℝ} (hJ : 1 ≤ J) {K : ℕ} (hK : 39 * Real.logb 2 J ≤ K) :
    (1 / 4 : ℝ) ^ K ≤ J ^ (-78 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have e1 : (1 / 4 : ℝ) ^ K = (2 : ℝ) ^ (-(2 * K : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_two, one_div_pow]
    norm_num
  have e2 : J ^ (-78 : ℝ) = (2 : ℝ) ^ (-(Real.logb 2 J * 78)) := by
    rw [Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num) (Real.logb 2 J * 78),
      Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hJ0, Real.rpow_neg hJ0.le]
  rw [e1, e2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hK])

end QD.Propagation
