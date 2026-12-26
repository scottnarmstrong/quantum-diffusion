module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Persistence: the Schatten test for the continuation across the doubling intervals

Proposition 8.11 (Step 5), for one path, abstractly. The doubling intervals are
`[d_m, e_m]`, `m ≤ m_last` (`e_m = d_{m+1}` before the last one); on the `m`-th interval the boxes are `𝒦(h_in 2^m)`. `N t Λ'`
is the larger restricted norm `max(‖P_{Λ'}Φ_k‖_{2q_pol}, ‖Φ_k P_{Λ'}‖_{2q_pol})` at the time `t`, `th t = 𝖿h²` its threshold.

"On one doubling interval, from `h₀` to `2h₀`, assume that at its start every box `Λ' ∈ 𝒦(h₀)` has both restricted norms at
most `½𝖿h²`, that is `Y ≤ ¼` [...]. By (8.32) and (8.31), during the interval `Y ≤ ¼ + 10⁻⁴ + o(1) ≤ 9/16`, so the norm
is at most `¾𝖿h²`. If the interval is complete [...] `Y ≤ 2·10⁻⁴·16⁻⁶ + o(1)` there. [...] its restricted norms are at most
`16³(2·10⁻⁴·16⁻⁶ + o(1))^{1/2} 𝖿h² ≤ ½𝖿h²`, which is the assumption for the next interval."

The comparison on each interval is the hypothesis `hchain` (with the damping ratio `ρ m t ∈ [0, 1]`, at most `c_f` at the end of
a complete interval, (8.31)), the passage to the boxes of the next interval is `hdouble` (`QD.Persist.schatten_double`).
-/

public section

namespace QD.Persist

/-- **Step 5 for one path.** -/
theorem schatten_steps {N : ℝ → Finset (Fin 3 → ℤ) → ℝ} {th : ℝ → ℝ} {K : ℝ → Set (Finset (Fin 3 → ℤ))}
    {hIn : ℝ} {mlast : ℕ} {d e : ℕ → ℝ} {ρ : ℕ → ℝ → ℝ} {cf o τ : ℝ}
    (hN0 : ∀ t Λ', 0 ≤ N t Λ') (hth : ∀ t, 0 < th t)
    (hde : ∀ m ≤ mlast, d m ≤ e m) (hed : ∀ m < mlast, e m = d (m + 1))
    (h0 : d 0 ≤ τ → ∀ Λ' ∈ K hIn, N (d 0) Λ' ≤ 1 / 2 * th (d 0))
    (hdouble : ∀ m < mlast, ∀ Yb : ℝ, (∀ Λ' ∈ K (hIn * 2 ^ m), N (d (m + 1)) Λ' ≤ Yb) →
      ∀ Λ'' ∈ K (hIn * 2 ^ (m + 1)), N (d (m + 1)) Λ'' ≤ 16 ^ 3 * Yb)
    (hρ : ∀ m ≤ mlast, ∀ t, 0 ≤ ρ m t ∧ ρ m t ≤ 1) (hρend : ∀ m < mlast, ρ m (d (m + 1)) ≤ cf)
    (hchain : ∀ m ≤ mlast, ∀ Λ' ∈ K (hIn * 2 ^ m), ∀ t, d m ≤ t → t ≤ e m → t ≤ τ →
      (N t Λ' / th t) ^ 2 ≤ ρ m t * (N (d m) Λ' / th (d m)) ^ 2 + cf + o)
    (hc1 : 16 ^ 6 * (2 * cf + o) ≤ 1 / 4) (hc2 : 1 / 4 + cf + o ≤ 9 / 16) :
    ∀ m ≤ mlast, ∀ t, d m ≤ t → t ≤ e m → t ≤ τ → ∀ Λ' ∈ K (hIn * 2 ^ m), N t Λ' ≤ 3 / 4 * th t := by
  -- a bound `N ≤ ½ th` gives `Y ≤ ¼`
  have hY : ∀ t Λ', N t Λ' ≤ 1 / 2 * th t → (N t Λ' / th t) ^ 2 ≤ 1 / 4 := by
    intro t Λ' h
    have h1 : N t Λ' / th t ≤ 1 / 2 := (div_le_iff₀ (hth t)).2 (by linarith)
    have h2 : 0 ≤ N t Λ' / th t := div_nonneg (hN0 t Λ') (hth t).le
    nlinarith
  -- the comparison from a start with `Y ≤ ¼`
  have hcmp : ∀ m ≤ mlast, ∀ Λ' ∈ K (hIn * 2 ^ m), N (d m) Λ' ≤ 1 / 2 * th (d m) → ∀ t, d m ≤ t → t ≤ e m →
      t ≤ τ → (N t Λ' / th t) ^ 2 ≤ ρ m t * (1 / 4) + cf + o := by
    intro m hm Λ' hΛ' hstart t h1 h2 h3
    have := hchain m hm Λ' hΛ' t h1 h2 h3
    have := mul_le_mul_of_nonneg_left (hY _ _ hstart) (hρ m hm t).1
    linarith
  -- the induction over the doubling intervals
  have hind : ∀ m ≤ mlast, d m ≤ τ → ∀ Λ' ∈ K (hIn * 2 ^ m), N (d m) Λ' ≤ 1 / 2 * th (d m) := by
    intro m
    induction m with
    | zero => intro _ hτ Λ' hΛ'; rw [pow_zero, mul_one] at hΛ'; exact h0 hτ Λ' hΛ'
    | succ m ih =>
      intro hm hτ Λ'' hΛ''
      have hm' : m < mlast := hm
      have hdm : d m ≤ d (m + 1) := (hed m hm') ▸ hde m hm'.le
      have hprev := ih hm'.le (hdm.trans hτ)
      have hth' := hth (d (m + 1))
      have hend : ∀ Λ' ∈ K (hIn * 2 ^ m), N (d (m + 1)) Λ' ≤ 1 / (2 * 16 ^ 3) * th (d (m + 1)) := by
        intro Λ' hΛ'
        have h := hcmp m hm'.le Λ' hΛ' (hprev Λ' hΛ') (d (m + 1)) hdm (hed m hm').ge hτ
        have hρe := hρend m hm'
        have hsq : (N (d (m + 1)) Λ' / th (d (m + 1))) ^ 2 ≤ (1 / (2 * 16 ^ 3)) ^ 2 := by
          have : ρ m (d (m + 1)) * (1 / 4) ≤ cf * (1 / 4) := mul_le_mul_of_nonneg_right hρe (by norm_num)
          have hcf : 0 ≤ cf := (hρ m hm'.le _).1.trans hρe
          nlinarith
        have h2 : N (d (m + 1)) Λ' / th (d (m + 1)) ≤ 1 / (2 * 16 ^ 3) :=
          (pow_le_pow_iff_left₀ (div_nonneg (hN0 _ _) hth'.le) (by norm_num) two_ne_zero).1 hsq
        rw [div_le_iff₀ hth'] at h2
        linarith
      have := hdouble m hm' _ hend Λ'' hΛ''
      have e : (16 : ℝ) ^ 3 * (1 / (2 * 16 ^ 3) * th (d (m + 1))) = 1 / 2 * th (d (m + 1)) := by ring
      linarith
  intro m hm t h1 h2 h3 Λ' hΛ'
  have h := hcmp m hm Λ' hΛ' (hind m hm (h1.trans h3) Λ' hΛ') t h1 h2 h3
  have hρ1 := (hρ m hm t).2
  have hsq : (N t Λ' / th t) ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
  have h4 : N t Λ' / th t ≤ 3 / 4 :=
    (pow_le_pow_iff_left₀ (div_nonneg (hN0 _ _) (hth t).le) (by norm_num) two_ne_zero).1 hsq
  rw [div_le_iff₀ (hth t)] at h4
  linarith

end QD.Persist
