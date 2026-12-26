module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Claim `M2DampingClaim` (a damping rate at most doubles the maximal bound): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.M2DampingClaim

/-- **Claim `M2DampingClaim`**, §6.5.

Clause map (paper clause; Lean form; difference and reason). The claim is pathwise (the integrating factor and the integration by
parts are applied path by path), so it is stated for one path: deterministic functions on an interval `[s₀, s₁]` with values in a
real Banach space `E` (matrices and scalars included). This is more general than the stochastic reading: it applies to every
path of an adapted process, whether or not `Y` is a martingale (the martingale property enters only the subsequent maximal bound).

* "A nonnegative adapted damping rate `b` with locally integrable paths": `b : ℝ → ℝ`, `b ≥ 0` on `[s₀, s₁]`, integrable on it.
* "if `dZ = -bZ ds + dY` with `Y` a continuous martingale and `Y_{s₀} = Z_{s₀} = 0`": `Y` continuous on `[s₀, s₁]`, `Y s₀ = 0`,
  and, for every `s ∈ [s₀, s₁]`, `Z s = Y s + ∑_{k : t_k ≤ s} J_k - ∫_{s₀}^s b(r) Z(r) dr` with `r ↦ b(r) Z(r)` integrable
  (asserted; `Z s₀ = 0` follows when no jump is at `s₀`, and jump times are in `(s₀, s₁]`).
* "A finite number of jumps adds at most the sum of their norms to the bound": jumps `J_k` at times `t_k ∈ (s₀, s₁]`, `k ∈ Fin K`
  (`K = 0` is the jump-free case).
* "The kernel has integral at most one": for `s ∈ [s₀, s₁]`, `r ↦ b(r) exp(-∫_r^s b)` is integrable on `[s₀, s]` (asserted)
  and its integral is at most `1`.
* "multiplication by the adapted integrating factor and integration by parts give
  `Z_s = Y_s - ∫_{s₀}^s b(r) exp(-∫_r^s b) Y_r dr`": in the jump-free case (`K = 0`), for every `s ∈ [s₀, s₁]`.
* "`‖Z_s‖ ≤ 2 sup_{r ≤ s}‖Y_r‖`" and the jumps: `‖Z_s‖ ≤ 2 sup_{r ∈ [s₀, s]} ‖Y_r‖ + ∑_k ‖J_k‖` (the supremum of a continuous
  function on a compact interval, a real `⨆`, which is the true maximum since the set of values is bounded).

Satisfiable and not vacuous: `b = 0`, `Z = Y` with no jumps.

Uses: Lemma 7.12 (§7, damped moments), Lemma 10.7 (§10, damped increments).

Words of the paper's justification: integrating factor `exp(∫_{s₀}^s b)`; integration by parts; the kernel integrates to
`1 - exp(-∫_{s₀}^s b) ≤ 1`; jumps decay by the same factor. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s₀ s₁ : ℝ) (b : ℝ → ℝ) (Y Z : ℝ → E) (K : ℕ) (t : Fin K → ℝ) (J : Fin K → E),
    s₀ ≤ s₁ → IntervalIntegrable b volume s₀ s₁ → (∀ r ∈ Set.Icc s₀ s₁, 0 ≤ b r) →
    ContinuousOn Y (Set.Icc s₀ s₁) → Y s₀ = 0 →
    (∀ k, t k ∈ Set.Ioc s₀ s₁) →
    IntervalIntegrable (fun r => b r • Z r) volume s₀ s₁ →
    (∀ s ∈ Set.Icc s₀ s₁, Z s = Y s + ∑ k with t k ≤ s, J k - ∫ r in s₀..s, b r • Z r) →
    ∀ s ∈ Set.Icc s₀ s₁,
      (IntervalIntegrable (fun r => b r * Real.exp (-∫ q in r..s, b q)) volume s₀ s ∧
        ∫ r in s₀..s, b r * Real.exp (-∫ q in r..s, b q) ≤ 1) ∧
      (K = 0 → Z s = Y s - ∫ r in s₀..s, (b r * Real.exp (-∫ q in r..s, b q)) • Y r) ∧
      ‖Z s‖ ≤ 2 * (⨆ r : Set.Icc s₀ s, ‖Y r‖) + ∑ k, ‖J k‖

end QD.M2DampingClaim
