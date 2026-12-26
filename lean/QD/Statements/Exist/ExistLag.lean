module

public import QD.Defs.M13.Level

/-!
# Claim `ExistLag` (the lag index exists and is unique): the exact statement
-/

@[expose] public section

namespace QD.ExistLag

/-- **Claim `ExistLag`**, §18.5: "let `j_0` be the least integer `j_0 ≥ 1` with
`B^{-j_0}(1 + 3(l+2)^3) < β/10^5`". The least element exists and is unique.

Clause map (paper clause; Lean form; difference and reason):
* the setting: the structural ratio `B > 1`, the exponent `β > 0` (`QD.BetaChoice` makes it positive), the shell
  index `l ∈ ℕ`.
* "the least integer `j_0 ≥ 1` with …": `∃! j₀, QD.IsLagIndex B β l j₀` (`IsLagIndex` is `1 ≤ j₀`, the condition at `j₀`, and its
  failure at every `1 ≤ j < j₀`).

Not vacuous: the hypotheses hold at the paper's parameters (`B > 1`, `β > 0`).

Uses: `LagEventClaim` (every `j₀` with `IsLagIndex`), and through it the lagged length `L = J_{j-j_0}` and the lag
confidence `D_1 = 1200 B^{j_0+1}` of §§18–19.

Words of the justification: `B^{-j} → 0`; least element of a nonempty set of naturals. -/
def Stmt : Prop :=
  ∀ B β : ℝ, 1 < B → 0 < β → ∀ l : ℕ, ∃! j₀ : ℕ, IsLagIndex B β l j₀

end QD.ExistLag
