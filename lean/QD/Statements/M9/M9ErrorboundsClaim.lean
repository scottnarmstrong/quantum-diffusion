module

public import QD.Defs.Setting.Lengths

/-!
# Claim `M9ErrorboundsClaim` (the error bounds stay below `M^{-0.45}` and `M^{-0.41}`): the exact statement

Source proof of Theorem 3.3 and §3.2.
-/

@[expose] public section

namespace QD.M9ErrorboundsClaim

/-- **Claim `M9ErrorboundsClaim`**, proof of Theorem 3.3: "For every fixed `c > 0` we have, uniformly in the
last level, `∑_{i≥0} J_i^{-c} ≤ 2exp(-cM^{0.9})`, `∑_{i≥1} (log J_i)^{-0.47} = M^{-0.423}/(B^{0.47} - 1)`. Thus `𝖺_j ≤ M^{-0.45}`
and `𝖾_j ≤ M^{-0.41}` for all sufficiently large `M`, since `0.46 > 0.45` and `0.423 > 0.41`"; §3.2 "The bounds on `𝖺_j`
and `𝖾_j` hold for all `j` because `log J_i = B^i M^{0.9}` grows geometrically."

Clause map:
* The parameters: `B > 1` ((14.3) gives `B > 1000b₃ > 1`; needed for `B^{0.47} > 1`), `γ₃ > 0` (§3.1), and any
  constants `C_𝖺, C_𝖾` ("We may therefore take `C_𝖺, C_𝖾` … larger than these constants independently of the level": the bound
  must hold for the `C_𝖺, C_𝖾` so chosen, so they are universally quantified before `M₀`).
* "for all sufficiently large `M`": `∃ M₀ : ℕ, ∀ M ≥ M₀`; "uniformly in the last level": `∀ j` after `M`.
* `𝖺_j = errorBoundA M B C_𝖺 j`, `𝖾_j = errorBoundE M B C_𝖾 γ₃ j` ((3.3)), with `J_i = lengthJ M B i`.

The claim is deterministic and independent of the induction: it carries the deterministic conjuncts of Theorem 3.3
(R4: "Separately, `a_i ≤ M^{-0.45}` and `e_i ≤ M^{-0.41}` for all `i` (deterministic …; needs only `M ≥ M₀(C_𝖺, C_𝖾)`)").

Not vacuous: the hypotheses are satisfiable (`B = 2`, `γ₃ = 1`); the conclusion is a genuine inequality for every `j`.

Uses: Theorem 3.3 (its last two conjuncts); the level-`j` lemmas that need `𝖺_{j-1} ≤ M^{-0.45}`, `𝖾_{j-1} ≤ M^{-0.41}` (proof of
Theorem 3.3
"The constants in the added terms use only the upper bounds `M^{-0.45}` and `M^{-0.41}` on the earlier errors"). -/
def Stmt : Prop :=
  ∀ B γ₃ : ℝ, 1 < B → 0 < γ₃ →
  ∀ Ca Ce : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ,
    errorBoundA M B Ca j ≤ (M : ℝ) ^ (-Numbers.densityBoundExp) ∧
    errorBoundE M B Ce γ₃ j ≤ (M : ℝ) ^ (-Numbers.formBoundExp)

end QD.M9ErrorboundsClaim
