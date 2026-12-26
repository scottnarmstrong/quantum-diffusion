module

public import QD.Defs.M13.Level

/-!
# Claim `ExistLevel` (the level of a scale exists and is unique): the exact statement
-/

@[expose] public section

namespace QD.ExistLevel

/-- **Claim `ExistLevel`**, Definition 18.1: "For a real `r ≥ J_0^{200}` let `J = J_j` be the length
of Theorem 3.3 with `J^{200} ≤ r < J^{200B}`." The definite article claims that the level exists and is unique.

Clause map (paper clause; Lean form; difference and reason):
* "the length of Theorem 3.3": `J_j = QD.lengthJ M B j` (`J_0 = exp(M^{0.9})`, `J_{j+1} = J_j^B`), for the structural
  ratio `B > 1` and `M ≥ 1` (so `J_0 > 1`; with `M = 0` every `J_j` is `1` and the window is empty). Both are standing
  assumptions of Theorem 3.3 (`p.B > 1`, `M ≥ 1`); no other parameter enters.
* "For a real `r ≥ J_0^{200}`": `lengthJ M B 0 ^ 200 ≤ r`.
* "let `J = J_j` … with `J^{200} ≤ r < J^{200B}`": `∃! j, QD.IsLevelOf M B r j`.

Not vacuous: `r = J_0^{200}` gives `j = 0`.

Uses: every statement of §§18–22 that takes the level by `∀ j, IsLevelOf M p.B r j → …` (Lemma 18.4, Lemma 18.3,
Lemma 18.5, Lemma 18.7, Lemma 18.6, Proposition 18.2, `RowsEventClaim`, `RowsLastIntervalClaim`, `LagEventClaim`,
Proposition 21.4): their proofs and users need a level for every large `r` (existence) and the paper reads "the" level
(uniqueness).

Words of the justification: `J_{j+1}^{200} = J_j^{200B}`, so the windows `[J_j^{200}, J_j^{200B})` are consecutive and cover
`[J_0^{200}, ∞)` since `J_j → ∞`. -/
def Stmt : Prop :=
  ∀ (M : ℕ) (B : ℝ), 1 ≤ M → 1 < B →
  ∀ r : ℝ, lengthJ M B 0 ^ (200 : ℝ) ≤ r → ∃! j : ℕ, IsLevelOf M B r j

end QD.ExistLevel
