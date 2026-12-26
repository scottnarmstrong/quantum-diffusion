module

public import QD.Defs.M9.Tests

/-!
# Claim `ExistAuxPartitions` (auxiliary side partitions exist): the exact statement
-/

@[expose] public section

namespace QD.ExistAuxPartitions

/-- **Claim `ExistAuxPartitions`**, §14.10: "In this subsection `τ = J^{-2}`, `n ≥ J^{10}` … Take an
auxiliary product partition into boxes `Q` of sides in `[J, 2J+2]`, unrelated to the averaging grid."

Clause map (paper clause; Lean form; difference and reason):
* the cube `Λ = cube a₀ n` (sides `{a₀ᵢ+1, …, a₀ᵢ+n}`), a length `J ≥ 1` and `n ≥ J` (the paper has `n ≥ J^{10}`, which implies it
  for `J ≥ 1`; the weaker hypothesis is all the construction needs, so the statement is stronger).
* "Take an auxiliary product partition into boxes `Q` of sides in `[J, 2J+2]`": a product partition is a triple of partitions of
  the three sides into intervals; `∃ P, QD.IsAuxSidePartitions J a₀ n P` (each part an interval of integers with between `J` and
  `2J+2` sites). The boxes are `QD.productBox`; this is how Lemma 14.14 and Lemma 14.15 read them.

Not vacuous: the hypotheses hold at the paper's parameters (`J ≥ 1`, `n ≥ J^{10}`).

Uses: Lemma 14.14, Lemma 14.15 (both take every such partition, `∀ P, IsAuxSidePartitions J a₀ n P → …`): their users
must exhibit one.

Words of the justification: cut each side into `⌊n/⌈J⌉⌋` consecutive intervals of `⌈J⌉` sites and add the remainder
(`< ⌈J⌉` sites) to the last one; `2⌈J⌉ - 1 ≤ 2J + 1`. -/
def Stmt : Prop :=
  ∀ J : ℝ, 1 ≤ J → ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), J ≤ n →
    ∃ P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n)), IsAuxSidePartitions J a₀ n P

end QD.ExistAuxPartitions
