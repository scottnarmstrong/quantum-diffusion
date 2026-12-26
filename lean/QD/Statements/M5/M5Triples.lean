module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import QD.Defs.M1.Lattice

/-!
# Lemma 9.10 (many large eigenvalues on every triple of sites): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Triples

/-- **Lemma 9.10**.

Setting (§9, §9.7): `Λ` a cube in `ℤ³` (`QD.IsCubeOfSide Λ n`), `H'` with the Gaussian law of §9 on the nearest-neighbour graph
`QD.nnGraph Λ` (`QD.M5.IsBlockGaussianLaw (nnGraph Λ) c_g C_g M μ`; degree at most six), `Im z > 0`, `|z| ≤ C_z`,
`𝒴 = QD.matResolvent H' z`; constants depend on `c_g, C_g, C_z`; `M ≥ M₀`. Sets of sites of `ℤ³` are read on the sites of `Λ`
by `Ω.subtype (· ∈ Λ)` (the local region lies in `Λ`).

Clause map (paper clause; Lean form; difference and reason):

* "Let `Ω` be a prescribed local region": `QD.M5.IsLocalRegion Λ x Ω` for a site `x ∈ Λ` (prescribed: quantified before `μ`).
* "and let `b ≥ max(b₀, |Ω|)`", with `b₀ ≥ 1` ((9.4)): `1 ≤ b₀`, `b₀ ≤ b`, `|Ω| ≤ b`.
* "Outside an event of probability at most `exp(Ck_Ω - Mb/8)`, on `𝓔_Ω(b₀)` every set `𝒜` of three sites in `Ω` satisfies
  `λ_{⌈2.25M⌉}((Im 𝒴)_{𝒜𝒜}) ≥ e^{-100b}`" ((9.28)): `μ` of the set of `H'` with `QD.M5.HasCount Ω b₀ 𝒴` and some
  `𝒜 ⊆ Ω`, `|𝒜| = 3`, with `QD.eigDesc ((Im 𝒴)_{𝒜𝒜}) ⌈2.25M⌉ < e^{-100b}` is at most `exp(CM|Ω| - Mb/8)` (outer measure, so no
  measurability is presupposed). The index `⌈2.25M⌉ ≤ 3M` is in range.

Satisfiable and not vacuous: the law exists; for `b` large the bound is below one.

Uses: Proposition 9.2 (510: (9.28) on the triples containing `x`, `y`).

Words of the paper's proof: `k = ⌊5M/2⌋`; connectivity after fewer than `3M` deletions (unmarked planes in each cube of the chain);
Proposition 9.4; Markov with (9.2), (9.3) over at most `4^{k_Ω}` pairs; elementary symmetric polynomial at least `e^{-kb₀}`;
`det(Im Y)_{𝓘𝓘} ≥ e^{-11.5Mb}`; interlacing and (9.10) (`ς(Im Y) ≤ e^{Mb}`), `M ≥ 20`. -/
def Stmt : Prop :=
  ∀ cg Cg Cz : ℝ, 0 < cg → cg ≤ Cg → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ μ : Measure (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), M5.IsBlockGaussianLaw (nnGraph Λ) cg Cg M μ →
  ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ (x : Fin 3 → ℤ) (Ω : Finset (Fin 3 → ℤ)), M5.IsLocalRegion Λ x Ω →
  ∀ b₀ b : ℝ, 1 ≤ b₀ → b₀ ≤ b → (Ω.card : ℝ) ≤ b →
    μ {H | M5.HasCount (Ω.subtype (· ∈ Λ)) b₀ (matResolvent H z) ∧
        ∃ A : Finset Λ, A ⊆ Ω.subtype (· ∈ Λ) ∧ A.card = 3 ∧
          eigDesc (compress (matImPart (matResolvent H z)) (orbitalsOf M A)) ⌈(9 / 4 : ℝ) * M⌉₊ < Real.exp (-(100 * b))} ≤
      ENNReal.ofReal (Real.exp (C * (M * Ω.card) - M * b / 8))

end QD.M5Triples
