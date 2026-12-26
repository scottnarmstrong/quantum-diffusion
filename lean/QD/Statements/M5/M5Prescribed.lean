module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Proposition 9.9 (Minors on a prescribed set): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Prescribed

/-- **Proposition 9.9**, with the set-up §9.6 (proof Proposition 9.9).

Setting of §9 as in `QD.M5Minors.Stmt` (constants depend on `c_g, C_g, Δ, C_z`; `M ≥ M₀`). `𝓘_Ω = QD.orbitalsOf M Ω`, `k_Ω = M|Ω|`.

Conditioning on `𝓕_Ω` (the σ-field of `QD.exteriorEntries 𝓘_Ω`). Under `μ` the block `H'_{ΩΩ}` is independent of `𝓕_Ω`
(`M5ImaginaryClaim`), so a regular conditional law given `𝓕_Ω` is: fix a Hermitian `H₀` (the value of the exterior entries; its own
`ΩΩ` block is irrelevant) and let `H'` be `H` on `𝓘_Ω × 𝓘_Ω` and `H₀` elsewhere, with `H ~ μ`. `P[· | 𝓕_Ω]` is `μ` of the event for
`mix H`, for every fixed `H₀`. Everything "chosen using only `𝓕_Ω`" is chosen after `H₀`. `Γ = QD.compressionGamma (mix H) z 𝓘_Ω`
equals `QD.compressionGamma H₀ z 𝓘_Ω` (`M5ImaginaryClaim`), which is the form used.

Clause map (paper clause; Lean form; difference and reason):

* "Let `1 ≤ k ≤ q ≤ k_Ω`, let `𝓘` be a prescribed set of `k` orbitals": `I : Finset 𝓘_Ω`, `I.card = k`.
* "let `Υ₀` have as columns orthonormal eigenvectors for the largest `q` eigenvalues of `Γ`": `QD.IsLeadingEigenframe Γ Υ₀`, every such
  frame (the paper's choice, `M5ChoicesClaim`, is one of them).
* "By Cauchy–Binet we can choose a set `𝓙₀` of `q` rows with `|det(Υ₀)_{𝓙₀,·}| ≥ binom(k_Ω, q)^{-1/2}`" ((9.25)): every `𝓙₀`
  with an ordering `e : Fin q ≃ 𝓙₀` satisfying the bound (existence is in `M5ChoicesClaim`).
* "For a choice `Υ` of `k` columns of `Υ₀`, `p = det 𝒦 det(Υ^*Y_{·,𝓘})`" ((9.26)): `Υ = Υ₀` restricted to the columns
  `f(i)`, `f : I ↪ Fin q`; `p = QD.prescribedPoly 𝒦 Y I Υ` (columns indexed by `I`, which fixes the sign; only `|p|` enters).
* "On the event that there are `k` vertex-disjoint paths from `𝓘` to `𝓙₀`": `QD.HasDisjointPaths (orbitalGraph G Ω M) I J₀` (a
  condition on `H₀`, hence on the event).
* "one can choose `Υ` using only `𝓕_Ω` so that, for every `ε > 0`, `P[|p| < ε | 𝓕_Ω] ≤ e^{Ck_Ω}ε^{1/4}`": `∃ f`, then
  `μ {H | ‖p(mix H)‖ < ε} ≤ e^{Ck_Ω}ε^{1/4}`. The choice `f` is made for each `H₀` separately, with no measurability in `H₀`; a
  consumer integrating over the exterior (Proposition 13.3) makes a measurable selection: there are finitely many `f`, and both
  properties
  are measurable conditions on `H₀`.
* "`det(Im Y)_{𝓘𝓘} ≥ λ_q(Γ)^k |p|²/ς(𝒦)²`": a deterministic inequality, for every Hermitian `H'` with the exterior entries of `H₀`
  (in particular `mix H` for Hermitian `H`), with the same `Υ`. `ς ≥ 1`, so the division is genuine.

Satisfiable and not vacuous: `Ω` one site, `H₀ = 0`, `z = i`: `Γ = Id`, `Υ₀` the first `q` coordinate vectors, `𝓙₀` their rows.

Uses: Proposition 13.3 (§13, the first estimate conditionally on each exterior, the second on the actual matrix, proof of Proposition
9.9), Lemma 19.6
(§19).

Words of the paper's proof: `𝓙 ⊆ 𝓙₀` the ends; Laplace expansion of (9.25) along `𝓙`; `binom(k_Ω,q)^{-1/2} binom(q,k)^{-1}`;
Cauchy–Binet and Jacobi `p = ∑ ± conj(det Υ_{𝒜,·}) det 𝒦_{𝓘ᶜ,𝒜ᶜ}`; (9.24); Lemma 9.7; Markov;
`Γ ⪰ λ_q(Γ)ΥΥ^*`; `|det 𝒦| ≤ ς(𝒦)`. -/
def Stmt : Prop :=
  ∀ cg Cg Cz : ℝ, 0 < cg → cg ≤ Cg → ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj], (∀ x, G.degree x ≤ Δ) →
  ∀ μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ), M5.IsBlockGaussianLaw G cg Cg M μ →
  ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ Ω : Finset σ,
  ∀ H₀ : Matrix (σ × Fin M) (σ × Fin M) ℂ, H₀.IsHermitian →
  let mix : Matrix (σ × Fin M) (σ × Fin M) ℂ → Matrix (σ × Fin M) (σ × Fin M) ℂ := fun H =>
    Matrix.of fun a b => if a ∈ orbitalsOf M Ω ∧ b ∈ orbitalsOf M Ω then H a b else H₀ a b
  ∀ (k q : ℕ), 1 ≤ k → k ≤ q → q ≤ M * Ω.card → ∀ I : Finset (orbitalsOf M Ω), I.card = k →
  ∀ Υ₀ : Matrix (orbitalsOf M Ω) (Fin q) ℂ, IsLeadingEigenframe (compressionGamma H₀ z (orbitalsOf M Ω)) Υ₀ →
  ∀ (J₀ : Finset (orbitalsOf M Ω)) (e : Fin q ≃ J₀),
    ((M * Ω.card).choose q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(Υ₀.submatrix (fun j => (e j : orbitalsOf M Ω)) id).det‖ →
  HasDisjointPaths (orbitalGraph G Ω M) I J₀ →
  ∃ f : I ↪ Fin q,
    (∀ ε : ℝ, 0 < ε →
      μ {H | ‖prescribedPoly (compressionInverse (mix H) z (orbitalsOf M Ω)) (compressedResolvent (mix H) z (orbitalsOf M Ω)) I
          (Υ₀.submatrix id f)‖ < ε} ≤ ENNReal.ofReal (Real.exp (C * (M * Ω.card)) * ε ^ (1 / 4 : ℝ))) ∧
    ∀ H' : Matrix (σ × Fin M) (σ × Fin M) ℂ, H'.IsHermitian →
      exteriorEntries (orbitalsOf M Ω) H' = exteriorEntries (orbitalsOf M Ω) H₀ →
      eigDesc (compressionGamma H₀ z (orbitalsOf M Ω)) q ^ k *
          ‖prescribedPoly (compressionInverse H' z (orbitalsOf M Ω)) (compressedResolvent H' z (orbitalsOf M Ω)) I
            (Υ₀.submatrix id f)‖ ^ 2 / varsigma (compressionInverse H' z (orbitalsOf M Ω)) ^ 2 ≤
        (principalMinor (matImPart (compressedResolvent H' z (orbitalsOf M Ω))) I).re

end QD.M5Prescribed
