module

public import QD.Defs.M5.Graphs

/-!
# Text claim `M5MatchingClaim` ((9.24): disjoint paths give an allowed bijection): the exact statement

Source: §9.6.
-/

@[expose] public section

namespace QD.M5MatchingClaim

/-- **Text claim `M5MatchingClaim`** ((9.24)), §9.6.

Setting: a graph `G` of sites on a finite type `σ`, `M` orbitals, a set `Ω` of sites; the orbitals of `Ω` are
`QD.orbitalsOf M Ω`, their graph is `QD.orbitalGraph G Ω M`, and the site of an orbital `(x, o)` is `x`.

Clause map (paper clause; Lean form; difference and reason):

* "Suppose `k` vertex-disjoint paths join a set `𝓘` of `k` orbitals to a set `𝓙` of the same size": `I.card = J.card` and
  `QD.HasDisjointPaths (orbitalGraph G Ω M) I J`.
* "Take complements in the orbitals of `Ω`. At each step of a path use the column at departure and the row at arrival. Matching
  each vertex off the paths to itself gives an allowed bijection `𝓙ᶜ → 𝓘ᶜ`": `∃ β : 𝓙ᶜ ≃ 𝓘ᶜ` with `QD.IsAllowedBijection G site β`
  (columns `𝓙ᶜ` to rows `𝓘ᶜ`, each column to a row at its own or a neighbouring site).
* Added (the use at the proof of Lemma 9.8 reads the paths from `𝓙` to `𝓘` as giving a bijection from `𝓘ᶜ` to `𝓙ᶜ`): also
  `∃ β' : 𝓘ᶜ ≃ 𝓙ᶜ` allowed (the same construction along the reversed paths).

Satisfiable and not vacuous: `I = J` with the paths of length zero; then `β` is the identity, allowed (example).

Uses: Proposition 9.1, Proposition 9.9, Lemma 19.6 (§19).

Words of the paper: the only missing columns are the ends, the only missing rows the starts; a path of length zero uses its
vertex and no matrix entry. -/
def Stmt : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (Ω : Finset σ) (M : ℕ)
    (I J : Finset (orbitalsOf M Ω)), I.card = J.card → HasDisjointPaths (orbitalGraph G Ω M) I J →
    (∃ β : (Jᶜ : Finset (orbitalsOf M Ω)) ≃ (Iᶜ : Finset (orbitalsOf M Ω)),
      IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β) ∧
    ∃ β' : (Iᶜ : Finset (orbitalsOf M Ω)) ≃ (Jᶜ : Finset (orbitalsOf M Ω)),
      IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β'

end QD.M5MatchingClaim
