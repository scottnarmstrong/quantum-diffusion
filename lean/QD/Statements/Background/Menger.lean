module

public import QD.Defs.M5.Graphs

/-!
# Menger's theorem, set-to-set vertex form, for finite graphs
-/

@[expose] public section

namespace QD.Menger

/-- **Menger's theorem: if every set of vertices meeting all `A`–`B` paths has at least `k` elements, there are `k`
vertex-disjoint paths from `k` distinct vertices of `A` to distinct vertices of `B`.**

Source: F. Göring, *A proof of Menger's theorem by contraction*, Discuss. Math. Graph Theory 22 (2002), 111–112 (the reference
cited by the paper, "[p. 112]"): for sets `A, B` of vertices of a finite graph, the maximum number of disjoint `A`–`B` paths
equals the minimum size of an `A`–`B` separator (a set of vertices meeting every `A`–`B` path); also R. Diestel, *Graph
Theory*, Thm. 3.3.1.

The paper's sentences (proof of Proposition 9.4, proof of Proposition 9.4): "Every connection from `𝒱` to `𝒱'` contains
such a path. By the hypothesis, every set of vertices meeting all `𝒱`–`𝒱'` paths has at least `k` elements. Menger's theorem
[Goering, p. 112] gives `k` disjoint `𝒱`–`𝒱'` paths. They start at the `k` vertices of `𝒱`, and those starting in `𝒱'` have
length zero."

Clause map (source clause; Lean form; difference and reason):
* "a finite graph": `G : SimpleGraph V` with `[Finite V]`, `V : Type` (universe `0`: the uses are on `QD.orbitalGraph`, whose
  vertices are a subtype of `(Fin 3 → ℤ) × Fin M`). Loops and multiple edges do not change vertex-disjoint path systems.
* "sets of vertices `A`, `B`": `A B : Finset V`.
* "every set `X` meeting all `A`–`B` paths has at least `k` elements": `∀ X : Finset V, (∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b,
  ∃ v ∈ p.support, v ∈ X) → k ≤ X.card`. Walks instead of paths: every walk from `a` to `b` contains a path from `a` to `b`
  (`SimpleGraph.Walk.toPath`), and every `A`–`B` walk contains an `A`–`B` path in Göring's sense (first vertex its only vertex
  in `A`, last its only one in `B`), so the separators are the same. A vertex of `A ∩ B` is a walk of length zero, so a
  separator contains it ("deletion of the end vertices as well", §9.2).
* "`k` disjoint `A`–`B` paths": `∃ A' ⊆ A, A'.card = k ∧ HasDisjointPaths G A' B` (for each `a ∈ A'` a path in `G` from
  `a` to some `t a ∈ B`, pairwise vertex-disjoint, so with distinct ends; length zero allowed). Disjoint paths start at
  distinct vertices, so `k` of them start at a `k`-subset `A'` of `A`. Göring's paths meet `A` and `B` only at their ends; that
  extra property is not stated (no use: the paper discards it at once, "They start at the `k` vertices of `𝒱`").
  `k ≤ |A|` follows from the hypothesis (`X = A` meets every `A`–`B` walk).

Uses: proof of Proposition 9.4 (proof of Proposition 9.4, with `k = |A|`, `A' = A`), the only citation of Menger; through
Proposition 9.4 it reaches proof of Lemma 9.10 ((9.3)), proof of Lemma 19.6 and the matching (9.24).

Satisfiable hypotheses: `k = 0` always; for `G = ⊤` on `Fin 2`, `A = B = {0}`, `k = 1`, a separator must contain `0`. Not
vacuous: the conclusion asserts paths of `G`. -/
def Stmt : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
    (∀ X : Finset V, (∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X) → k ≤ X.card) →
      ∃ A' ⊆ A, A'.card = k ∧ HasDisjointPaths G A' B

/-- An instance of the conclusion: one path of length zero at a vertex of `A ∩ B`. -/
example : HasDisjointPaths (⊤ : SimpleGraph (Fin 2)) {0} {0} := by
  refine ⟨id, fun a => SimpleGraph.Walk.nil, fun a ha => ⟨?_, SimpleGraph.Walk.IsPath.nil⟩, ?_⟩
  · simpa using ha
  · intro a ha a' ha' hne
    simp only [Finset.mem_singleton] at ha ha'
    exact absurd (ha.trans ha'.symm) hne

end QD.Menger
