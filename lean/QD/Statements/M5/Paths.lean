module

public import QD.Defs.M5.Graphs

/-!
# Proposition 9.4 (Vertex-disjoint paths): the exact statement
-/

@[expose] public section

namespace QD.Paths

/-- **Proposition 9.4**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `𝒱` and `𝒱'` be sets of vertices of a finite graph": a `SimpleGraph G` on a finite type `V`, `A B : Finset V` (`A = 𝒱`,
  `B = 𝒱'`).
* "with `|𝒱| = k ≤ |𝒱'|`": `A.card ≤ B.card` (`k = A.card`).
* "Suppose that after every deletion of fewer than `k` vertices some remaining vertex of `𝒱` is connected to a remaining vertex
  of `𝒱'`", with "two vertices are connected if they are equal or joined by a path" (§9.2): for every `D : Finset V` with
  `D.card < A.card` there are `a ∈ A \ D`, `b ∈ B \ D` and a walk from `a` to `b` in `G` avoiding `D` (a walk avoiding `D`
  contains a path avoiding `D`; the walk of length zero is the case `a = b`). The deleted vertices may include end vertices
  ("In testing for separation we allow deletion of the end vertices as well" ).
* "Then there are `k` vertex-disjoint paths from `𝒱` to distinct vertices of `𝒱'`": `QD.IsDisjointPathFamily G A B t p`
  (paths `p a` from each `a ∈ A` to `t a ∈ B`, pairwise without common vertex, so their ends are distinct).
* "with paths of length zero at the vertices of `𝒱 ∩ 𝒱'`": `(p a).length = 0` for `a ∈ A ∩ B` (the
  predicate leaves this clause to the statement).

Satisfiable and not vacuous: `A = B = {v}` in any graph (the walk of length zero); `k = 0` gives the empty family.

Uses: Lemma 9.10 (orbital graph of a local region), Proposition 13.3 (§13), Lemma 19.6 (§19). Each applies it
to an orbital graph `QD.orbitalGraph`, a `SimpleGraph` on a finite type, as here.

Words of the paper's proof: a `𝒱`–`𝒱'` path meets `𝒱` only first and `𝒱'` only last; separators have at least `k` elements;
Menger's theorem (Göring 2002, background `QD.Background.Menger`); paths starting in `𝒱'` have length zero. -/
def Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V), A.card ≤ B.card →
    (∀ D : Finset V, D.card < A.card →
      ∃ a ∈ A, a ∉ D ∧ ∃ b ∈ B, b ∉ D ∧ ∃ w : G.Walk a b, ∀ v ∈ w.support, v ∉ D) →
    ∃ (t : V → V) (p : ∀ a, G.Walk a (t a)), IsDisjointPathFamily G A B t p ∧ ∀ a ∈ A ∩ B, (p a).length = 0

end QD.Paths
