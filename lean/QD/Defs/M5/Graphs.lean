module

public import QD.Defs.M1.Lattice
public import QD.Defs.M5.Linear
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Graphs of §9: the nearest-neighbour graph of a cube, orbital graphs, disjoint paths, boundaries, local regions

* `latticeGraph`: the nearest-neighbour graph of `ℤ³`; `nnGraph Λ`: the nearest-neighbour graph on the sites of a finite set `Λ ⊆ ℤ³` (Proposition 9.2, "the nearest-neighbor graph of
  `Λ`").
* `orbitalGraph G Ω M`: the orbital graph of `Ω` (§9.1).
* `IsDisjointPathFamily G A B t p`, `HasDisjointPaths G A B`: `|A|` vertex-disjoint paths from `A` to distinct vertices of `B`
  (Proposition 9.1, Proposition 9.4).
* `IsAllowedBijection G site β`: an allowed bijection from the columns of a minor to its rows (§9.4).
* `outerBoundary G Ω = ∂⁺Ω` (§9.2), `innerBoundary G Ω = ∂Ω` (Lemma 9.13). `Ω⁺ = Ω ∪ ∂⁺Ω` is written as such.
* `M5.IsLocalRegion Λ x Ω`: a local region for `x`.

Graphs on a finite site type `σ` are Mathlib `SimpleGraph`s. Decidability is classical inside the definitions.
-/

@[expose] public section

namespace QD

variable {σ : Type*}

/-- The nearest-neighbour graph of `ℤ³`: two sites are adjacent when `|x - y|₁ = 1` (`QD.IsNNBond`). With it,
`QD.innerBoundary latticeGraph Λ` is the set of sites of `Λ` with a neighbour outside `Λ`. -/
def latticeGraph : SimpleGraph (Fin 3 → ℤ) :=
  SimpleGraph.fromRel IsNNBond

/-- The nearest-neighbour graph on the sites of `Λ ⊆ ℤ³`: two sites are adjacent when they are nearest neighbours,
`|x - y|₁ = 1` (Proposition 9.2; `QD.IsNNBond`). -/
def nnGraph (Λ : Finset (Fin 3 → ℤ)) : SimpleGraph Λ :=
  SimpleGraph.fromRel fun x y => IsNNBond x.1 y.1

/-- The orbital graph of a set `Ω` of sites (§9.1): its vertices are the orbitals at the sites of `Ω`, and two distinct
orbitals are joined if they are at the same site or at neighbouring sites in `Ω` (neighbours for the graph `G` of the sites). -/
def orbitalGraph (G : SimpleGraph σ) (Ω : Finset σ) (M : ℕ) : SimpleGraph (orbitalsOf M Ω) :=
  SimpleGraph.fromRel fun p q => p.1.1 = q.1.1 ∨ G.Adj p.1.1 q.1.1

/-- A family of vertex-disjoint paths from `A` to distinct vertices of `B` (Proposition 9.1, Proposition 9.4): for each `a ∈ A`
a path `p a` in
`G` from `a` to `t a ∈ B`, and the paths from distinct vertices of `A` have no common vertex (so their ends are distinct).
A path of length zero at `a ∈ A ∩ B` is allowed. -/
def IsDisjointPathFamily {V : Type*} (G : SimpleGraph V) (A B : Finset V) (t : V → V) (p : ∀ a, G.Walk a (t a)) : Prop :=
  (∀ a ∈ A, t a ∈ B ∧ (p a).IsPath) ∧ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (p a).support.Disjoint (p a').support

/-- There are `|A|` vertex-disjoint paths in `G` from `A` to distinct vertices of `B` (Proposition 9.1: "every two sets of `k`
orbitals …
are joined by `k` vertex-disjoint paths"; Proposition 9.9). -/
def HasDisjointPaths {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ (t : V → V) (p : ∀ a, G.Walk a (t a)), IsDisjointPathFamily G A B t p

/-- An allowed bijection from the columns `𝓙` of a minor to its rows `𝓘` (§9.4): each column is sent to a row at its own
site or at a neighbouring site; `site` gives the site of a coordinate (for orbitals `(x, o)`, the site `x`). -/
def IsAllowedBijection {ι : Type*} (G : SimpleGraph σ) (site : ι → σ) {I J : Finset ι} (β : J ≃ I) : Prop :=
  ∀ j : J, site (β j) = site j ∨ G.Adj (site j) (site (β j))

/-- `∂⁺Ω`: the exterior sites adjacent to `Ω` (§9.2). With `Ω⁺ = Ω ∪ ∂⁺Ω` (Lemma 9.13). -/
noncomputable def outerBoundary [Fintype σ] (G : SimpleGraph σ) (Ω : Finset σ) : Finset σ :=
  open Classical in
  Finset.univ.filter fun y => y ∉ Ω ∧ ∃ x ∈ Ω, G.Adj x y

/-- `∂Ω`: the sites of `Ω` adjacent to the exterior (Lemma 9.13). -/
noncomputable def innerBoundary (G : SimpleGraph σ) (Ω : Finset σ) : Finset σ :=
  open Classical in
  Ω.filter fun x => ∃ y, y ∉ Ω ∧ G.Adj x y

namespace M5

/-- A local region for `x` in the cube `Λ ⊆ ℤ³` (§9.1): `Ω ⊆ Λ` is the union of a chain of one or more cubes (`QD.cube`,
translates of `{1,…,k}³`) of side length `k ≥ 4` contained in `Λ`, consecutive cubes overlap on a set containing a cube of side
length three, and `Ω` contains all sites `y ∈ Λ` with `|x - y|₁ ≤ 2`. -/
def IsLocalRegion (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) (Ω : Finset (Fin 3 → ℤ)) : Prop :=
  x ∈ Λ ∧ Ω ⊆ Λ ∧ (∀ y ∈ Λ, Site.norm1 (x - y) ≤ 2 → y ∈ Ω) ∧
    ∃ (m : ℕ) (a : Fin (m + 1) → Fin 3 → ℤ) (k : Fin (m + 1) → ℕ),
      (∀ i, 4 ≤ k i ∧ cube (a i) (k i) ⊆ Λ) ∧ Ω = Finset.univ.biUnion (fun i => cube (a i) (k i)) ∧
        ∀ i : Fin m, ∃ b, cube b 3 ⊆ cube (a i.castSucc) (k i.castSucc) ∩ cube (a i.succ) (k i.succ)

end M5

end QD
