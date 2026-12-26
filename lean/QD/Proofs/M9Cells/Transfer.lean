module

public import QD.Defs.M8.Count
public import QD.Defs.M5.Linear
public import QD.Defs.M5.Graphs
public import QD.Proofs.M9Cells.Embed

/-!
# Change of cube for the local resolvent

proof of Lemma 14.5: "The auxiliary matrix … agrees with `H^Λ_1` on the entries with both ends in `Ω⁺`". For a cube
`Λa ⊆ Λ` containing `Ω` and all neighbours in `Λ` of the sites of `Ω`, a matrix `Ha` on `Λa` agreeing with `H` on the orbitals
of `Ω⁺` has the same boundaries `∂Ω`, `∂⁺Ω` and a local resolvent `G_Ω` that is a re-indexing of that of `H`; the conclusions of
Lemma 9.13 for `Ha` (written with `QD.rectBlock`) give `QD.M8.IsGoodPair` for `H` (written with `QD.orbProjSet`).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.M9Cells

variable {M : ℕ} {Λ Λa : Finset (Fin 3 → ℤ)}

/-- The inclusion of the sites of `Λa ⊆ Λ`. -/
def siteIncl (hsub : Λa ⊆ Λ) (x : Λa) : Λ :=
  ⟨x.1, hsub x.2⟩

/-- The inclusion of the orbitals of `Λa ⊆ Λ`. -/
def incl (hsub : Λa ⊆ Λ) (p : Λa × Fin M) : Λ × Fin M :=
  (siteIncl hsub p.1, p.2)

lemma incl_injective (hsub : Λa ⊆ Λ) : Function.Injective (incl (M := M) hsub) := by
  intro p q h
  simp only [incl, siteIncl, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

/-- The sites of `Λa` in a set `A ⊆ ℤ³` (`toΛ` of `QD.GPairs.Stmt`). -/
abbrev toA (Λa A : Finset (Fin 3 → ℤ)) : Finset Λa :=
  A.subtype (· ∈ Λa)

lemma mem_sitesOf {A : Finset Λ} {x : Λ} : x.1 ∈ M8.sitesOf A ↔ x ∈ A := by
  unfold M8.sitesOf
  simp

lemma mem_toA_sitesOf (hsub : Λa ⊆ Λ) {Ω : Finset Λ} {x : Λa} : x ∈ toA Λa (M8.sitesOf Ω) ↔ siteIncl hsub x ∈ Ω := by
  rw [Finset.mem_subtype]
  exact mem_sitesOf (x := siteIncl hsub x)

section Boundaries

variable (hsub : Λa ⊆ Λ) {Ω : Finset Λ} (hΩa : ∀ x ∈ Ω, x.1 ∈ Λa)
  (hnb : ∀ x ∈ Ω, ∀ y : Λ, (IsNNBond x.1 y.1 ∨ IsNNBond y.1 x.1) → y.1 ∈ Λa)
include hsub

lemma adj_iff {x y : Λa} : (nnGraph Λa).Adj x y ↔ (nnGraph Λ).Adj (siteIncl hsub x) (siteIncl hsub y) := by
  simp only [nnGraph, SimpleGraph.fromRel_adj, siteIncl, ne_eq, Subtype.mk.injEq]
  exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩, fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩

include hnb in
lemma mem_inner_iff (y : Λa) : y ∈ innerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω)) ↔
    siteIncl hsub y ∈ innerBoundary (nnGraph Λ) Ω := by
  unfold innerBoundary
  simp only [Finset.mem_filter, mem_toA_sitesOf hsub]
  refine and_congr_right fun hy => ⟨fun ⟨w, hw, ha⟩ => ⟨siteIncl hsub w, hw, (adj_iff hsub).1 ha⟩, fun ⟨w, hw, ha⟩ => ?_⟩
  have hw' : w.1 ∈ Λa := hnb _ hy w (by
    simp only [nnGraph, SimpleGraph.fromRel_adj] at ha
    exact ha.2)
  exact ⟨⟨w.1, hw'⟩, hw, (adj_iff hsub).2 ha⟩

include hΩa in
lemma mem_outer_iff (y : Λa) : y ∈ outerBoundary (nnGraph Λa) (toA Λa (M8.sitesOf Ω)) ↔
    siteIncl hsub y ∈ outerBoundary (nnGraph Λ) Ω := by
  unfold outerBoundary
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_toA_sitesOf hsub]
  refine and_congr_right fun _ => ⟨fun ⟨x, hx, ha⟩ => ⟨siteIncl hsub x, hx, (adj_iff hsub).1 ha⟩, fun ⟨x, hx, ha⟩ => ?_⟩
  exact ⟨⟨x.1, hΩa x hx⟩, hx, (adj_iff hsub).2 ha⟩

omit hsub in
include hΩa hnb in
lemma mem_regionPlus_sites {x : Λ} (hx : x ∈ M8.regionPlus Ω) : x.1 ∈ Λa := by
  unfold M8.regionPlus outerBoundary at hx
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with hx | ⟨-, w, hw, ha⟩
  · exact hΩa x hx
  · simp only [nnGraph, SimpleGraph.fromRel_adj] at ha
    exact hnb w hw x (ha.2.elim Or.inl Or.inr)

end Boundaries

/-- The orbitals of `Ω` seen from `Λa` and from `Λ`. -/
def eo (hsub : Λa ⊆ Λ) (Ω : Finset Λ) (u : {p // p ∈ orbitalsOf M (toA Λa (M8.sitesOf Ω))}) :
    {p // p ∈ orbitalsOf M Ω} :=
  ⟨incl hsub u.1, by
    have h := u.2
    unfold orbitalsOf at h ⊢
    rw [Finset.mem_product] at h ⊢
    exact ⟨(mem_toA_sitesOf hsub).1 h.1, Finset.mem_univ _⟩⟩

lemma eo_bijective (hsub : Λa ⊆ Λ) {Ω : Finset Λ} (hΩa : ∀ x ∈ Ω, x.1 ∈ Λa) :
    Function.Bijective (eo (M := M) hsub Ω) := by
  refine ⟨fun u v h => Subtype.ext (incl_injective hsub (congrArg Subtype.val h)), fun q => ?_⟩
  have hq := q.2
  unfold orbitalsOf at hq
  rw [Finset.mem_product] at hq
  refine ⟨⟨(⟨q.1.1.1, hΩa _ hq.1⟩, q.1.2), ?_⟩, ?_⟩
  · unfold orbitalsOf
    rw [Finset.mem_product]
    exact ⟨(mem_toA_sitesOf hsub).2 hq.1, Finset.mem_univ _⟩
  · rfl

lemma resolvent_submatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (A : Matrix β β ℂ) (z : ℂ) : matResolvent (A.submatrix e e) z = (matResolvent A z).submatrix e e := by
  unfold matResolvent
  have h : A.submatrix e e - z • (1 : Matrix α α ℂ) = (A - z • (1 : Matrix β β ℂ)).submatrix e e := by
    ext a b
    simp [one_apply, e.injective.eq_iff]
  rw [h, inv_submatrix_equiv]

end QD.M9Cells
