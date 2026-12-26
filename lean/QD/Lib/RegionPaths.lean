module

public import QD.Lib.PathRegion
public import QD.Defs.M8.Count
public import QD.Defs.M5.Graphs

/-!
# Library: sites of a region in corner coordinates and the orbital graph with deleted orbitals
-/

@[expose] public section

namespace QD.Lib.RegionPaths

open QD.Lib.PathRegion

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site with coordinates `t` along the inward directions of the corner `c`. -/
def site (c ε t' : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => c i + ε i * t' i

/-- The site of a point of the region. -/
def siteAt (c ε : Fin 3 → ℤ) (t : Fin 3 → ℕ) : Fin 3 → ℤ :=
  site c ε fun i => (t i : ℤ)

lemma siteAt_injective {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) : Function.Injective (siteAt c ε) := by
  intro t u h
  funext i
  have := congrFun h i
  simp only [siteAt, site] at this
  rcases hε i with e | e <;> rw [e] at this <;> omega

lemma orientedBox_zero (c ε : Fin 3 → ℤ) (len : ℕ) :
    QD.M8.orientedBox c ε 0 len = (Fintype.piFinset fun _ => Finset.range len).image (siteAt c ε) := by
  unfold QD.M8.orientedBox siteAt site
  refine Finset.image_congr fun t _ => ?_
  funext i
  simp

lemma isNNBond_siteAt {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {t u : Fin 3 → ℕ} (h : Adj1 t u) :
    IsNNBond (siteAt c ε t) (siteAt c ε u) := by
  unfold IsNNBond
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp only [siteAt, site]
  rcases hε i with e | e <;> rw [e] <;> omega

/-- The sites of `Λ` in the region. -/
def regionSites (Λ : Finset (Fin 3 → ℤ)) (c ε : Fin 3 → ℤ) (R : Finset (Fin 3 → ℕ)) : Finset Λ :=
  Finset.univ.filter fun x => x.1 ∈ R.image (siteAt c ε)

lemma mem_regionSites {c ε : Fin 3 → ℤ} {R : Finset (Fin 3 → ℕ)} {x : Λ} :
    x ∈ regionSites Λ c ε R ↔ ∃ t ∈ R, siteAt c ε t = x.1 := by
  simp [regionSites]

lemma card_regionSites_le (c ε : Fin 3 → ℤ) (R : Finset (Fin 3 → ℕ)) : (regionSites Λ c ε R).card ≤ R.card := by
  refine le_trans ?_ (Finset.card_image_le (s := R) (f := siteAt c ε))
  refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
  exact (Finset.mem_filter.1 hx).2

lemma mem_orbitalsOf {σ : Type*} {Ω : Finset σ} {p : σ × Fin M} : p ∈ orbitalsOf M Ω ↔ p.1 ∈ Ω := by
  simp [orbitalsOf]

/-- The orbital graph with the orbitals of `D` deleted. -/
def cutGraph (Ω : Finset Λ) (D : Finset (orbitalsOf M Ω)) : SimpleGraph (orbitalsOf M Ω) where
  Adj u v := (orbitalGraph (nnGraph Λ) Ω M).Adj u v ∧ u ∉ D ∧ v ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cutGraph_le (Ω : Finset Λ) (D : Finset (orbitalsOf M Ω)) : cutGraph Ω D ≤ orbitalGraph (nnGraph Λ) Ω M :=
  fun _ _ h => h.1

/-- Two surviving orbitals at the same or at neighbouring sites are joined. -/
lemma reach_near {Ω : Finset Λ} {D : Finset (orbitalsOf M Ω)} {u v : orbitalsOf M Ω} (hu : u ∉ D) (hv : v ∉ D)
    (h : u.1.1 = v.1.1 ∨ (nnGraph Λ).Adj u.1.1 v.1.1) : (cutGraph Ω D).Reachable u v := by
  by_cases e : u = v
  · subst e
    exact .refl _
  refine SimpleGraph.Adj.reachable ⟨?_, hu, hv⟩
  rw [orbitalGraph, SimpleGraph.fromRel_adj]
  exact ⟨e, Or.inl h⟩

lemma support_cutGraph {Ω : Finset Λ} {D : Finset (orbitalsOf M Ω)} {u v : orbitalsOf M Ω}
    (w : (cutGraph Ω D).Walk u v) (hu : u ∉ D) : ∀ x ∈ w.support, x ∉ D := by
  induction w with
  | nil => simpa using hu
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih h.2.2 x hx

/-- The orbitals `(x, o)` with `x ∈ 𝒜`, inside `Ω`. -/
def presOrbitals (Ω : Finset Λ) (𝒜 : Finset (Fin 3 → ℤ)) : Finset (orbitalsOf M Ω) :=
  Finset.univ.filter fun v => v.1.1.1 ∈ 𝒜

lemma mem_presOrbitals {Ω : Finset Λ} {𝒜 : Finset (Fin 3 → ℤ)} {v : orbitalsOf M Ω} :
    v ∈ presOrbitals (M := M) Ω 𝒜 ↔ v.1.1.1 ∈ 𝒜 := by
  simp [presOrbitals]

lemma card_presOrbitals {Ω : Finset Λ} {𝒜 : Finset (Fin 3 → ℤ)} (h : ∀ a ∈ 𝒜, ∃ x ∈ Ω, x.1 = a) :
    (presOrbitals (M := M) Ω 𝒜).card = 𝒜.card * M := by
  have e : 𝒜.card * M = (𝒜 ×ˢ (Finset.univ : Finset (Fin M))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [e]
  refine Finset.card_bij (fun v _ => (v.1.1.1, v.1.2)) (fun v hv => ?_) (fun v _ w _ hvw => ?_) fun b hb => ?_
  · exact Finset.mem_product.2 ⟨mem_presOrbitals.1 hv, Finset.mem_univ _⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  · obtain ⟨x, hx, hxb⟩ := h b.1 (Finset.mem_product.1 hb).1
    refine ⟨⟨(x, b.2), mem_orbitalsOf.2 hx⟩, mem_presOrbitals.2 ?_, Prod.ext hxb rfl⟩
    change x.1 ∈ 𝒜
    rw [hxb]
    exact (Finset.mem_product.1 hb).1

end QD.Lib.RegionPaths
