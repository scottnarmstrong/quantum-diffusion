module

public import QD.Defs.M8.Count
public import QD.Statements.M5.Paths
public import QD.Lib.RegionPaths

/-!
# Proposition 13.3, Step 1: disjoint paths from the prescribed orbitals to any large target set

proof of Proposition 13.3. A deletion of fewer than `(k_* + 1) M` orbitals removes at most `k_*` whole sites. One of the
`(k_* + 1) M` chains of the same orbital along `k_* + 1` consecutive sites survives and meets the connected part of the region, and
so does one of more than `M k_*³ + (k_* + 1) M` targets. Proposition 9.4 then gives the paths.
-/

@[expose] public section

namespace QD.Count

open QD.Lib.PathRegion QD.Lib.RegionPaths

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The prescribed sites in the coordinates of the corner. -/
lemma prescribed_coords {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {w k : ℕ} {𝒜 : Finset (Fin 3 → ℤ)}
    (h : QD.M8.IsPrescribedSites c ε w k 𝒜) :
    ∃ i : Fin 3, (∀ a ∈ 𝒜, ∃ α : Fin 3 → ℕ, siteAt c ε α = a ∧
        ∀ s ≤ k, Function.update α i (α i + s) ∈ QD.Lib.PathRegion.cube 0 w) ∧
      ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ∃ j, j ≠ i ∧ a j ≠ b j := by
  obtain ⟨-, i, hbox, hdist⟩ := h
  refine ⟨i, fun a ha => ?_, hdist⟩
  have hb : ∀ s ≤ k, ∃ t ∈ QD.Lib.PathRegion.cube 0 w, siteAt c ε t = a + (s : ℤ) • ε i • Pi.single i 1 := by
    intro s hs
    have := hbox a ha s hs
    rw [orientedBox_zero, Finset.mem_image] at this
    obtain ⟨t, ht, e⟩ := this
    refine ⟨t, mem_cube.2 fun j => ?_, e⟩
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ht j)
    simpa using this
  obtain ⟨α, -, hα⟩ := hb 0 (Nat.zero_le _)
  rw [Nat.cast_zero, zero_smul, add_zero] at hα
  refine ⟨α, hα, fun s hs => ?_⟩
  obtain ⟨t, ht, e⟩ := hb s hs
  have : t = Function.update α i (α i + s) := by
    refine siteAt_injective hε (e.trans ?_)
    rw [← hα]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, siteAt, site]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Pi.single_eq_same]
      push_cast
      ring
    · rw [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      ring
  rwa [this] at ht

/-- **Step 1 of Proposition 13.3**: `(k_* + 1) M` disjoint paths in the orbital graph of the region from the prescribed orbitals
to any
set of more than `M k_*³ + (k_* + 1) M` orbitals. -/
theorem hasDisjointPaths_region (hP : QD.Paths.Stmt) {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {L w k : ℕ} (hk : k + 2 ≤ w) (hwL : w ≤ L) (hΛ : ∀ t ∈ Fintype.piFinset fun _ => Finset.range L, siteAt c ε t ∈ Λ)
    {T : Finset (Fin 3 → ℕ)} {𝒜 : Finset (Fin 3 → ℤ)} (h𝒜 : QD.M8.IsPrescribedSites c ε w k 𝒜)
    (Ω : Finset Λ) (hΩ : Ω = regionSites Λ c ε (region L w T)) (J : Finset (orbitalsOf M Ω))
    (hJ : M * k ^ 3 + (k + 1) * M < J.card) :
    (presOrbitals (M := M) Ω 𝒜).card = (k + 1) * M ∧
      HasDisjointPaths (orbitalGraph (nnGraph Λ) Ω M) (presOrbitals Ω 𝒜) J := by
  classical
  set R := region L w T with hR
  obtain ⟨i, hcoord, hdist⟩ := prescribed_coords hε h𝒜
  have hcard𝒜 : 𝒜.card = k + 1 := h𝒜.1
  have hcorner : QD.Lib.PathRegion.cube 0 w ⊆ R := Finset.subset_union_left
  have hsite : ∀ t ∈ R, ∃ x ∈ Ω, x.1 = siteAt c ε t := fun t ht =>
    ⟨⟨siteAt c ε t, hΛ t (region_subset_range hwL T ht)⟩, by
      rw [hΩ]
      exact mem_regionSites.2 ⟨t, ht, rfl⟩, rfl⟩
  have hcardA : (presOrbitals (M := M) Ω 𝒜).card = (k + 1) * M := by
    rw [card_presOrbitals, hcard𝒜]
    intro a ha
    obtain ⟨α, hα, hα'⟩ := hcoord a ha
    have h0 := hα' 0 (Nat.zero_le _)
    rw [add_zero, Function.update_eq_self] at h0
    obtain ⟨x, hx, e⟩ := hsite α (hcorner h0)
    exact ⟨x, hx, e.trans hα⟩
  refine ⟨hcardA, ?_⟩
  suffices h : ∀ D : Finset (orbitalsOf M Ω), D.card < (presOrbitals (M := M) Ω 𝒜).card →
      ∃ a ∈ presOrbitals (M := M) Ω 𝒜, a ∉ D ∧ ∃ b ∈ J, b ∉ D ∧ (cutGraph Ω D).Reachable a b by
    obtain ⟨t, p, hfam, -⟩ := hP _ (orbitalGraph (nnGraph Λ) Ω M) (presOrbitals Ω 𝒜) J (by omega)
      fun D hD => by
        obtain ⟨a, ha, haD, b, hb, hbD, ⟨q⟩⟩ := h D hD
        refine ⟨a, ha, haD, b, hb, hbD, q.mapLe (cutGraph_le Ω D), fun v hv => ?_⟩
        rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
        exact support_cutGraph q haD v hv
    exact ⟨t, p, hfam⟩
  intro D hD
  rw [hcardA] at hD
  -- the deleted sites
  set B := R.filter fun t => ∀ v : orbitalsOf M Ω, v.1.1.1 = siteAt c ε t → v ∈ D with hBd
  have horb : ∀ t ∈ R, ∀ o : Fin M, ∃ v : orbitalsOf M Ω, v.1.1.1 = siteAt c ε t ∧ v.1.2 = o := by
    intro t ht o
    obtain ⟨x, hx, e⟩ := hsite t ht
    exact ⟨⟨(x, o), mem_orbitalsOf.2 hx⟩, e, rfl⟩
  have hBcard : B.card ≤ k := by
    have h1 : B.card * M ≤ D.card := by
      have e : B.card * M = ((B ×ˢ (Finset.univ : Finset (Fin M))).image fun b => (siteAt c ε b.1, b.2)).card := by
        rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        intro b b' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (siteAt_injective hε h1) h2
      rw [e]
      refine le_trans (Finset.card_le_card fun q hq => ?_)
        (Finset.card_image_le (s := D) (f := fun v => (v.1.1.1, v.1.2)))
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hbR, hall⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hb).1
      obtain ⟨v, hv1, hv2⟩ := horb b.1 hbR b.2
      exact Finset.mem_image.2 ⟨v, hall v hv1, Prod.ext hv1 hv2⟩
    by_contra hc
    have : (k + 1) * M ≤ B.card * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hsurv : ∀ t ∈ R, Free B t → ∃ v : orbitalsOf M Ω, v.1.1.1 = siteAt c ε t ∧ v ∉ D := by
    intro t ht hf
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := hf
    exact hj (Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩, rfl⟩)
  -- paths of the free points lift to the orbital graph
  have hlift : ∀ t t' : Fin 3 → ℕ, (stepGraph {u | u ∈ R ∧ Free B u}).Reachable t t' →
      ∀ u v : orbitalsOf M Ω, u ∉ D → v ∉ D → u.1.1.1 = siteAt c ε t → v.1.1.1 = siteAt c ε t' →
        (cutGraph Ω D).Reachable u v := by
    rintro t t' ⟨q⟩
    induction q with
    | nil =>
      intro u v hu hv e1 e2
      exact reach_near hu hv (Or.inl (Subtype.ext (e1.trans e2.symm)))
    | @cons a b d hab p ih =>
      intro u v hu hv e1 e2
      rw [stepGraph, SimpleGraph.fromRel_adj] at hab
      have hb : (b ∈ R ∧ Free B b) ∧ (Adj1 a b ∨ Adj1 b a) := by
        rcases hab.2 with h | h
        · exact ⟨h.2.1, Or.inl h.2.2⟩
        · exact ⟨h.1, Or.inr h.2.2⟩
      obtain ⟨z, hz, hzD⟩ := hsurv b hb.1.1 hb.1.2
      have hadj : (nnGraph Λ).Adj u.1.1 z.1.1 := by
        rw [nnGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => hab.1 (siteAt_injective (c := c) hε (by rw [← e1, ← hz, h])), ?_⟩
        rw [e1, hz]
        exact hb.2.imp (isNNBond_siteAt hε) (isNNBond_siteAt hε)
      exact (reach_near hu hzD (Or.inr hadj)).trans (ih z v hzD hv hz e2)
  obtain ⟨h0, hreach⟩ := reach_region (L := L) (w := w) (T := T) (B := B) (by omega)
  -- a surviving chain
  have hchain : ∃ a ∈ 𝒜, ∃ α : Fin 3 → ℕ, siteAt c ε α = a ∧ (∀ s ≤ k, Function.update α i (α i + s) ∈ R) ∧
      ∃ o : Fin M, ∀ s ≤ k, ∀ v : orbitalsOf M Ω,
        v.1.1.1 = siteAt c ε (Function.update α i (α i + s)) → v.1.2 = o → v ∉ D := by
    by_contra hcon
    have hex : ∀ b : ↥(𝒜 ×ˢ (Finset.univ : Finset (Fin M))), ∃ v ∈ D, v.1.2 = b.1.2 ∧
        ∀ j, j ≠ i → v.1.1.1 j = b.1.1 j := by
      intro b
      have hb1 := (Finset.mem_product.1 b.2).1
      obtain ⟨α, hα, hα'⟩ := hcoord b.1.1 hb1
      by_contra h
      refine hcon ⟨b.1.1, hb1, α, hα, fun s hs => hcorner (hα' s hs), b.1.2, fun s _ v e1 e2 hvD => ?_⟩
      refine h ⟨v, hvD, e2, fun j hj => ?_⟩
      rw [e1, ← hα]
      simp only [siteAt, site, Function.update_of_ne hj]
    choose f hf using hex
    have hinj : Function.Injective fun b => (⟨f b, (hf b).1⟩ : D) := by
      intro b b' h
      have h' : f b = f b' := congrArg Subtype.val h
      refine Subtype.ext (Prod.ext ?_ (by rw [← (hf b).2.1, ← (hf b').2.1, h']))
      by_contra hne
      obtain ⟨j, hj, hne'⟩ := hdist b.1.1 (Finset.mem_product.1 b.2).1 b'.1.1 (Finset.mem_product.1 b'.2).1 hne
      exact hne' (by rw [← (hf b).2.2 j hj, ← (hf b').2.2 j hj, h'])
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard𝒜] at hle
    omega
  obtain ⟨a, ha, α, hα, hαR, o, ho⟩ := hchain
  have hz : ∀ s, ∃ v : orbitalsOf M Ω, s ≤ k → v.1.1.1 = siteAt c ε (Function.update α i (α i + s)) ∧ v.1.2 = o := by
    intro s
    by_cases hs : s ≤ k
    · obtain ⟨v, hv⟩ := horb _ (hαR s hs) o
      exact ⟨v, fun _ => hv⟩
    · obtain ⟨v, -⟩ := horb _ (hαR 0 (Nat.zero_le _)) o
      exact ⟨v, fun h => absurd h hs⟩
  choose z hz using hz
  have hzD : ∀ s ≤ k, z s ∉ D := fun s hs => ho s hs _ (hz s hs).1 (hz s hs).2
  have hzr : ∀ s ≤ k, (cutGraph Ω D).Reachable (z 0) (z s) := by
    intro s
    induction s with
    | zero => exact fun _ => .refl _
    | succ s ih =>
      intro hs
      refine (ih (by omega)).trans (reach_near (hzD s (by omega)) (hzD _ hs) (Or.inr ?_))
      have hadj1 : Adj1 (Function.update α i (α i + s)) (Function.update α i (α i + (s + 1))) := by
        unfold Adj1
        have : ∀ j, ((Function.update α i (α i + s) j : ℤ) - Function.update α i (α i + (s + 1)) j).natAbs =
            if j = i then 1 else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, Function.update_self, ite_eq_left rfl]
            omega
          · simp [hj]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hnn := isNNBond_siteAt (c := c) hε hadj1
      rw [← (hz s (by omega)).1, ← (hz _ hs).1] at hnn
      rw [nnGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => ?_, Or.inl hnn⟩
      unfold IsNNBond at hnn
      rw [h] at hnn
      simp at hnn
  obtain ⟨s, hs, hfree⟩ : ∃ s ≤ k, Free B (Function.update α i (α i + s)) := by
    have : ∃ x ∈ (Finset.range (k + 1)).image (fun s => α i + s), x ∉ B.image fun t => t i := by
      refine Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt Finset.card_image_le ?_)
      rw [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
      omega
    obtain ⟨x, hx, hxn⟩ := this
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨s, Finset.mem_range_succ_iff.1 hs, i, ?_⟩
    rwa [Function.update_self]
  -- a surviving target in the connected part
  obtain ⟨b, hbJ, hbD, t, ht, hbt, htf⟩ : ∃ b ∈ J, b ∉ D ∧ ∃ t ∈ R, b.1.1.1 = siteAt c ε t ∧ Free B t := by
    by_contra hcon
    set Z := Fintype.piFinset fun j => B.image fun t => t j with hZ
    have hsub : J \ D ⊆ Finset.univ.filter fun v : orbitalsOf M Ω => v.1.1.1 ∈ Z.image (siteAt c ε) := by
      intro v hv
      obtain ⟨hvJ, hvD⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨t, ht, e⟩ := mem_regionSites.1 ((Finset.ext_iff.1 hΩ v.1.1).1 (mem_orbitalsOf.1 v.2))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨t, ?_, e⟩⟩
      rw [hZ, Fintype.mem_piFinset]
      intro j
      by_contra hj
      exact hcon ⟨v, hvJ, hvD, t, ht, e.symm, j, hj⟩
    have h1 : (Finset.univ.filter fun v : orbitalsOf M Ω => v.1.1.1 ∈ Z.image (siteAt c ε)).card ≤
        (Z.image (siteAt c ε) ×ˢ (Finset.univ : Finset (Fin M))).card := by
      refine Finset.card_le_card_of_injOn (fun v => (v.1.1.1, v.1.2)) (fun v hv => ?_) fun v _ v' _ h => ?_
      · exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hv).2, Finset.mem_univ _⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    have h2 : (Z.image (siteAt c ε)).card ≤ k ^ 3 := by
      refine Finset.card_image_le.trans ?_
      rw [hZ, Fintype.card_piFinset, Fin.prod_univ_three, pow_three, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Finset.card_image_le.trans hBcard) (Finset.card_image_le.trans hBcard))
        (Finset.card_image_le.trans hBcard)
    have h3 := (Finset.card_le_card hsub).trans h1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h3
    have h4 := h3.trans (Nat.mul_le_mul_right M h2)
    have h5 := Finset.le_card_sdiff D J
    rw [mul_comm] at hJ
    omega
  -- assembly
  have h00 := hαR 0 (Nat.zero_le _)
  have hz0A : z 0 ∈ presOrbitals (M := M) Ω 𝒜 := by
    refine mem_presOrbitals.2 ?_
    rw [(hz 0 (Nat.zero_le _)).1, add_zero, Function.update_eq_self, hα]
    exact ha
  refine ⟨z 0, hz0A, hzD 0 (Nat.zero_le _), b, hbJ, hbD, (hzr s hs).trans ?_⟩
  have h1 := hreach _ (hαR s hs) hfree
  have h2 := hreach t ht htf
  exact hlift _ t (h1.symm.trans h2) _ _ (hzD s hs) hbD (hz s hs).1 hbt

end QD.Count
