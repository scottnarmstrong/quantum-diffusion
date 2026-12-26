module

public import QD.Lib.RegionPaths
public import QD.Lib.L1Shells
public import QD.Statements.M5.Paths
public import QD.Statements.M14.OutwardRaysClaim

/-!
# Lemma 19.6, Step 3: disjoint paths from the orbitals of `𝒜` to any large set of orbitals

proof of Lemma 19.6. The region is the union of cubes along lattice paths (in the coordinates of a corner `c`)
with the ball `𝖢` deleted. Deleting fewer than `k = M|𝒜|` orbitals leaves one ray of the same orbital, followed outwards
from `𝒜` along the first coordinate (`OutwardRaysClaim`), intact; it reaches a point with an unmarked coordinate, where marked
coordinates are those of `𝖢` and of the deleted sites. These points are connected (`reach_region`), and so is one surviving
orbital of any set of more than `M(|𝖢| + |𝒜|)³ + kM` orbitals. Proposition 9.4 gives the paths
(`hasDisjointPaths_ext`).
-/

@[expose] public section

namespace QD.M14Exterior

open QD.Lib.PathRegion QD.Lib.RegionPaths QD.Lib.L1Shells

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orientation of the corner coordinates. -/
def unitDir : Fin 3 → ℤ := fun _ => 1

lemma unitDir_cases : ∀ i, unitDir i = 1 ∨ unitDir i = -1 := fun _ => Or.inl rfl

lemma siteAt_unitDir_apply (c : Fin 3 → ℤ) (t : Fin 3 → ℕ) (i : Fin 3) : siteAt c unitDir t i = c i + t i := by
  simp [siteAt, site, unitDir]

/-- The sites of the region outside the ball `Bl`. -/
def extRegion (Λ : Finset (Fin 3 → ℤ)) (c : Fin 3 → ℤ) (R : Finset (Fin 3 → ℕ)) (Bl : Finset (Fin 3 → ℤ)) : Finset Λ :=
  (regionSites Λ c unitDir R).filter fun x => x.1 ∉ Bl

lemma mem_extRegion {c : Fin 3 → ℤ} {R : Finset (Fin 3 → ℕ)} {Bl : Finset (Fin 3 → ℤ)} {x : Λ} :
    x ∈ extRegion Λ c R Bl ↔ (∃ t ∈ R, siteAt c unitDir t = x.1) ∧ x.1 ∉ Bl := by
  rw [extRegion, Finset.mem_filter, mem_regionSites]

/-- Paths of points with an unmarked coordinate lift to the orbital graph with the orbitals of `D` deleted. -/
lemma lift_reach {Ω : Finset Λ} {D : Finset (orbitalsOf M Ω)} {c : Fin 3 → ℤ} {S : Set (Fin 3 → ℕ)}
    (hsurv : ∀ t ∈ S, ∃ v : orbitalsOf M Ω, v.1.1.1 = siteAt c unitDir t ∧ v ∉ D) {t t' : Fin 3 → ℕ}
    (h : (stepGraph S).Reachable t t') :
    ∀ u v : orbitalsOf M Ω, u ∉ D → v ∉ D → u.1.1.1 = siteAt c unitDir t → v.1.1.1 = siteAt c unitDir t' →
      (cutGraph Ω D).Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil =>
    intro u v hu hv e1 e2
    exact reach_near hu hv (Or.inl (Subtype.ext (e1.trans e2.symm)))
  | @cons a b d hab rest ih =>
    intro u v hu hv e1 e2
    rw [stepGraph, SimpleGraph.fromRel_adj] at hab
    obtain ⟨hne, hrel⟩ := hab
    have hbS : b ∈ S := hrel.elim (fun h => h.2.1) (fun h => h.1)
    have hadj1 : Adj1 a b ∨ Adj1 b a := hrel.imp (fun h => h.2.2) (fun h => h.2.2)
    obtain ⟨y, hy, hyD⟩ := hsurv b hbS
    refine (reach_near hu hyD (Or.inr ?_)).trans (ih y v hyD hv hy e2)
    rw [nnGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun e => hne (siteAt_injective (c := c) unitDir_cases ?_), ?_⟩
    · rw [← e1, ← hy, e]
    · rw [e1, hy]
      exact hadj1.imp (isNNBond_siteAt unitDir_cases) (isNNBond_siteAt unitDir_cases)

/-- The ray from `a` along the first coordinate, away from `x₀`. -/
def outRay (x₀ a : Fin 3 → ℤ) (m : ℕ) : Fin 3 → ℤ :=
  a + ((m : ℤ) * (if x₀ 0 ≤ a 0 then 1 else -1)) • coordVec 0

lemma outRay_apply_zero (x₀ a : Fin 3 → ℤ) (m : ℕ) :
    outRay x₀ a m 0 = a 0 + m * (if x₀ 0 ≤ a 0 then 1 else -1) := by
  unfold outRay
  split_ifs <;> simp [coordVec]

lemma isNNBond_outRay (x₀ a : Fin 3 → ℤ) (m : ℕ) : IsNNBond (outRay x₀ a m) (outRay x₀ a (m + 1)) := by
  unfold IsNNBond
  rw [Fin.sum_univ_three]
  simp only [outRay, coordVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp <;> omega

lemma outRay_ne_succ (x₀ a : Fin 3 → ℤ) (m : ℕ) : outRay x₀ a m ≠ outRay x₀ a (m + 1) := by
  intro h
  have := congrFun h 0
  rw [outRay_apply_zero, outRay_apply_zero] at this
  split_ifs at this <;> push_cast at this <;> omega

lemma abs_sub_le_norm1 (x y : Fin 3 → ℤ) (i : Fin 3) : |x i - y i| ≤ Site.norm1 (x - y) := by
  unfold Site.norm1
  exact Finset.single_le_sum (f := fun j => |(x - y) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- **Disjoint paths in the exterior region**, for any region `R` whose points with an unmarked coordinate are connected
and any set `Bl` of sites in the ball of radius `l`. -/
theorem hasDisjointPaths_gen (hP : QD.Paths.Stmt) (hRays : QD.OutwardRaysClaim.Stmt) {x₀ c : Fin 3 → ℤ} {l : ℕ}
    {w r₀ : ℕ} {R : Finset (Fin 3 → ℕ)} {Bl : Finset (Fin 3 → ℤ)}
    (hreachR : ∀ B : Finset (Fin 3 → ℕ), B.card + 2 ≤ w →
      ∃ h0, ∀ t ∈ R, Free B t → (stepGraph {u | u ∈ R ∧ Free B u}).Reachable h0 t)
    (hΛ : ∀ t ∈ R, siteAt c unitDir t ∈ Λ)
    (hbox : ∀ y : Fin 3 → ℤ, (∀ i, |y i - x₀ i| ≤ r₀) → ∃ t ∈ R, siteAt c unitDir t = y)
    (hBl : ∀ y ∈ Bl, Site.norm1 (y - x₀) ≤ l)
    {𝒜 : Finset (Fin 3 → ℤ)} (h𝒜 : 𝒜 ⊆ shellSet x₀ (l + 1))
    (hr₀ : l + 1 + (Bl.card + 𝒜.card) ≤ r₀) (hw : Bl.card + 𝒜.card + 2 ≤ w)
    {Ω : Finset Λ} (hΩ : ∀ x : Λ, x ∈ Ω ↔ (∃ t ∈ R, siteAt c unitDir t = x.1) ∧ x.1 ∉ Bl)
    (J₀ : Finset (orbitalsOf M Ω)) (hJ : M * (Bl.card + 𝒜.card) ^ 3 + 𝒜.card * M < J₀.card) :
    (presOrbitals (M := M) Ω 𝒜).card = 𝒜.card * M ∧
      HasDisjointPaths (orbitalGraph (nnGraph Λ) Ω M) (presOrbitals Ω 𝒜) J₀ := by
  classical
  set m₀ := Bl.card + 𝒜.card with hm₀
  obtain ⟨hray1, hray2, -⟩ := hRays x₀
  have hraydef : ∀ a m, outRay x₀ a m = a + ((m : ℤ) * (if x₀ 0 ≤ a 0 then 1 else -1)) • coordVec 0 :=
    fun _ _ => rfl
  -- the sites of the region outside the ball
  have hsiteΩ : ∀ t ∈ R, siteAt c unitDir t ∉ Bl → ∃ x ∈ Ω, x.1 = siteAt c unitDir t := fun t ht hb =>
    ⟨⟨_, hΛ t ht⟩, (hΩ _).2 ⟨⟨t, ht, rfl⟩, hb⟩, rfl⟩
  have horb : ∀ t ∈ R, siteAt c unitDir t ∉ Bl → ∀ o : Fin M,
      ∃ v : (orbitalsOf M Ω), v.1.1.1 = siteAt c unitDir t ∧ v.1.2 = o := by
    intro t ht hb o
    obtain ⟨x, hx, e⟩ := hsiteΩ t ht hb
    exact ⟨⟨(x, o), mem_orbitalsOf.2 hx⟩, e, rfl⟩
  -- the rays lie in the region, outside the ball
  have hrayS : ∀ a ∈ 𝒜, ∀ m, outRay x₀ a m ∈ shellSet x₀ (l + 1 + m) := fun a ha m => by
    rw [hraydef]
    exact hray1 (l + 1) a (h𝒜 ha) m
  have hrayB : ∀ a ∈ 𝒜, ∀ m, outRay x₀ a m ∉ Bl := by
    intro a ha m hm
    have h1 := mem_shellSet.1 (hrayS a ha m)
    have h2 := hBl _ hm
    push_cast at h1
    omega
  have hrayR : ∀ a ∈ 𝒜, ∀ m ≤ m₀, ∃ t ∈ R, siteAt c unitDir t = outRay x₀ a m := by
    intro a ha m hm
    refine hbox _ fun i => (abs_sub_le_norm1 _ _ i).trans ?_
    rw [mem_shellSet.1 (hrayS a ha m)]
    have : l + 1 + m ≤ r₀ := by omega
    exact_mod_cast this
  -- the prescribed orbitals
  have hcardI : (presOrbitals (M := M) Ω 𝒜).card = 𝒜.card * M := by
    refine card_presOrbitals fun a ha => ?_
    obtain ⟨t, ht, e⟩ := hrayR a ha 0 (Nat.zero_le _)
    have e0 : outRay x₀ a 0 = a := by simp [outRay]
    rw [e0] at e
    obtain ⟨x, hx, ex⟩ := hsiteΩ t ht (by rw [e, ← e0]; exact hrayB a ha 0)
    exact ⟨x, hx, ex.trans e⟩
  refine ⟨hcardI, ?_⟩
  suffices h : ∀ D : Finset (orbitalsOf M Ω), D.card < (presOrbitals (M := M) Ω 𝒜).card →
      ∃ a ∈ presOrbitals (M := M) Ω 𝒜, a ∉ D ∧ ∃ b ∈ J₀, b ∉ D ∧ (cutGraph Ω D).Reachable a b by
    obtain ⟨t, p, hfam, -⟩ := hP _ (orbitalGraph (nnGraph Λ) Ω M) (presOrbitals Ω 𝒜) J₀ (by omega) fun D hD => by
      obtain ⟨a, ha, haD, b, hb, hbD, ⟨q⟩⟩ := h D hD
      refine ⟨a, ha, haD, b, hb, hbD, q.mapLe (cutGraph_le Ω D), fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
      exact support_cutGraph q haD v hv
    exact ⟨t, p, hfam⟩
  intro D hD
  rw [hcardI] at hD
  -- the marked points: the ball and the sites all of whose orbitals are deleted
  set Bdel := R.filter fun t => siteAt c unitDir t ∉ Bl ∧ ∀ v : (orbitalsOf M Ω), v.1.1.1 = siteAt c unitDir t → v ∈ D with hBdeldef
  set Bm := R.filter (fun t => siteAt c unitDir t ∈ Bl) ∪ Bdel with hBm
  have hBdelc : Bdel.card < 𝒜.card := by
    have h1 : Bdel.card * M ≤ D.card := by
      have e : Bdel.card * M = (Bdel ×ˢ (Finset.univ : Finset (Fin M))).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [e]
      refine le_trans (Finset.card_le_card_of_injOn (fun b => (siteAt c unitDir b.1, b.2))
        (t := D.image fun v => (v.1.1.1, v.1.2)) (fun b hb => ?_) fun b _ b' _ h => ?_) Finset.card_image_le
      · obtain ⟨hbR, hbB, hall⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hb).1
        obtain ⟨v, hv1, hv2⟩ := horb b.1 hbR hbB b.2
        exact Finset.mem_image.2 ⟨v, hall v hv1, Prod.ext hv1 hv2⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (siteAt_injective unitDir_cases h1) h2
    by_contra hcon
    have : 𝒜.card * M ≤ Bdel.card * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hBball : (R.filter fun t => siteAt c unitDir t ∈ Bl).card ≤ Bl.card :=
    Finset.card_le_card_of_injOn (siteAt c unitDir) (fun t ht => (Finset.mem_filter.1 ht).2)
      (siteAt_injective unitDir_cases).injOn
  have hBmcard : Bm.card < m₀ := (Finset.card_union_le _ _).trans_lt (by omega)
  have hsurv : ∀ t ∈ R, Free Bm t → ∃ v : (orbitalsOf M Ω), v.1.1.1 = siteAt c unitDir t ∧ v ∉ D := by
    intro t ht hf
    have htB : t ∉ Bm := by
      intro htB
      obtain ⟨i, hi⟩ := hf
      exact hi (Finset.mem_image.2 ⟨t, htB, rfl⟩)
    rw [hBm, Finset.mem_union, not_or, hBdeldef, Finset.mem_filter, Finset.mem_filter] at htB
    have hb : siteAt c unitDir t ∉ Bl := fun h => htB.1 ⟨ht, h⟩
    have hnot : ¬ ∀ v : (orbitalsOf M Ω), v.1.1.1 = siteAt c unitDir t → v ∈ D := fun h => htB.2 ⟨ht, hb, h⟩
    push Not at hnot
    exact hnot
  obtain ⟨h0, hreach⟩ := hreachR Bm (by omega)
  -- a surviving ray
  have hsurvRay : ∃ a ∈ 𝒜, ∃ o : Fin M, ∀ m ≤ m₀, ∀ v : (orbitalsOf M Ω), v.1.1.1 = outRay x₀ a m → v.1.2 = o → v ∉ D := by
    by_contra hcon
    push Not at hcon
    have hex : ∀ b : ↥(𝒜 ×ˢ (Finset.univ : Finset (Fin M))), ∃ v ∈ D, v.1.2 = b.1.2 ∧
        ∃ m, v.1.1.1 = outRay x₀ b.1.1 m := by
      intro b
      obtain ⟨m, -, v, hv1, hv2, hvD⟩ := hcon b.1.1 (Finset.mem_product.1 b.2).1 b.1.2
      exact ⟨v, hvD, hv2, m, hv1⟩
    choose f hf using hex
    have hinj : Function.Injective fun b => (⟨f b, (hf b).1⟩ : D) := by
      intro b b' h
      have h' : f b = f b' := congrArg Subtype.val h
      obtain ⟨m, hm⟩ := (hf b).2.2
      obtain ⟨m', hm'⟩ := (hf b').2.2
      refine Subtype.ext (Prod.ext ?_ (by rw [← (hf b).2.1, ← (hf b').2.1, h']))
      by_contra hne
      refine hray2 (l + 1) b.1.1 (h𝒜 (Finset.mem_product.1 b.2).1) b'.1.1 (h𝒜 (Finset.mem_product.1 b'.2).1) hne m m' ?_
      change outRay x₀ b.1.1 m = outRay x₀ b'.1.1 m'
      rw [← hm, ← hm', h']
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨a, ha, o, ho⟩ := hsurvRay
  have hz : ∀ m, ∃ v : (orbitalsOf M Ω), m ≤ m₀ → v.1.1.1 = outRay x₀ a m ∧ v.1.2 = o := by
    intro m
    by_cases hm : m ≤ m₀
    · obtain ⟨t, ht, e⟩ := hrayR a ha m hm
      obtain ⟨v, hv1, hv2⟩ := horb t ht (by rw [e]; exact hrayB a ha m) o
      exact ⟨v, fun _ => ⟨hv1.trans e, hv2⟩⟩
    · obtain ⟨t, ht, e⟩ := hrayR a ha 0 (Nat.zero_le _)
      obtain ⟨v, -⟩ := horb t ht (by rw [e]; exact hrayB a ha 0) o
      exact ⟨v, fun h => absurd h hm⟩
  choose z hz using hz
  have hzD : ∀ m ≤ m₀, z m ∉ D := fun m hm => ho m hm _ (hz m hm).1 (hz m hm).2
  have hzr : ∀ m ≤ m₀, (cutGraph Ω D).Reachable (z 0) (z m) := by
    intro m
    induction m with
    | zero => exact fun _ => .refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (reach_near (hzD m (by omega)) (hzD _ hm) (Or.inr ?_))
      rw [nnGraph, SimpleGraph.fromRel_adj, (hz m (by omega)).1, (hz _ hm).1]
      refine ⟨fun h => outRay_ne_succ x₀ a m ?_, Or.inl (isNNBond_outRay x₀ a m)⟩
      exact (hz m (by omega)).1.symm.trans ((congrArg Subtype.val h).trans (hz _ hm).1)
  -- a point of the ray with an unmarked first coordinate
  obtain ⟨m, hm, t, ht, et, hfree⟩ : ∃ m ≤ m₀, ∃ t ∈ R, siteAt c unitDir t = outRay x₀ a m ∧ Free Bm t := by
    choose! τ hτR hτ using hrayR a ha
    have hval : ∀ m ≤ m₀, (τ m 0 : ℤ) = outRay x₀ a m 0 - c 0 := by
      intro m hm
      have := congrFun (hτ m hm) 0
      rw [siteAt_unitDir_apply] at this
      omega
    have hinj : Set.InjOn (fun m => τ m 0) (Finset.range (m₀ + 1)) := by
      intro m hm m' hm' h
      have h1 := hval m (Finset.mem_range_succ_iff.1 hm)
      have h2 := hval m' (Finset.mem_range_succ_iff.1 hm')
      simp only at h
      rw [h, outRay_apply_zero] at h1
      rw [outRay_apply_zero] at h2
      have h3 : (m : ℤ) * (if x₀ 0 ≤ a 0 then 1 else -1) = (m' : ℤ) * (if x₀ 0 ≤ a 0 then 1 else -1) := by
        linarith
      split_ifs at h3 <;> omega
    obtain ⟨x, hx, hxn⟩ : ∃ x ∈ (Finset.range (m₀ + 1)).image fun m => τ m 0, x ∉ Bm.image fun u => u 0 := by
      refine Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt Finset.card_image_le ?_)
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      omega
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have hm' := Finset.mem_range_succ_iff.1 hm
    exact ⟨m, hm', τ m, hτR m hm', hτ m hm', 0, hxn⟩
  -- a surviving orbital of `J₀` at a point with an unmarked coordinate
  obtain ⟨b, hbJ, hbD, t', ht', hbt, htf⟩ : ∃ b ∈ J₀, b ∉ D ∧ ∃ t ∈ R, b.1.1.1 = siteAt c unitDir t ∧ Free Bm t := by
    by_contra hcon
    set Z := Fintype.piFinset fun j => Bm.image fun u => u j with hZ
    have hsub : J₀ \ D ⊆ Finset.univ.filter fun v : (orbitalsOf M Ω) => v.1.1.1 ∈ Z.image (siteAt c unitDir) := by
      intro v hv
      obtain ⟨hvJ, hvD⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨⟨t, ht, e⟩, -⟩ := (hΩ _).1 (mem_orbitalsOf.1 v.2)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨t, ?_, e⟩⟩
      rw [hZ, Fintype.mem_piFinset]
      intro j
      by_contra hj
      exact hcon ⟨v, hvJ, hvD, t, ht, e.symm, j, hj⟩
    have h1 : (Finset.univ.filter fun v : (orbitalsOf M Ω) => v.1.1.1 ∈ Z.image (siteAt c unitDir)).card ≤
        (Z.image (siteAt c unitDir) ×ˢ (Finset.univ : Finset (Fin M))).card := by
      refine Finset.card_le_card_of_injOn (fun v => (v.1.1.1, v.1.2)) (fun v hv => ?_) fun v _ v' _ h => ?_
      · exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hv).2, Finset.mem_univ _⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    have h2 : (Z.image (siteAt c unitDir)).card ≤ m₀ ^ 3 := by
      refine Finset.card_image_le.trans ?_
      rw [hZ, Fintype.card_piFinset, Fin.prod_univ_three, pow_three, ← mul_assoc]
      have hb : (Bm.image fun u => u 0).card ≤ m₀ := Finset.card_image_le.trans hBmcard.le
      have hb1 : (Bm.image fun u => u 1).card ≤ m₀ := Finset.card_image_le.trans hBmcard.le
      have hb2 : (Bm.image fun u => u 2).card ≤ m₀ := Finset.card_image_le.trans hBmcard.le
      exact Nat.mul_le_mul (Nat.mul_le_mul hb hb1) hb2
    have h3 := (Finset.card_le_card hsub).trans h1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h3
    have h4 := h3.trans (Nat.mul_le_mul_right M h2)
    have h5 := Finset.le_card_sdiff D J₀
    have h6 : m₀ ^ 3 * M = M * m₀ ^ 3 := mul_comm _ _
    omega
  -- assembly
  have hz0 : z 0 ∈ presOrbitals (M := M) Ω 𝒜 := by
    refine mem_presOrbitals.2 ?_
    rw [(hz 0 (Nat.zero_le _)).1]
    simpa [outRay] using ha
  refine ⟨z 0, hz0, hzD 0 (Nat.zero_le _), b, hbJ, hbD, (hzr m hm).trans ?_⟩
  have h1 := hreach t ht hfree
  have h2 := hreach t' ht' htf
  exact lift_reach (fun t ht => hsurv t ht.1 ht.2) (h1.symm.trans h2) _ _ (hzD m hm) hbD ((hz m hm).1.trans et.symm) hbt

/-- **Disjoint paths in the exterior region** of the union of cubes along lattice paths. -/
theorem hasDisjointPaths_ext (hP : QD.Paths.Stmt) (hRays : QD.OutwardRaysClaim.Stmt) {x₀ c : Fin 3 → ℤ} {l : ℕ}
    {L w r₀ : ℕ} {T : Finset (Fin 3 → ℕ)} (hΛ : ∀ t ∈ region L w T, siteAt c unitDir t ∈ Λ)
    (hbox : ∀ y : Fin 3 → ℤ, (∀ i, |y i - x₀ i| ≤ r₀) → ∃ t ∈ region L w T, siteAt c unitDir t = y)
    {𝒜 : Finset (Fin 3 → ℤ)} (h𝒜 : 𝒜 ⊆ shellSet x₀ (l + 1))
    (hr₀ : l + 1 + ((shellBall x₀ l).card + 𝒜.card) ≤ r₀) (hw : (shellBall x₀ l).card + 𝒜.card + 2 ≤ w)
    (J₀ : Finset (orbitalsOf M (extRegion Λ c (region L w T) (shellBall x₀ l))))
    (hJ : M * ((shellBall x₀ l).card + 𝒜.card) ^ 3 + 𝒜.card * M < J₀.card) :
    (presOrbitals (M := M) (extRegion Λ c (region L w T) (shellBall x₀ l)) 𝒜).card = 𝒜.card * M ∧
      HasDisjointPaths (orbitalGraph (nnGraph Λ) (extRegion Λ c (region L w T) (shellBall x₀ l)) M)
        (presOrbitals (extRegion Λ c (region L w T) (shellBall x₀ l)) 𝒜) J₀ :=
  hasDisjointPaths_gen hP hRays (fun _ hB => reach_region hB) hΛ hbox (fun _ hy => mem_shellBall.1 hy) h𝒜 hr₀ hw
    (fun _ => mem_extRegion) J₀ hJ

end QD.M14Exterior
