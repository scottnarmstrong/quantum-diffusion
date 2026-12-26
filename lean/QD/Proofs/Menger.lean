module

public import QD.Statements.Background.Menger
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Menger's theorem, set-to-set vertex form

Proof of `QD.Menger.Stmt` by induction on the number of edges (after Göring, *A proof of Menger's theorem by contraction*),
with the contraction step replaced by the deletion of an edge `xy`: if `S` is a separator of `G - xy` of size `< k`, then one
end, say `x`, is reached from `A` and the other from `B` in `G - xy - S`; induction applied to `A`, `S ∪ {x}` and to
`S ∪ {y}`, `B` gives two path systems that glue through `S` and the edge `xy`.
-/

@[expose] public section

namespace QD.Menger

open SimpleGraph

variable {V : Type}

/-- Every walk of `G` from `A` to `B` meets `X`. -/
private def Sep (G : SimpleGraph V) (A B X : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X

/-- The initial segment of a walk up to its first vertex in `X`. -/
private lemma exists_first {G : SimpleGraph V} (X : Set V) {a b : V} (p : G.Walk a b) (h : ∃ v ∈ p.support, v ∈ X) :
    ∃ u ∈ X, ∃ q : G.Walk a u, q.support ⊆ p.support ∧ ∀ w ∈ q.support, w ∈ X → w = u := by
  induction p with
  | @nil c =>
    have hc : c ∈ X := by simpa using h
    exact ⟨c, hc, Walk.nil, by simp, by simp⟩
  | @cons c d e hadj p ih =>
    by_cases hc : c ∈ X
    · exact ⟨c, hc, Walk.nil, by simp, by simp⟩
    · have h' : ∃ v ∈ p.support, v ∈ X := by
        obtain ⟨v, hv, hvX⟩ := h
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact absurd hvX hc
        · exact ⟨v, hv, hvX⟩
      obtain ⟨u, hu, q, hqs, hq⟩ := ih h'
      refine ⟨u, hu, Walk.cons hadj q, ?_, ?_⟩
      · rw [Walk.support_cons, Walk.support_cons]
        exact List.cons_subset_cons _ hqs
      · intro w hw hwX
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact absurd hwX hc
        · exact hq w hw hwX

/-- A walk which does not contain both ends of an edge is a walk of the graph without this edge. -/
private lemma exists_delete {G : SimpleGraph V} {x y a b : V} (p : G.Walk a b) (h : x ∈ p.support → y ∈ p.support → False) :
    ∃ q : (G.deleteEdges {Sym2.mk x y}).Walk a b, q.support = p.support := by
  have he : Sym2.mk x y ∉ p.edges := fun he => h (p.fst_mem_support_of_mem_edges he) (p.snd_mem_support_of_mem_edges he)
  exact ⟨p.toDeleteEdge _ he, Walk.support_transfer _ _⟩

/-- The gluing step: `S` separates `A` from `B` in `H`, and `x`, `y` are two further vertices joined in `G`. -/
private lemma glue [DecidableEq V] {G H : SimpleGraph V} (hle : H ≤ G) {A B S A' : Finset V} {x y : V} {k : ℕ}
    (hsep : Sep H A B S) (hxy : G.Adj x y) (hyS : y ∉ S) (hS : S.card + 1 = k)
    (hA' : A' ⊆ A) (hA'c : A'.card = k) (hP : HasDisjointPaths H A' (insert x S))
    {Y' : Finset V} (hY' : Y' ⊆ insert y S) (hY'c : Y'.card = k) (hQ : HasDisjointPaths H Y' B) :
    HasDisjointPaths G A' B := by
  have hYY : Y' = insert y S := Finset.eq_of_subset_of_card_le hY' (by rw [Finset.card_insert_of_notMem hyS]; omega)
  subst hYY
  obtain ⟨t, p, hp, hpd⟩ := hP
  obtain ⟨t', q, hq, hqd⟩ := hQ
  -- the `A`-paths, cut at their first vertex of `S ∪ {x}`
  have hP' : ∀ a, ∃ u, a ∈ A' → u ∈ insert x S ∧ ∃ r : H.Walk a u, r.support ⊆ (p a).support ∧
      ∀ w ∈ r.support, w ∈ insert x S → w = u := by
    intro a
    by_cases ha : a ∈ A'
    · obtain ⟨u, hu, r, hr⟩ := exists_first (↑(insert x S)) (p a)
        ⟨t a, (p a).end_mem_support, by exact_mod_cast (hp a ha).1⟩
      exact ⟨u, fun _ => ⟨by exact_mod_cast hu, r, hr.1, fun w hw hwX => hr.2 w hw (by exact_mod_cast hwX)⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose u hu using hP'
  choose huX r0 hrs0 hr0 using fun a (ha : a ∈ A') => hu a ha
  let r : ∀ a (ha : a ∈ A'), H.Walk a (u a) := fun a ha => (r0 a ha).bypass
  have hrp : ∀ a ha, (r a ha).IsPath := fun a ha => (r0 a ha).bypass_isPath
  have hrs : ∀ a ha, (r a ha).support ⊆ (p a).support := fun a ha =>
    fun _ hw => hrs0 a ha ((r0 a ha).support_bypass_subset_support hw)
  have hr : ∀ a ha, ∀ w ∈ (r a ha).support, w ∈ insert x S → w = u a := fun a ha w hw =>
    hr0 a ha w ((r0 a ha).support_bypass_subset_support hw)
  -- the `B`-paths, cut at their last vertex of `S ∪ {y}`
  have hQ' : ∀ v ∈ insert y S, ∃ c ∈ insert y S, ∃ b ∈ B, ∃ z : H.Walk c b, z.IsPath ∧ z.support ⊆ (q v).support ∧
      ∀ w ∈ z.support, w ∈ insert y S → w = c := by
    intro v hv
    obtain ⟨c, hc, z, hz⟩ := exists_first (↑(insert y S)) (q v).reverse
      ⟨v, by simp, by exact_mod_cast hv⟩
    refine ⟨c, by exact_mod_cast hc, t' v, (hq v hv).1, z.reverse.bypass, z.reverse.bypass_isPath, ?_, ?_⟩
    · intro w hw
      have := z.reverse.support_bypass_subset_support hw
      rw [Walk.support_reverse, List.mem_reverse] at this
      have := hz.1 this
      rwa [Walk.support_reverse, List.mem_reverse] at this
    · intro w hw hwY
      have := z.reverse.support_bypass_subset_support hw
      rw [Walk.support_reverse, List.mem_reverse] at this
      exact hz.2 w this (by exact_mod_cast hwY)
  choose! c hcY b hbB z hzp hzs hz using hQ'
  have hcinj : Set.InjOn c (insert y S : Finset V) := by
    intro v hv v' hv' h
    by_contra hne
    have h1 : c v ∈ (q v).support := hzs v hv (z v hv).start_mem_support
    have h2 : c v ∈ (q v').support := h ▸ hzs v' hv' (z v' hv').start_mem_support
    exact hqd v hv v' hv' hne h1 h2
  have himg : (insert y S).image c = insert y S :=
    Finset.eq_of_subset_of_card_le (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact hcY v hv) (Finset.card_image_of_injOn hcinj).ge
  -- the two systems meet only in `S`, at the junction
  have hmeet : ∀ a (ha : a ∈ A'), ∀ v (hv : v ∈ insert y S), ∀ w, w ∈ (r a ha).support → w ∈ (z v hv).support →
      w ∈ S ∧ w = u a ∧ w = c v := by
    intro a ha v hv w hwr hwz
    by_cases hwS : w ∈ S
    · exact ⟨hwS, hr a ha w hwr (Finset.mem_insert_of_mem hwS), hz v hv w hwz (Finset.mem_insert_of_mem hwS)⟩
    refine absurd (hsep a (hA' ha) (b v) (hbB v hv) (((r a ha).takeUntil w hwr).append ((z v hv).dropUntil w hwz))) ?_
    rintro ⟨s, hs, hsS⟩
    rw [Walk.mem_support_append_iff] at hs
    rcases hs with hs | hs
    · have h1 := hr a ha s ((r a ha).support_takeUntil_subset_support hwr hs) (Finset.mem_insert_of_mem hsS)
      subst h1
      exact Walk.endpoint_notMem_support_takeUntil (hrp a ha) hwr (fun h => hwS (h ▸ hsS)) hs
    · have h1 := hz v hv s ((z v hv).support_dropUntil_subset_support hwz hs) (Finset.mem_insert_of_mem hsS)
      subst h1
      have hnd := (hzp v hv).support_nodup
      rw [← (z v hv).take_spec hwz, Walk.support_append] at hnd
      rw [← Walk.cons_tail_support, List.mem_cons] at hs
      rcases hs with hs | hs
      · exact hwS (hs ▸ hsS)
      · exact List.disjoint_of_nodup_append hnd (Walk.start_mem_support _) hs
  -- a `B`-path continuing each `A`-path
  have hg : ∀ a, ∃ v, a ∈ A' → ∃ _ : v ∈ insert y S, c v = if u a ∈ S then u a else y := by
    intro a
    have hmem : (if u a ∈ S then u a else y) ∈ insert y S := by
      split_ifs with h
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert_self _ _
    rw [← himg] at hmem
    obtain ⟨v, hv, h⟩ := Finset.mem_image.1 hmem
    exact ⟨v, fun _ => ⟨hv, by
      obtain ⟨v', hv', h'⟩ : ∃ v', ∃ hv' : v' ∈ insert y S, v' = v := ⟨v, hv, rfl⟩
      subst h'
      exact h⟩⟩
  choose g hg using hg
  choose hgY hgc using fun a (ha : a ∈ A') => hg a ha
  have hR : ∀ a, ∃ (e : V) (R : G.Walk a e), ∀ ha : a ∈ A', e = b (g a) ∧ e ∈ B ∧ R.IsPath ∧
      ∀ w ∈ R.support, w ∈ (r a ha).support ∨ w ∈ (z (g a) (hgY a ha)).support := by
    intro a
    by_cases ha : a ∈ A'
    swap
    · exact ⟨a, Walk.nil, fun h => absurd h ha⟩
    have hw : ∃ R : G.Walk a (b (g a)), ∀ w ∈ R.support,
        w ∈ (r a ha).support ∨ w ∈ (z (g a) (hgY a ha)).support := by
      have hc := hgc a ha
      split_ifs at hc with h
      · refine ⟨((r a ha).mapLe hle).append (((z (g a) (hgY a ha)).mapLe hle).copy hc rfl), fun w hw => ?_⟩
        simpa [Walk.mem_support_append_iff] using hw
      · have hux : u a = x := by
          rcases Finset.mem_insert.1 (huX a ha) with h' | h'
          · exact h'
          · exact absurd h' h
        have hadj : G.Adj (u a) (c (g a)) := by rw [hux, hc]; exact hxy
        refine ⟨((r a ha).mapLe hle).append (Walk.cons hadj ((z (g a) (hgY a ha)).mapLe hle)), fun w hw => ?_⟩
        rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
        rcases hw with hw | rfl | hw
        · exact Or.inl (by simpa using hw)
        · exact Or.inl (by simp)
        · exact Or.inr (by simpa using hw)
    obtain ⟨R, hR⟩ := hw
    exact ⟨_, R.bypass, fun _ => ⟨rfl, hbB (g a) (hgY a ha), R.bypass_isPath, fun w hw => hR w (R.support_bypass_subset_support hw)⟩⟩
  choose e R hR using hR
  refine ⟨e, R, fun a ha => ⟨(hR a ha).2.1, (hR a ha).2.2.1⟩, fun a ha a' ha' hne w hw hw' => ?_⟩
  have huu : u a ≠ u a' := fun h =>
    hpd a ha a' ha' hne (hrs a ha (r a ha).end_mem_support) (h ▸ hrs a' ha' (r a' ha').end_mem_support)
  have hcc : c (g a) ≠ c (g a') := by
    rw [hgc a ha, hgc a' ha']
    split_ifs with h h' h'
    · exact huu
    · exact fun h'' => hyS (h'' ▸ h)
    · exact fun h'' => hyS (h''.symm ▸ h')
    · intro _
      refine huu ?_
      rw [(Finset.mem_insert.1 (huX a ha)).resolve_right h, (Finset.mem_insert.1 (huX a' ha')).resolve_right h']
  -- an `A`-path and the continuation of another one are disjoint
  have hcross : ∀ a (ha : a ∈ A') a' (ha' : a' ∈ A'), a ≠ a' → ∀ w ∈ (r a ha).support,
      w ∈ (z (g a') (hgY a' ha')).support → False := by
    intro a ha a' ha' hne w h1 h2
    obtain ⟨hwS, hwu, hwc⟩ := hmeet a ha _ _ w h1 h2
    rw [hgc a' ha'] at hwc
    split_ifs at hwc with h
    · exact hpd a ha a' ha' hne (hrs a ha h1) (hwc ▸ hrs a' ha' (r a' ha').end_mem_support)
    · exact hyS (hwc ▸ hwS)
  rcases (hR a ha).2.2.2 w hw with h1 | h1 <;> rcases (hR a' ha').2.2.2 w hw' with h2 | h2
  · exact hpd a ha a' ha' hne (hrs a ha h1) (hrs a' ha' h2)
  · exact hcross a ha a' ha' hne w h1 h2
  · exact hcross a' ha' a ha hne.symm w h2 h1
  · have hgg : g a ≠ g a' := fun h => hcc (by congr 1)
    exact hqd _ (hgY a ha) _ (hgY a' ha') hgg (hzs _ _ h1) (hzs _ _ h2)

/-- If `S` does not separate `A` from `B` in `G` but does so in `G - xy`, then, up to the order of `x` and `y`, `x` is
reached from `A` and `y` from `B` in `G - xy` without meeting `S`. -/
private lemma orient {G : SimpleGraph V} {A B S : Finset V} {x y : V} (hsep : Sep (G.deleteEdges {Sym2.mk x y}) A B S)
    (hxyne : x ≠ y) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, (∀ v ∈ p.support, v ∉ S) →
      ∃ (x' y' : V), Sym2.mk x' y' = Sym2.mk x y ∧ (∃ a ∈ A, ∃ q : (G.deleteEdges {Sym2.mk x y}).Walk a x', ∀ v ∈ q.support, v ∉ S) ∧
        ∃ b ∈ B, ∃ q : (G.deleteEdges {Sym2.mk x y}).Walk y' b, ∀ v ∈ q.support, v ∉ S := by
  intro a ha b hb p hp
  have hmeet : ∃ v ∈ p.support, v ∈ ({x, y} : Set V) := by
    by_contra h
    push Not at h
    obtain ⟨q, hq⟩ := exists_delete (x := x) (y := y) p (fun hx _ => h x hx (Or.inl rfl))
    obtain ⟨v, hv, hvS⟩ := hsep a ha b hb q
    exact hp v (hq ▸ hv) hvS
  have half : ∀ (a b : V) (p : G.Walk a b), (∀ v ∈ p.support, v ∉ S) → (∃ v ∈ p.support, v ∈ ({x, y} : Set V)) →
      ∃ u ∈ ({x, y} : Set V), ∃ q : (G.deleteEdges {Sym2.mk x y}).Walk a u, ∀ v ∈ q.support, v ∉ S := by
    intro a b p hp h
    obtain ⟨u, hu, q, hqs, hq⟩ := exists_first _ p h
    obtain ⟨q', hq'⟩ := exists_delete (x := x) (y := y) q (fun hx hy => by
      have h1 := hq x hx (Or.inl rfl)
      have h2 := hq y hy (Or.inr rfl)
      exact hxyne (h1.trans h2.symm))
    exact ⟨u, hu, q', fun v hv => hp v (hqs (hq' ▸ hv))⟩
  obtain ⟨u, hu, q, hq⟩ := half a b p hp hmeet
  obtain ⟨u', hu', q', hq'⟩ := half b a p.reverse (by simpa using hp) (by simpa using hmeet)
  have hne : u ≠ u' := by
    rintro rfl
    obtain ⟨v, hv, hvS⟩ := hsep a ha b hb (q.append q'.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
    exact hv.elim (fun h => hq v h hvS) (fun h => hq' v h hvS)
  refine ⟨u, u', ?_, ⟨a, ha, q, hq⟩, b, hb, q'.reverse, by simpa using hq'⟩
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

private lemma main [Finite V] (A B : Finset V) (k : ℕ) (G : SimpleGraph V) (hk : ∀ X, Sep G A B X → k ≤ X.card) :
    ∃ A' ⊆ A, A'.card = k ∧ HasDisjointPaths G A' B := by
  classical
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G A B with
  | _ n ih =>
  by_cases hG : G = ⊥
  · have h : Sep G A B (A ∩ B) := by
      subst hG
      intro a ha b hb p
      cases p with
      | nil => exact ⟨a, by simp, Finset.mem_inter.2 ⟨ha, hb⟩⟩
      | cons h _ => exact h.elim
    obtain ⟨A', hA', hc⟩ := Finset.exists_subset_card_eq (hk _ h)
    refine ⟨A', hA'.trans Finset.inter_subset_left, hc, id, fun a => Walk.nil,
      fun a ha => ⟨(Finset.mem_inter.1 (hA' ha)).2, Walk.IsPath.nil⟩, fun a _ a' _ hne w hw hw' => ?_⟩
    simp only [id_eq, Walk.support_nil, List.mem_singleton] at hw hw'
    exact hne (hw.symm.trans hw')
  obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
    by_contra h
    push Not at h
    exact hG (by ext a b; simpa using h a b)
  set H := G.deleteEdges {Sym2.mk x y} with hH
  have hle : H ≤ G := G.deleteEdges_le _
  have hlt : H.edgeSet.ncard < n := by
    rw [← hn, hH, edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem hxy (Set.toFinite _)
  by_cases hHk : ∀ X, Sep H A B X → k ≤ X.card
  · obtain ⟨A', hA', hc, t, p, hp, hpd⟩ := ih _ hlt A B H hHk rfl
    refine ⟨A', hA', hc, t, fun a => (p a).mapLe hle, fun a ha => ⟨(hp a ha).1, (hp a ha).2.mapLe hle⟩,
      fun a ha a' ha' hne => ?_⟩
    simpa using hpd a ha a' ha' hne
  push Not at hHk
  obtain ⟨S, hS, hSk⟩ := hHk
  have hnot : ¬ Sep G A B S := fun h => absurd (hk S h) (not_le.2 hSk)
  obtain ⟨a₀, ha₀, b₀, hb₀, p₀, hp₀⟩ : ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ S := by
    simpa only [Sep, not_forall, not_exists, not_and, exists_prop] using hnot
  obtain ⟨x', y', he, ⟨a₁, ha₁, qa, hqa⟩, b₁, hb₁, qb, hqb⟩ := orient hS hxy.ne a₀ ha₀ b₀ hb₀ p₀ hp₀
  have hxy' : G.Adj x' y' := by
    rw [← mem_edgeSet, he]
    exact hxy
  have hxS : x' ∉ S := hqa x' qa.end_mem_support
  have hyS : y' ∉ S := hqb y' qb.start_mem_support
  -- an end of the edge is added to `S`: a separator of `G`
  have hsepG : ∀ z, z = x' ∨ z = y' → Sep G A B (insert z S) := by
    intro z hz a ha b hb p
    by_cases hzp : z ∈ p.support
    · exact ⟨z, hzp, Finset.mem_insert_self _ _⟩
    obtain ⟨q, hq⟩ := exists_delete (x := x) (y := y) p (fun hx hy => by
      have h : ∀ v, v ∈ Sym2.mk x' y' → v ∈ p.support := by
        intro v hv
        rw [he, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      rcases hz with rfl | rfl
      · exact hzp (h _ (Sym2.mem_mk_left _ _))
      · exact hzp (h _ (Sym2.mem_mk_right _ _)))
    obtain ⟨v, hv, hvS⟩ := hS a ha b hb q
    exact ⟨v, hq ▸ hv, Finset.mem_insert_of_mem hvS⟩
  have hcard : S.card + 1 = k := by
    have h := hk _ (hsepG x' (Or.inl rfl))
    rw [Finset.card_insert_of_notMem hxS] at h
    omega
  -- the separators of `H` for the two smaller problems separate `A` from `B` in `G`
  have hA : ∀ T, Sep H A (insert x' S) T → k ≤ T.card := by
    refine fun T hT => hk T fun a ha b hb p => ?_
    have hm : ∃ v ∈ p.support, v ∈ (↑(insert x' (insert y' S)) : Set V) := by
      obtain ⟨v, hv, hvS⟩ := hsepG x' (Or.inl rfl) a ha b hb p
      exact ⟨v, hv, by
        exact_mod_cast Finset.insert_subset_insert x' (Finset.subset_insert y' S) hvS⟩
    obtain ⟨w, hw, q, hqs, hq⟩ := exists_first _ p hm
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw hq
    obtain ⟨q', hq'⟩ := exists_delete (x := x) (y := y) q (fun hx hy => by
      have h : ∀ v, v ∈ Sym2.mk x' y' → v ∈ q.support := by
        intro v hv
        rw [he, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      have h1 := hq x' (h _ (Sym2.mem_mk_left _ _)) (Or.inl rfl)
      have h2 := hq y' (h _ (Sym2.mem_mk_right _ _)) (Or.inr (Or.inl rfl))
      exact hxy'.ne (h1.trans h2.symm))
    have hwX : w ∈ insert x' S := by
      rcases hw with hw | hw | hw
      · exact hw ▸ Finset.mem_insert_self _ _
      swap
      · exact Finset.mem_insert_of_mem hw
      exfalso
      subst w
      have hqS : ∀ v ∈ q'.support, v ∉ S := fun v hv hvS => by
        have := hq v (hq' ▸ hv) (Or.inr (Or.inr hvS))
        exact hyS (this ▸ hvS)
      obtain ⟨v, hv, hvS⟩ := hS a ha b₁ hb₁ (q'.append qb)
      rw [Walk.mem_support_append_iff] at hv
      exact hv.elim (fun h => hqS v h hvS) (fun h => hqb v h hvS)
    obtain ⟨v, hv, hvT⟩ := hT a ha w hwX q'
    exact ⟨v, hqs (hq' ▸ hv), hvT⟩
  have hB : ∀ T, Sep H (insert y' S) B T → k ≤ T.card := by
    refine fun T hT => hk T fun a ha b hb p => ?_
    have hm : ∃ v ∈ p.reverse.support, v ∈ (↑(insert x' (insert y' S)) : Set V) := by
      obtain ⟨v, hv, hvS⟩ := hsepG x' (Or.inl rfl) a ha b hb p
      exact ⟨v, by simpa using hv, by
        exact_mod_cast Finset.insert_subset_insert x' (Finset.subset_insert y' S) hvS⟩
    obtain ⟨w, hw, q, hqs, hq⟩ := exists_first _ p.reverse hm
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw hq
    obtain ⟨q', hq'⟩ := exists_delete (x := x) (y := y) q (fun hx hy => by
      have h : ∀ v, v ∈ Sym2.mk x' y' → v ∈ q.support := by
        intro v hv
        rw [he, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      have h1 := hq x' (h _ (Sym2.mem_mk_left _ _)) (Or.inl rfl)
      have h2 := hq y' (h _ (Sym2.mem_mk_right _ _)) (Or.inr (Or.inl rfl))
      exact hxy'.ne (h1.trans h2.symm))
    have hwY : w ∈ insert y' S := by
      rcases hw with hw | hw | hw
      swap
      · exact hw ▸ Finset.mem_insert_self _ _
      swap
      · exact Finset.mem_insert_of_mem hw
      exfalso
      subst w
      have hqS : ∀ v ∈ q'.support, v ∉ S := fun v hv hvS => by
        have := hq v (hq' ▸ hv) (Or.inr (Or.inr hvS))
        exact hxS (this ▸ hvS)
      obtain ⟨v, hv, hvS⟩ := hS a₁ ha₁ b hb (qa.append q'.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
      exact hv.elim (fun h => hqa v h hvS) (fun h => hqS v h hvS)
    obtain ⟨v, hv, hvT⟩ := hT w hwY b hb q'.reverse
    rw [Walk.support_reverse, List.mem_reverse] at hv
    have := hqs (hq' ▸ hv)
    exact ⟨v, by simpa using this, hvT⟩
  obtain ⟨A', hA', hA'c, hP⟩ := ih _ hlt A (insert x' S) H hA rfl
  obtain ⟨Y', hY', hY'c, hQ⟩ := ih _ hlt (insert y' S) B H hB rfl
  exact ⟨A', hA', hA'c, glue hle hS hxy' hyS hcard hA' hA'c hP hY' hY'c hQ⟩

/-- **Menger's theorem**, set-to-set vertex form, for finite graphs. -/
theorem proof : QD.Menger.Stmt :=
  fun _ _ G A B k hk => main A B k G hk

end QD.Menger
