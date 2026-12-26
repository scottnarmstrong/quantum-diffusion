module

public import QD.Statements.M5.M5MatchingClaim

/-!
# Proof of `M5MatchingClaim`: vertex-disjoint paths give an allowed bijection of the complements

Each vertex of `𝓙ᶜ` is sent to its successor on its path, or to itself if it lies on no path. The reversed bijection is the
inverse, since being at the same or a neighbouring site is symmetric.
-/

@[expose] public section

namespace QD.M5MatchingClaim

section Paths

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {I J : Finset V} {t : V → V} {p : ∀ a, H.Walk a (t a)}

omit [DecidableEq V] in
/-- A vertex lies on at most one path of a disjoint family. -/
lemma start_unique (h : IsDisjointPathFamily H I J t p) {a b v : V} (ha : a ∈ I) (hb : b ∈ I)
    (hva : v ∈ (p a).support) (hvb : v ∈ (p b).support) : a = b := by
  by_contra hne
  exact h.2 a ha b hb hne hva hvb

/-- With `|I| = |J|`, every vertex of `J` is the end of a path. -/
lemma exists_end_eq (h : IsDisjointPathFamily H I J t p) (hc : I.card = J.card) {v : V} (hv : v ∈ J) :
    ∃ a ∈ I, t a = v := by
  have hinj : Set.InjOn t I := fun a ha b hb hab =>
    start_unique h ha hb (p a).end_mem_support (by
      rw [show t a = t b from hab]
      exact (p b).end_mem_support)
  have himg : I.image t = J := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => (h.1 a ha).1) ?_
    rw [Finset.card_image_of_injOn hinj, hc]
  rw [← himg] at hv
  exact Finset.mem_image.1 hv

/-- The successor map along the paths is a bijection `Jᶜ → Iᶜ` moving each vertex at most one step. -/
lemma exists_step [Fintype V] (h : IsDisjointPathFamily H I J t p) (hc : I.card = J.card) :
    ∃ β : (Jᶜ : Finset V) ≃ (Iᶜ : Finset V), ∀ j, (β j : V) = j ∨ H.Adj j (β j) := by
  have key : ∀ w : (Iᶜ : Finset V), ∃ v : (Jᶜ : Finset V),
      (∃ a ∈ I, ∃ i < (p a).length, (p a).getVert i = v.1 ∧ (p a).getVert (i + 1) = w.1) ∨
        (v.1 = w.1 ∧ ∀ a ∈ I, w.1 ∉ (p a).support) := by
    rintro ⟨w, hw⟩
    rw [Finset.mem_compl] at hw
    by_cases hon : ∃ a ∈ I, w ∈ (p a).support
    · obtain ⟨a, ha, hwa⟩ := hon
      obtain ⟨n, hn, hnl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hwa
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [SimpleGraph.Walk.getVert_zero] at hn
        exact hw (hn ▸ ha)
      have hmem : (p a).getVert (n - 1) ∈ (Jᶜ : Finset V) := by
        rw [Finset.mem_compl]
        intro hJ
        obtain ⟨b, hb, htb⟩ := exists_end_eq h hc hJ
        have hab : a = b := start_unique h ha hb ((p a).getVert_mem_support (n - 1)) (htb ▸ (p b).end_mem_support)
        subst hab
        have := ((h.1 a ha).2.getVert_eq_end_iff (i := n - 1) (by omega)).1 htb.symm
        omega
      refine ⟨⟨_, hmem⟩, Or.inl ⟨a, ha, n - 1, by omega, rfl, ?_⟩⟩
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)]
    · push Not at hon
      have hmem : w ∈ (Jᶜ : Finset V) := by
        rw [Finset.mem_compl]
        intro hJ
        obtain ⟨b, hb, htb⟩ := exists_end_eq h hc hJ
        exact hon b hb (htb ▸ (p b).end_mem_support)
      exact ⟨⟨w, hmem⟩, Or.inr ⟨rfl, hon⟩⟩
  choose f hf using key
  have hinj : Function.Injective f := by
    intro w w' hww
    apply Subtype.ext
    have h1 := hf w
    have h2 := hf w'
    rw [← hww] at h2
    rcases h1 with ⟨a, ha, i, hi, hv, hw⟩ | ⟨hv, hoff⟩ <;>
      rcases h2 with ⟨b, hb, k, hk, hv', hw'⟩ | ⟨hv', hoff'⟩
    · have hab : a = b := start_unique h ha hb (hv ▸ (p a).getVert_mem_support i)
        (hv' ▸ (p b).getVert_mem_support k)
      subst hab
      have hik : i = k := (h.1 a ha).2.getVert_injOn (by simp; omega) (by simp; omega) (hv.trans hv'.symm)
      rw [← hw, ← hw', hik]
    · refine absurd ?_ (hoff' a ha)
      rw [← hv', ← hv]
      exact (p a).getVert_mem_support i
    · refine absurd ?_ (hoff b hb)
      rw [← hv, ← hv']
      exact (p b).getVert_mem_support k
    · exact hv.symm.trans hv'
  have hcard : Fintype.card (Iᶜ : Finset V) = Fintype.card (Jᶜ : Finset V) := by
    simp only [Fintype.card_coe, Finset.card_compl, hc]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  refine ⟨e.symm, fun j => ?_⟩
  have hj : f (e.symm j) = j := e.apply_symm_apply j
  have := hf (e.symm j)
  rw [hj] at this
  rcases this with ⟨a, _, i, hi, hv, hw⟩ | ⟨hv, _⟩
  · right
    rw [← hv, ← hw]
    exact (p a).adj_getVert_succ hi
  · exact Or.inl hv.symm

end Paths

theorem proof : QD.M5MatchingClaim.Stmt := by
  intro σ _ _ G Ω M I J hc ⟨t, p, h⟩
  obtain ⟨β, hβ⟩ := exists_step h hc
  have hsite : ∀ v w : orbitalsOf M Ω, w = v ∨ (orbitalGraph G Ω M).Adj v w →
      w.1.1 = v.1.1 ∨ G.Adj v.1.1 w.1.1 := by
    rintro v w (rfl | hvw)
    · exact Or.inl rfl
    · rw [orbitalGraph, SimpleGraph.fromRel_adj] at hvw
      rcases hvw.2 with (e | e) | (e | e)
      · exact Or.inl e.symm
      · exact Or.inr e
      · exact Or.inl e
      · exact Or.inr e.symm
  have hb : IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β := fun j =>
    hsite _ _ (hβ j)
  refine ⟨⟨β, hb⟩, β.symm, fun i => ?_⟩
  have := hb (β.symm i)
  rw [β.apply_symm_apply] at this
  rcases this with e | e
  · exact Or.inl e.symm
  · exact Or.inr e.symm

end QD.M5MatchingClaim
