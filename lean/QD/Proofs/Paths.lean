module

public import QD.Statements.Background.Menger
public import QD.Statements.M5.Paths

/-!
# Proposition 9.4: vertex-disjoint paths

Every set of vertices meeting all `𝒱`–`𝒱'` paths has at least `k = |𝒱|` elements, so Menger's
theorem gives `k` disjoint paths; they start at the `k` vertices of `𝒱`, and those starting in `𝒱'` are taken of length zero.
-/

@[expose] public section

namespace QD.Paths

open SimpleGraph

/-- **Proposition 9.4**, from Menger's theorem. -/
theorem proof : QD.Menger.Stmt → QD.Paths.Stmt := by
  intro menger V _ _ G A B _ h
  have hsep : ∀ X : Finset V, (∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X) → A.card ≤ X.card := by
    intro X hX
    by_contra hlt
    obtain ⟨a, ha, -, b, hb, -, w, hw⟩ := h X (not_le.1 hlt)
    obtain ⟨v, hv, hvX⟩ := hX a ha b hb w
    exact hw v hv hvX
  obtain ⟨A', hA', hc, hpaths⟩ := menger V G A B A.card hsep
  obtain rfl : A' = A := Finset.eq_of_subset_of_card_le hA' hc.ge
  obtain ⟨t, p, hp, hpd⟩ := hpaths
  have hq : ∀ a, ∃ (e : V) (q : G.Walk a e), a ∈ A' →
      (e ∈ B ∧ q.IsPath) ∧ q.support ⊆ (p a).support ∧ (a ∈ B → q.length = 0) := by
    intro a
    by_cases haB : a ∈ B
    · exact ⟨a, Walk.nil, fun _ => ⟨⟨haB, Walk.IsPath.nil⟩, by simp, fun _ => rfl⟩⟩
    · exact ⟨t a, p a, fun ha => ⟨hp a ha, List.Subset.refl _, fun h => absurd h haB⟩⟩
  choose e q hq using hq
  refine ⟨e, q, ⟨fun a ha => (hq a ha).1, fun a ha a' ha' hne v hv hv' => ?_⟩, fun a ha => ?_⟩
  · exact hpd a ha a' ha' hne ((hq a ha).2.1 hv) ((hq a' ha').2.1 hv')
  · rw [Finset.mem_inter] at ha
    exact (hq a ha.1).2.2 ha.2

end QD.Paths
