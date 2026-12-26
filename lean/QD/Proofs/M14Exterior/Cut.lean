module

public import QD.Proofs.M14Exterior.Setting
public import QD.Defs.M5.Graphs

/-!
# Lemma 19.6: the law after cutting the ball

§19.2 ("Section 9 works on any graph of bounded degree, so (9.2) and Lemma 9.7 apply to `H^{Λ'}_{s_J}` with `𝖢`
deleted"). Cutting the couplings between the sites `Bs` and the others
gives a block Gaussian law on the graph without the edges between `Bs` and its complement (`isBlockGaussianLaw_cut`); on
sets of sites outside `Bs` its orbital graph is the old one (`orbitalGraph_cut`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M14Exterior

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The graph `G` without the edges between `Bs` and its complement. -/
def cutSites (G : SimpleGraph σ) (Bs : Finset σ) : SimpleGraph σ where
  Adj x y := G.Adj x y ∧ (x ∈ Bs ↔ y ∈ Bs)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance instDecidableRelCutSites (G : SimpleGraph σ) [DecidableRel G.Adj] (Bs : Finset σ) :
    DecidableRel (cutSites G Bs).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ (x ∈ Bs ↔ y ∈ Bs)))

lemma degree_cutSites_le (G : SimpleGraph σ) [DecidableRel G.Adj] (Bs : Finset σ) (x : σ) :
    (cutSites G Bs).degree x ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun y hy => ?_
  rw [SimpleGraph.mem_neighborFinset] at hy ⊢
  exact hy.1

omit [Fintype σ] [DecidableEq σ] in
lemma orbitalGraph_cut (G : SimpleGraph σ) (Bs Ω : Finset σ) (hΩ : ∀ x ∈ Ω, x ∉ Bs) (M : ℕ) :
    orbitalGraph (cutSites G Bs) Ω M = orbitalGraph G Ω M := by
  have hc : ∀ u v : orbitalsOf M Ω, (cutSites G Bs).Adj u.1.1 v.1.1 ↔ G.Adj u.1.1 v.1.1 := by
    intro u v
    have hu : u.1.1 ∉ Bs := hΩ _ (Finset.mem_product.1 u.2).1
    have hv : v.1.1 ∉ Bs := hΩ _ (Finset.mem_product.1 v.2).1
    exact ⟨fun h => h.1, fun h => ⟨h, iff_of_false hu hv⟩⟩
  ext u v
  rw [orbitalGraph, orbitalGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, hc u v, hc v u]

/-- **The law after the cut.** -/
lemma isBlockGaussianLaw_cut {G : SimpleGraph σ} {cg Cg : ℝ} {M : ℕ} {sd : σ × Fin M → σ × Fin M → ℝ}
    (h : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) (Bs : Finset σ) :
    M5.IsBlockGaussianLaw (cutSites G Bs) cg Cg M (gaussMatLaw (decoupleSd (orbitalsOf M Bs) sd)) := by
  obtain ⟨v, hsym, hdiag, hadj, hfar, hμ⟩ := h
  have hmem : ∀ p : σ × Fin M, p ∈ orbitalsOf M Bs ↔ p.1 ∈ Bs := fun p => by simp [orbitalsOf]
  refine ⟨fun x y => if (x ∈ Bs ↔ y ∈ Bs) then v x y else 0, fun x y => ?_, fun x => ?_, fun x y hxy => ?_,
    fun x y hxy hn => ?_, ?_⟩
  · by_cases hc : (x ∈ Bs ↔ y ∈ Bs)
    · beta_reduce
      rw [ite_eq_left hc, ite_eq_left hc.symm]
      exact hsym x y
    · beta_reduce
      rw [ite_eq_right hc, ite_eq_right fun h => hc h.symm]
  · simpa using hdiag x
  · simpa [hxy.2] using hadj x y hxy.1
  · by_cases hc : (x ∈ Bs ↔ y ∈ Bs)
    · simp only [hc, ite_true]
      exact hfar x y hxy fun h => hn ⟨h, hc⟩
    · simp only [hc, ite_false]
  · rw [← map_decouple, hμ, map_decouple]
    congr 1
    funext p q
    simp only [decoupleSd, hmem]
    split_ifs <;> simp

end QD.M14Exterior
