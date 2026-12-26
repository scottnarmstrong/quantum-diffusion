module

public import QD.Defs.M10.Coupling

/-!
# Library: the entries of the lattice matrix vanish off the seven sites of a star

§1.2 (the walk steps to nearest neighbours only) and
the proof of Proposition 15.3 (the sum over `|y - x|₁ ≤ 1`). Read off the definition of `QD.latticeBM`, for every path: an
entry `(a, b)` is zero unless the site of `a` is that of `b` or one of its six neighbours.
-/

@[expose] public section

open scoped NNReal

namespace QD.Lib.LatticeSupport

variable {Ω : Type*} {M : ℕ}

/-- The site `x` and its six nearest neighbours. -/
def starSites (x : Site) : Finset Site :=
  insert x (Finset.univ.image (fun j : Fin 3 => x + coordVec j) ∪ Finset.univ.image fun j : Fin 3 => x - coordVec j)

lemma card_starSites_le (x : Site) : (starSites x).card ≤ 7 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_union_le _ _).trans ?_))
  have h : ∀ f : Fin 3 → Site, (Finset.univ.image f).card ≤ 3 := fun f => Finset.card_image_le.trans (Finset.card_fin 3).le
  exact Nat.add_le_add (h _) (h _)

/-- **The support of a column**: the entry `(a, b)` of the lattice matrix vanishes if the site of `a` is not in the star of
the site of `b`. -/
lemma latticeBM_eq_zero_of_notMem_starSites (cf : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)
    {a b : Site × Fin M} (h : a.1 ∉ starSites b.1) : latticeBM cf W s ω a b = 0 := by
  simp only [starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at h
  obtain ⟨h0, h1, h2⟩ := h
  unfold latticeBM
  rw [ite_eq_right h0]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hf : ¬ b.1 = a.1 + coordVec j := fun e => h2 j (by rw [e, add_sub_cancel_right])
  have hg : ¬ a.1 = b.1 + coordVec j := fun e => h1 j e.symm
  rw [ite_eq_right hf, ite_eq_right hg, add_zero]

end QD.Lib.LatticeSupport
