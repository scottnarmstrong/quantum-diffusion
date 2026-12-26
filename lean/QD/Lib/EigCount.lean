module

public import QD.Defs.M5.Linear

/-!
# Counting the eigenvalues above a threshold

`QD.eigCountAtLeast` (Lemma 9.11) is defined through the ordered eigenvalues `QD.eigDesc`; here it is compared
with the count over the index type, used by `M5BallClaim` and Lemma 9.11.
-/

public section

open scoped Matrix

namespace QD.Lib.EigCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of eigenvalues `≥ t`, counted over the index type. -/
lemma eigCountAtLeast_le_card_filter {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    eigCountAtLeast A t ≤ (Finset.univ.filter fun i => t ≤ hA.eigenvalues i).card := by
  classical
  unfold eigCountAtLeast
  refine Finset.card_le_card_of_injOn (fun j => if h : j < Fintype.card ι then
    some (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨j, h⟩) else none) (t := (Finset.univ.filter
      fun i => t ≤ hA.eigenvalues i).map Function.Embedding.some) ?_ ?_ |>.trans (Finset.card_map _).le
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj, ht⟩ := hj
    rw [eigDesc, dite_eq_left ⟨hA, Nat.le_add_left 1 j, hj⟩] at ht
    simp only [dite_eq_left hj, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ?_, rfl⟩
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    exact ht
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only [dite_eq_left ha.1, dite_eq_left hb.1, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq,
      Fin.mk.injEq] at hab
    exact hab

end QD.Lib.EigCount
