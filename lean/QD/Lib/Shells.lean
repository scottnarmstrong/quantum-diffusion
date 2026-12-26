module

public import QD.Defs.M1.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Library: shells of `ℤ³` in the `ℓ^∞` distance

A radial sum over sites is bounded by the sum over shells with `27 (1 + j)²` sites each.
-/

public section

namespace QD.Lib.Shells

open Finset

/-- The box of `ℓ^∞` radius `j` around a site has `(2j + 1)³` sites. -/
lemma card_box_radius (y : Fin 3 → ℤ) (j : ℕ) :
    #(box (y - fun _ => (j : ℤ)) (y + fun _ => (j : ℤ))) = (2 * j + 1) ^ 3 := by
  unfold box
  rw [Pi.card_Icc]
  have : ∀ i : Fin 3, #(Icc (y i - (j : ℤ)) (y i + (j : ℤ))) = 2 * j + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  refine (prod_congr rfl fun i _ => this i).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]

/-- That box is the `ℓ^∞` ball of radius `j`. -/
lemma mem_box_radius (w y : Fin 3 → ℤ) (j : ℕ) :
    w ∈ box (y - fun _ => (j : ℤ)) (y + fun _ => (j : ℤ)) ↔ supDist w y ≤ j := by
  unfold box supDist
  rw [mem_Icc, Finset.sup_le_iff, Pi.le_def, Pi.le_def, ← forall_and]
  refine ⟨fun h i _ => ?_, fun h i => ?_⟩
  · have := h i
    simp only [Pi.sub_apply, Pi.add_apply] at this
    omega
  · have := h i (mem_univ i)
    simp only [Pi.sub_apply, Pi.add_apply]
    omega

/-- A radial sum over sites is bounded by the sum over shells with `27 (1 + j)²` sites each. -/
lemma sum_radial_le (T : Finset (Fin 3 → ℤ)) (y : Fin 3 → ℤ) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ N : ℕ, ∑ w ∈ T, F (supDist w y) ≤ ∑ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j := by
  refine ⟨T.sup (fun w => supDist w y) + 1, ?_⟩
  rw [← sum_fiberwise_of_maps_to (s := T) (t := range (T.sup (fun w => supDist w y) + 1))
    (g := fun w => supDist w y) (fun w hw => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun w => supDist w y) hw)))]
  refine sum_le_sum fun j _ => ?_
  have h1 : ∑ w ∈ T with supDist w y = j, F (supDist w y) = #(T.filter fun w => supDist w y = j) * F j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (hF j)
  have h2 : #(T.filter fun w => supDist w y = j) ≤ 27 * (1 + j) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · refine (card_le_card (t := box (y - fun _ => (j : ℤ)) (y + fun _ => (j : ℤ))) fun w hw => ?_).trans ?_
      · exact (mem_box_radius _ _ _).2 (mem_filter.1 hw).2.le
      · rw [card_box_radius, hj]
        norm_num
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hsub : box (y - fun _ => (i : ℤ)) (y + fun _ => (i : ℤ)) ⊆
          box (y - fun _ => ((i + 1 : ℕ) : ℤ)) (y + fun _ => ((i + 1 : ℕ) : ℤ)) := by
        intro w hw
        rw [mem_box_radius] at hw ⊢
        omega
      refine (card_le_card (t := box (y - fun _ => ((i + 1 : ℕ) : ℤ)) (y + fun _ => ((i + 1 : ℕ) : ℤ)) \
        box (y - fun _ => (i : ℤ)) (y + fun _ => (i : ℤ))) fun w hw => ?_).trans ?_
      · rw [mem_sdiff, mem_box_radius, mem_box_radius]
        have := (mem_filter.1 hw).2
        omega
      · rw [card_sdiff_of_subset hsub, card_box_radius, card_box_radius, Nat.sub_le_iff_le_add]
        ring_nf
        omega
  exact_mod_cast h2

end QD.Lib.Shells
