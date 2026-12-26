module

public import QD.Defs.M9.Replacement

/-!
# Library: the absolute block sums beyond a radius are monotone

`QD.BlockTailsAtMost r ε G` (both absolute block sums of `G` beyond the radius `r` at most `ε`) is monotone: a larger radius
and a larger bound keep it.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BlockTails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `QD.BlockTailsAtMost` is monotone in the radius and the bound. -/
lemma blockTails_mono {r r' ε ε' : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : BlockTailsAtMost r ε G)
    (hr : r ≤ r') (hε : ε ≤ ε') : BlockTailsAtMost r' ε' G := by
  have hsub : ∀ x : Λ, univ.filter (fun y : Λ => r' < (supDist x.1 y.1 : ℝ)) ⊆
      univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)) := fun x y hy => by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    linarith
  have hsub' : ∀ y : Λ, univ.filter (fun x : Λ => r' < (supDist x.1 y.1 : ℝ)) ⊆
      univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)) := fun y x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    linarith
  have hε0 : 0 ≤ ε := (Real.iSup_nonneg fun x => sum_nonneg fun _ _ => norm_nonneg _).trans h.1
  constructor
  · refine Real.iSup_le (fun x => ?_) (hε0.trans hε)
    refine ((sum_le_sum_of_subset_of_nonneg (hsub x) fun _ _ _ => norm_nonneg _).trans ?_).trans (h.1.trans hε)
    exact le_ciSup (f := fun x : Λ => ∑ y ∈ univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)),
      matOpNorm (block G x y)) (Set.finite_range _).bddAbove x
  · refine Real.iSup_le (fun y => ?_) (hε0.trans hε)
    refine ((sum_le_sum_of_subset_of_nonneg (hsub' y) fun _ _ _ => norm_nonneg _).trans ?_).trans (h.2.trans hε)
    exact le_ciSup (f := fun y : Λ => ∑ x ∈ univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)),
      matOpNorm (block G x y)) (Set.finite_range _).bddAbove y

end QD.Lib.BlockTails
