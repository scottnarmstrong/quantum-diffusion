module

public import QD.Lib.M9FullCore.Agree
public import QD.Lib.M9FullCore.Full0
public import QD.Lib.BranchRegularity.Limit

/-!
# Lemma 14.20: the absolute block tails of the cube from those of subcubes (Step 1)

proof of Lemma 14.20: "Lemma 6.17 … transfers the diagonal, block and profile bounds and both absolute
tails to the whole cube. We take the precision large enough to absorb `n³` for absolute sums". If every site `y` of the cube
has a subcube whose resolvent's block row and column at `y` agree with the cube's up to `η` (in operator norm of the block
row/column), the tails of the cube beyond `r` are at most the subcubes' tails plus `|Λ|η` (`blockTails_of_sub`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The far part of a block row of an extension by zero is a far part of the subcube's block row. -/
lemma sum_far_ext_row_le (h : Λ₂ ⊆ Λ) (r : ℝ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (y : Λ) :
    ∑ w ∈ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)),
        ‖block (extendByZero (Λ₁ := Λ) G₂) y w‖ ≤ absBlockRowSumBeyond r G₂ := by
  by_cases hy : y.1 ∈ Λ₂
  · let e : Λ₂ ↪ Λ := ⟨fun w => ⟨w.1, h w.2⟩, fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    set F₂ := Finset.univ.filter (fun w : Λ₂ => r < (supDist y.1 w.1 : ℝ)) with hF₂
    have hsub : F₂.map e ⊆ Finset.univ.filter (fun w : Λ => r < (supDist y.1 w.1 : ℝ)) := by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw').2⟩
    rw [← Finset.sum_subset hsub fun w hw hw' => ?_]
    · rw [Finset.sum_map]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        (sum_far_le_rowBeyond r G₂ ⟨y.1, hy⟩)
      rw [block_extendByZero]
      exact congrArg _ (dite_eq_left (show y.1 ∈ Λ₂ ∧ w.1 ∈ Λ₂ from ⟨hy, w.2⟩))
    · have hw2 : w.1 ∉ Λ₂ := fun hw2 => hw' (Finset.mem_map.2 ⟨⟨w.1, hw2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩, rfl⟩)
      rw [block_extendByZero, dite_eq_right (fun hh => hw2 hh.2), norm_zero]
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun w _ => ?_))
      (Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [block_extendByZero, dite_eq_right (fun hh => hy hh.1), norm_zero]

lemma sum_far_ext_col_le (h : Λ₂ ⊆ Λ) (r : ℝ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) (w : Λ) :
    ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)),
        ‖block (extendByZero (Λ₁ := Λ) G₂) y w‖ ≤ absBlockColSumBeyond r G₂ := by
  by_cases hw : w.1 ∈ Λ₂
  · let e : Λ₂ ↪ Λ := ⟨fun w => ⟨w.1, h w.2⟩, fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    set F₂ := Finset.univ.filter (fun y : Λ₂ => r < (supDist y.1 w.1 : ℝ)) with hF₂
    have hsub : F₂.map e ⊆ Finset.univ.filter (fun y : Λ => r < (supDist y.1 w.1 : ℝ)) := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy').2⟩
    rw [← Finset.sum_subset hsub fun y hy hy' => ?_]
    · rw [Finset.sum_map]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
        (sum_far_le_colBeyond r G₂ ⟨w.1, hw⟩)
      rw [block_extendByZero]
      exact congrArg _ (dite_eq_left (show y.1 ∈ Λ₂ ∧ w.1 ∈ Λ₂ from ⟨y.2, hw⟩))
    · have hy2 : y.1 ∉ Λ₂ := fun hy2 => hy' (Finset.mem_map.2 ⟨⟨y.1, hy2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩, rfl⟩)
      rw [block_extendByZero, dite_eq_right (fun hh => hy2 hh.1), norm_zero]
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ?_))
      (Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [block_extendByZero, dite_eq_right (fun hh => hw hh.2), norm_zero]

/-- **The tails of the cube from those of subcubes** agreeing in the block row and column of each site. -/
theorem blockTails_of_sub {r tl η : ℝ} (htl : 0 ≤ tl) (hη : 0 ≤ η) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hloc : ∀ y : Λ, ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (_ : Λ₂ ⊆ Λ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
      BlockTailsAtMost r tl G₂ ∧ ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η ∧
        ‖(G₁ - extendByZero G₂) * siteProj M y‖ ≤ η) :
    BlockTailsAtMost r (tl + Λ.card * η) G₁ := by
  have hcard : ∀ (y : Λ) (P : Λ → Prop) [DecidablePred P],
      ∑ _w ∈ Finset.univ.filter P, η ≤ Λ.card * η := fun y P _ => by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hη
    have := Finset.card_filter_le (Finset.univ : Finset Λ) P
    rw [Finset.card_univ, Fintype.card_coe] at this
    exact_mod_cast this
  have hbound : 0 ≤ tl + Λ.card * η := by positivity
  constructor
  · refine Real.iSup_le (fun y => ?_) hbound
    obtain ⟨Λ₂, h, G₂, ht, hrow, -⟩ := hloc y
    have h1 : ∀ w : Λ, matOpNorm (block G₁ y w) ≤ ‖block (extendByZero (Λ₁ := Λ) G₂) y w‖ + η := fun w => by
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
      have e : block G₁ y w = block (extendByZero (Λ₁ := Λ) G₂) y w + block (G₁ - extendByZero G₂) y w := by
        funext a b
        simp [block]
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_block_le_siteProj_mul _ y w).trans hrow))
    refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ((sum_far_ext_row_le h r G₂ y).trans ht.1) (hcard y _)
  · refine Real.iSup_le (fun w => ?_) hbound
    obtain ⟨Λ₂, h, G₂, ht, -, hcol⟩ := hloc w
    have h1 : ∀ y : Λ, matOpNorm (block G₁ y w) ≤ ‖block (extendByZero (Λ₁ := Λ) G₂) y w‖ + η := fun y => by
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
      have e : block G₁ y w = block (extendByZero (Λ₁ := Λ) G₂) y w + block (G₁ - extendByZero G₂) y w := by
        funext a b
        simp [block]
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_block_le_mul_siteProj _ y w).trans hcol))
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ((sum_far_ext_col_le h r G₂ w).trans ht.2) (hcard w _)

end QD.Lib.M9FullCore
