module

public import QD.Defs.M1.Walk
public import QD.Lib.BlockSchur
public import QD.Lib.MatrixNorms

/-!
# Lemma 14.6: discarding the small blocks of the correction

"Discard the diagonal and bond blocks of `V₀` of norm at most `J_-^{-B₀}/100`, in Hermitian pairs.
The discarded part has norm at most `J_-^{-B₀}/2` by bounded degree. The retained blocks meet at most `C J_-^{2B₀} u / M` sites and
their Hilbert–Schmidt norm is at most `C √(u/M)`."

The rounding of the retained blocks in the paper is done in `Select.lean` by a countable dense set.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Selection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The blocks of `V` of operator norm greater than `δ`. -/
noncomputable def keep (δ : ℝ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun p q => if δ < ‖block V p.1 q.1‖ then V p q else 0

lemma block_keep (δ : ℝ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (keep δ V) x y = if δ < ‖block V x y‖ then block V x y else 0 := by
  ext a b
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

lemma norm_block_swap {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : V.IsHermitian) (x y : Λ) :
    ‖block V y x‖ = ‖block V x y‖ := by
  have e : block V y x = (block V x y)ᴴ := by
    ext a b
    exact (hV.apply (y, a) (x, b)).symm
  rw [e, Matrix.l2_opNorm_conjTranspose]

lemma isHermitian_keep {δ : ℝ} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : V.IsHermitian) : (keep δ V).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  unfold keep
  rw [norm_block_swap hV p.1 q.1]
  split_ifs
  · exact hV.apply p q
  · exact star_zero _

lemma isRangeOne_keep {δ : ℝ} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) : IsRangeOne (keep δ V) := by
  intro x y hxy hnn
  rw [block_keep, hV x y hxy hnn, ite_self]

/-- A site has at most six neighbours. -/
lemma card_near_le (x : Λ) : (Finset.univ.filter fun y : Λ => x = y ∨ IsNNBond x.1 y.1).card ≤ 7 := by
  set N : Finset (Fin 3 → ℤ) := (Finset.univ : Finset (Option (Fin 3 × Bool))).image
    fun o => o.elim 0 fun p => Pi.single p.1 (if p.2 then 1 else -1) with hN
  have hNc : N.card ≤ 7 := by
    refine Finset.card_image_le.trans ?_
    simp
  refine le_trans (Finset.card_le_card_of_injOn (fun y : Λ => y.1 - x.1) (fun y hy => ?_) ?_) hNc
  · rw [hN, Finset.coe_image]
    rcases (Finset.mem_filter.1 hy).2 with h | h
    · refine ⟨none, Finset.mem_univ _, ?_⟩
      rw [h]
      exact (sub_self _).symm
    · unfold IsNNBond at h
      rw [Fin.sum_univ_three] at h
      have key : ∃ i : Fin 3, ∃ b : Bool, y.1 - x.1 = Pi.single i (if b then 1 else -1) := by
        have h3 : ((x.1 0 - y.1 0).natAbs = 1 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2) ∨
            (x.1 0 = y.1 0 ∧ (x.1 1 - y.1 1).natAbs = 1 ∧ x.1 2 = y.1 2) ∨
            (x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ (x.1 2 - y.1 2).natAbs = 1) := by omega
        have one : ∀ i : Fin 3, (x.1 i - y.1 i).natAbs = 1 → (∀ j, j ≠ i → x.1 j = y.1 j) →
            ∃ b : Bool, y.1 - x.1 = Pi.single i (if b then 1 else -1) := by
          intro i hi hj
          have hs : y.1 i - x.1 i = 1 ∨ y.1 i - x.1 i = -1 := by omega
          have e : y.1 - x.1 = Pi.single i (y.1 i - x.1 i) := by
            funext j
            by_cases hji : j = i
            · subst hji
              rw [Pi.single_eq_same, Pi.sub_apply]
            · rw [Pi.single_eq_of_ne hji, Pi.sub_apply, hj j hji, sub_self]
          rcases hs with hs | hs
          · exact ⟨true, e.trans (by rw [hs]; rfl)⟩
          · exact ⟨false, e.trans (by rw [hs]; rfl)⟩
        rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · refine ⟨0, one 0 a fun j hj => ?_⟩
          fin_cases j
          · exact absurd rfl hj
          · exact b
          · exact c
        · refine ⟨1, one 1 b fun j hj => ?_⟩
          fin_cases j
          · exact a
          · exact absurd rfl hj
          · exact c
        · refine ⟨2, one 2 c fun j hj => ?_⟩
          fin_cases j
          · exact a
          · exact b
          · exact absurd rfl hj
      obtain ⟨i, b, e⟩ := key
      exact ⟨some (i, b), Finset.mem_univ _, e.symm⟩
  · intro y _ y' _ h
    exact Subtype.ext (sub_left_injective h)

/-- The discarded part has norm at most `7δ` (Schur test, bounded degree). -/
lemma norm_sub_keep_le {δ : ℝ} (hδ : 0 ≤ δ) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) : ‖V - keep δ V‖ ≤ 7 * δ := by
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun x y => if x = y ∨ IsNNBond x.1 y.1 then δ else 0) _
    (by positivity) (fun x y => ?_) (fun x y => ?_) (fun x => ?_) (fun x y => ?_)
  · split_ifs
    exacts [hδ, le_rfl]
  · have hs : IsNNBond x.1 y.1 ↔ IsNNBond y.1 x.1 := by
      have e : ∀ i : Fin 3, (x.1 i - y.1 i).natAbs = (y.1 i - x.1 i).natAbs := fun i => by omega
      unfold IsNNBond
      simp only [e]
    simp only [eq_comm (a := x), hs]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_le x) hδ
  · have e : block (V - keep δ V) x y = block V x y - block (keep δ V) x y := rfl
    rw [e, block_keep]
    by_cases h : x = y ∨ IsNNBond x.1 y.1
    · rw [ite_eq_left h]
      split_ifs with hd
      · rw [sub_self, norm_zero]
        exact hδ
      · rw [sub_zero]
        exact not_lt.1 hd
    · rw [ite_eq_right h]
      rw [not_or] at h
      rw [hV x y h.1 h.2, ite_self, sub_zero, norm_zero]

/-- The operator norm of the retained part is at most the Hilbert–Schmidt norm of `V`. -/
lemma norm_sq_keep_le (δ : ℝ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖keep δ V‖ ^ 2 ≤ ∑ p, ∑ q, ‖V p q‖ ^ 2 := by
  refine (QD.Lib.MatrixNorms.norm_sq_le_sum _).trans
    (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_)
  unfold keep
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2

/-- The retained blocks meet at most `‖V‖²_HS / δ²` sites. -/
lemma support_keep {δ : ℝ} (hδ : 0 ≤ δ) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : V.IsHermitian) :
    ∃ A : Finset (Fin 3 → ℤ), (∀ p q : Λ × Fin M, keep δ V p q ≠ 0 → p.1.1 ∈ A ∧ q.1.1 ∈ A) ∧
      (A.card : ℝ) * δ ^ 2 ≤ ∑ p, ∑ q, ‖V p q‖ ^ 2 := by
  set F : Finset Λ := Finset.univ.filter fun x => ∃ y, δ < ‖block V x y‖ with hF
  refine ⟨F.image Subtype.val, fun p q h => ?_, ?_⟩
  · have hd : δ < ‖block V p.1 q.1‖ := by
      by_contra hc
      exact h (ite_eq_right hc)
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, q.1, hd⟩),
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.1, ?_⟩)⟩
    rwa [norm_block_swap hV]
  · have e : ∑ p, ∑ q, ‖V p q‖ ^ 2 = ∑ x : Λ, ∑ y : Λ, ∑ a, ∑ b, ‖block V x y a b‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [e, Finset.card_image_of_injective _ Subtype.val_injective]
    have h1 : ∀ x ∈ F, δ ^ 2 ≤ ∑ y : Λ, ∑ a, ∑ b, ‖block V x y a b‖ ^ 2 := by
      intro x hx
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hx).2
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ a, ∑ b, ‖block V x y a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y))
      exact (pow_le_pow_left₀ hδ hy.le 2).trans (QD.Lib.MatrixNorms.norm_sq_le_sum _)
    calc (F.card : ℝ) * δ ^ 2 = ∑ _x ∈ F, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, ∑ y : Λ, ∑ a, ∑ b, ‖block V x y a b‖ ^ 2 := Finset.sum_le_sum h1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun x _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end QD.M9Selection
