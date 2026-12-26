module

public import QD.Lib.BlockSchur
public import QD.Lib.BlockNorm
public import QD.Lib.SiteBounds
public import QD.Lib.SupDist

/-!
# Proposition 12.3: the input change split into sites and bonds (Step 3)

"Split the range-one direction `V` of the segment into the matrices `P_x V P_x` and `P_x V P_y + P_y V P_x`, one for each site and
one for each unordered bond." Unordered pairs `{u, w}` of sites are represented by the ordered pair `canon u w`, smaller site first
in a fixed enumeration of `Λ`; `piece V ι` keeps the blocks of `V` at `(u, w)` with `canon u w = ι`. Every partial sum of the
pieces keeps the blocks of a symmetric set of pairs (`sum_piece`), so it is Hermitian with `V` and, for `V` of range one, has
norm at most `27‖V‖` (block Schur test; at most `27` sites within distance one). The pieces sum to `V`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `V` with the blocks outside the pairs `m` set to zero. -/
def maskBlocks (m : Λ → Λ → Bool) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => if m p.1 q.1 then V p q else 0

lemma block_maskBlocks (m : Λ → Λ → Bool) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (maskBlocks m V) x y = if m x y then block V x y else 0 := by
  ext a b
  by_cases h : m x y <;> simp [block, maskBlocks, h]

/-- A nearest-neighbour bond has `ℓ^∞` length one. -/
lemma supDist_le_one_of_isNNBond {x y : Fin 3 → ℤ} (h : IsNNBond x y) : supDist x y ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  have := Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact this.trans_eq h

/-- A mask of a range-one matrix has norm at most `27 ‖V‖`. -/
lemma norm_maskBlocks_le (m : Λ → Λ → Bool) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) :
    ‖maskBlocks m V‖ ≤ 27 * ‖V‖ := by
  classical
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun x y => if supDist x.1 y.1 ≤ 1 then ‖V‖ else 0) _
    (by positivity) (fun x y => by split_ifs <;> simp) (fun x y => by rw [QD.Lib.SupDist.supDist_comm])
    (fun x => ?_) (fun x y => ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast QD.Lib.SiteBounds.card_supDist_le_one x) (norm_nonneg _)
  · rw [block_maskBlocks]
    by_cases hm : m x y
    · rw [ite_eq_left hm]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left (by rw [QD.Lib.Walk.supDist_self]; exact zero_le_one)]
        exact QD.Lib.norm_block_le V x x
      by_cases hb : IsNNBond x.1 y.1
      · rw [ite_eq_left (supDist_le_one_of_isNNBond hb)]
        exact QD.Lib.norm_block_le V x y
      · rw [hV x y hxy hb, norm_zero]
        split_ifs <;> simp
    · rw [ite_eq_right hm, norm_zero]
      split_ifs <;> simp

/-- The ordered representative of the unordered pair `{u, w}`. -/
noncomputable def canon (u w : Λ) : Λ × Λ :=
  if Fintype.equivFin Λ u ≤ Fintype.equivFin Λ w then (u, w) else (w, u)

lemma canon_comm (u w : Λ) : canon u w = canon w u := by
  unfold canon
  by_cases h1 : Fintype.equivFin Λ u ≤ Fintype.equivFin Λ w <;>
    by_cases h2 : Fintype.equivFin Λ w ≤ Fintype.equivFin Λ u
  · have : u = w := (Fintype.equivFin Λ).injective (le_antisymm h1 h2)
    subst this
    rfl
  · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2]
  · exact absurd (le_of_not_ge h1) h2

/-- The piece of `V` at the site or bond `ι`. -/
noncomputable def piece (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Λ × Λ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  maskBlocks (fun u w => decide (canon u w = ι)) V

/-- A partial sum of the pieces is a mask. -/
lemma sum_piece (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (P : Finset (Λ × Λ)) :
    ∑ ι ∈ P, piece V ι = maskBlocks (fun u w => decide (canon u w ∈ P)) V := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [piece, maskBlocks, Matrix.of_apply, decide_eq_true_eq]
  rw [Finset.sum_ite_eq]

/-- The pieces sum to `V`. -/
lemma sum_piece_univ (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ∑ ι, piece V ι = V := by
  rw [sum_piece]
  ext p q
  simp [maskBlocks]

/-- A mask symmetric in the pair of sites keeps a Hermitian matrix Hermitian. -/
lemma isHermitian_maskBlocks {m : Λ → Λ → Bool} (hm : ∀ u w, m u w = m w u) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hV : V.IsHermitian) : (maskBlocks m V).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply]
  simp only [maskBlocks, Matrix.of_apply, hm q.1 p.1]
  split_ifs
  · exact (congrFun (congrFun hV p) q)
  · simp

lemma isHermitian_sum_piece (P : Finset (Λ × Λ)) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : V.IsHermitian) :
    (∑ ι ∈ P, piece V ι).IsHermitian := by
  rw [sum_piece]
  exact isHermitian_maskBlocks (fun u w => by rw [canon_comm]) hV

/-- A mask of a range-one matrix has range one. -/
lemma isRangeOne_maskBlocks (m : Λ → Λ → Bool) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) :
    IsRangeOne (maskBlocks m V) := by
  intro x y hxy hb
  rw [block_maskBlocks, hV x y hxy hb]
  simp

/-- The blocks of a piece vanish away from its site or bond. -/
lemma block_piece_eq_zero (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {ι : Λ × Λ} {u w : Λ} (h : canon u w ≠ ι) :
    block (piece V ι) u w = 0 := by
  rw [piece, block_maskBlocks]
  simp [h]

lemma canon_eq_cases {u w : Λ} {ι : Λ × Λ} (h : canon u w = ι) : (u = ι.1 ∧ w = ι.2) ∨ (u = ι.2 ∧ w = ι.1) := by
  unfold canon at h
  split_ifs at h <;> subst h <;> simp

end QD.Inputchange
