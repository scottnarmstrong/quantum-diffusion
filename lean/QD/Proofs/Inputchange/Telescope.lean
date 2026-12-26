module

public import QD.Proofs.Inputchange.Root
public import QD.Proofs.Inputchange.Branch

/-!
# Proposition 12.3: the telescoping over sites and bonds

"Split the range-one direction `V` of the segment into the matrices `PₓVPₓ` and `PₓVP_y + P_yVPₓ`, one for each site and one
for each unordered bond ... Consider one such direction at a time." The paper integrates along the segment; here the change is a
finite sum of steps. The pieces `piece V ι` with `ι` in `bonds Λ` (pairs at distance at most one) are added one at a time in the
order of `bondList Λ`; the partial sums `partSum V k` are masks of `V` (norm `≤ 27‖V‖`, Hermitian, range one), and
`partSum V N = V`. From a strict old solution `g`, `Strict.perturb` gives an old solution `gs k` at every `H + partSum V k`
within `27J^{50}‖V‖` of `G` (`chain`), ending at the given new solution. Two consecutive ones are localized at the root of the
added piece (`chain_step`, from `Root.step_loc`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The sites and bonds: the pairs at distance at most one. -/
noncomputable def bonds (Λ : Finset (Fin 3 → ℤ)) : Finset (Λ × Λ) :=
  Finset.univ.filter fun ι : Λ × Λ => supDist ι.2.1 ι.1.1 ≤ 1

/-- The order in which the pieces are added. -/
noncomputable def bondList (Λ : Finset (Fin 3 → ℤ)) : List (Λ × Λ) :=
  (bonds Λ).toList

lemma nodup_bondList : (bondList Λ).Nodup := Finset.nodup_toList _

lemma supDist_le_one_of_mem_bondList {ι : Λ × Λ} (h : ι ∈ bondList Λ) : supDist ι.2.1 ι.1.1 ≤ 1 :=
  (Finset.mem_filter.1 (Finset.mem_toList.1 h)).2

lemma length_bondList_le : (bondList Λ).length ≤ Fintype.card Λ ^ 2 := by
  rw [bondList, Finset.length_toList, sq, ← Fintype.card_prod]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The partial sum of the first `k` pieces. -/
noncomputable def partSum (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : ℕ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (((bondList Λ).take k).map (piece V)).sum

lemma partSum_zero (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : partSum V 0 = 0 := by
  simp [partSum]

lemma partSum_succ (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {k : ℕ} (hk : k < (bondList Λ).length) :
    partSum V (k + 1) = partSum V k + piece V (bondList Λ)[k] := by
  rw [partSum, partSum, List.map_take, List.map_take,
    List.sum_take_succ _ _ (by rw [List.length_map]; exact hk), List.getElem_map]

lemma partSum_eq (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : ℕ) :
    partSum V k = ∑ ι ∈ ((bondList Λ).take k).toFinset, piece V ι := by
  rw [partSum, List.sum_toFinset _ (l := (bondList Λ).take k) ((Finset.nodup_toList _).sublist (List.take_sublist _ _))]

lemma norm_partSum_le {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) (k : ℕ) :
    ‖partSum V k‖ ≤ 27 * ‖V‖ := by
  rw [partSum_eq, sum_piece]
  exact norm_maskBlocks_le _ hV

lemma isHermitian_partSum {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : V.IsHermitian) (k : ℕ) :
    (partSum V k).IsHermitian := by
  rw [partSum_eq]
  exact isHermitian_sum_piece _ hV

lemma isRangeOne_partSum {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) (k : ℕ) :
    IsRangeOne (partSum V k) := by
  rw [partSum_eq, sum_piece]
  exact isRangeOne_maskBlocks _ hV

lemma partSum_length {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) :
    partSum V (bondList Λ).length = V := by
  rw [partSum, List.take_length, bondList, Finset.sum_map_toList]
  refine (Finset.sum_subset (Finset.subset_univ _) fun ι _ hι => ?_).trans (sum_piece_univ V)
  exact piece_eq_zero_of_far hV fun hd => hι (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)

lemma bondList_length_ne_zero [Nonempty Λ] : (bondList Λ).length ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  rw [bondList, Finset.length_toList]
  refine Finset.card_ne_zero.2 ⟨(x, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [QD.Lib.Walk.supDist_self]
  exact zero_le_one

/-- **The chain of old solutions along the partial sums.** -/
theorem chain (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {J : ℝ} (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hVh : V.IsHermitian)
    (hVr : IsRangeOne V) (hV : 27 * ‖V‖ * J ^ 100 ≤ 1) {z : ℂ} {g g' : Λ → ℂ} (h : Strict H S J z g)
    (hm : Moved H V S J z g g') (hN : (bondList Λ).length ≠ 0) :
    ∃ gs : ℕ → Λ → ℂ, gs 0 = g ∧ gs (bondList Λ).length = g' ∧ ∀ k ≤ (bondList Λ).length,
      Old (H + partSum V k) S J z (gs k) ∧
        ‖shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k) - shiftedResolvent H S (timeOf J) z g‖ ≤
          27 * J ^ 50 * ‖V‖ := by
  classical
  have hJ1 : 1 ≤ J := by linarith
  have hE : ∀ k, ‖partSum V k‖ * J ^ 100 ≤ 1 := fun k =>
    le_trans (mul_le_mul_of_nonneg_right (norm_partSum_le hVr k) (by positivity)) (by linarith)
  have hex := fun k => h.perturb hM hS hJ hcard (isHermitian_partSum hVh k) (isRangeOne_partSum hVr k) (hE k)
  have h50 : ∀ k, J ^ 50 * ‖partSum V k‖ ≤ 27 * J ^ 50 * ‖V‖ := fun k => by
    have := mul_le_mul_of_nonneg_left (norm_partSum_le hVr k) (by positivity : (0 : ℝ) ≤ J ^ 50)
    linarith
  let gs : ℕ → Λ → ℂ := fun k =>
    if k = 0 then g else if k = (bondList Λ).length then g' else g + (hex k).choose
  have g0 : gs 0 = g := ite_eq_left rfl
  have gN : gs (bondList Λ).length = g' := by
    change (if (bondList Λ).length = 0 then g else if (bondList Λ).length = (bondList Λ).length then g' else _) = g'
    rw [ite_eq_right hN, ite_eq_left rfl]
  refine ⟨gs, g0, gN, fun k hk => ?_⟩
  by_cases h0 : k = 0
  · subst h0
    rw [g0, partSum_zero, add_zero, sub_self, norm_zero]
    exact ⟨h.old, by positivity⟩
  by_cases hNk : k = (bondList Λ).length
  · subst hNk
    rw [gN, partSum_length hVr]
    refine ⟨hm.old, hm.res.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (norm_nonneg V) (by positivity : (0 : ℝ) ≤ J ^ 50)
    nlinarith
  · have gk : gs k = g + (hex k).choose := by
      change (if k = 0 then g else if k = (bondList Λ).length then g' else _) = _
      rw [ite_eq_right h0, ite_eq_right hNk]
    rw [gk]
    obtain ⟨-, hold, hres⟩ := (hex k).choose_spec
    exact ⟨hold, hres.trans (h50 k)⟩

/-- **Two consecutive solutions of the chain are localized at the root of the added piece.** -/
theorem chain_step (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {J : ℝ} (hJ : 8000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hVr : IsRangeOne V) (hV : 27 * ‖V‖ * J ^ 100 ≤ 1) {z : ℂ} {g : Λ → ℂ} {gs : ℕ → Λ → ℂ}
    (hgs : ∀ k ≤ (bondList Λ).length, Old (H + partSum V k) S J z (gs k) ∧
      ‖shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k) - shiftedResolvent H S (timeOf J) z g‖ ≤
        27 * J ^ 50 * ‖V‖) {k : ℕ} (hk : k < (bondList Λ).length) :
    (∀ x, ‖gs (k + 1) x - gs k x‖ ≤ J ^ 43 * ‖V‖ * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 (bondList Λ)[k].1.1))) ∧
      OLoc ((J ^ 9)⁻¹ / 2) (bondList Λ)[k].1 (J ^ 48 * ‖V‖)
        (shiftedResolvent (H + partSum V (k + 1)) S (timeOf J) z (gs (k + 1)) -
          shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k)) := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨o₀, r₀⟩ := hgs k hk.le
  obtain ⟨o₁, r₁⟩ := hgs (k + 1) hk
  have e : H + partSum V (k + 1) = H + partSum V k + piece V (bondList Λ)[k] := by
    rw [partSum_succ V hk, add_assoc]
  rw [e] at o₁ r₁ ⊢
  refine step_loc hM hS hJ hcard hVr _ o₀ o₁ ?_
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (shiftedResolvent (H + partSum V k + piece V (bondList Λ)[k]) S (timeOf J) z (gs (k + 1)))
    (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent (H + partSum V k) S (timeOf J) z (gs k))
  rw [norm_sub_rev (shiftedResolvent H S (timeOf J) z g)] at htri
  have hsmall : 8 * J ^ 5 * (54 * J ^ 50 * ‖V‖) ≤ 1 := by
    have h45 : 16 ≤ J ^ 45 := le_trans (by norm_num) (le_trans (by linarith : (16 : ℝ) ≤ J)
      (le_self_pow₀ (by linarith) (by norm_num)))
    have e2 : 8 * J ^ 5 * (54 * J ^ 50 * ‖V‖) * J ^ 45 = 16 * (27 * ‖V‖ * J ^ 100) := by ring
    have h3 : 8 * J ^ 5 * (54 * J ^ 50 * ‖V‖) * J ^ 45 ≤ 16 := by rw [e2]; linarith
    have h4 : 0 ≤ 8 * J ^ 5 * (54 * J ^ 50 * ‖V‖) := by positivity
    nlinarith
  calc 8 * J ^ 5 * ‖_‖ ≤ 8 * J ^ 5 * (54 * J ^ 50 * ‖V‖) :=
        mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (by positivity)
    _ ≤ 1 := hsmall

end QD.Inputchange
