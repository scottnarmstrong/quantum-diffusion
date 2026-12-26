module

public import QD.Proofs.Inputchange.Local

/-!
# Proposition 12.3: one piece of the input is localized at its root

"Split the range-one direction `V` of the segment into the matrices `PₓVPₓ` and `PₓVP_y + P_yVPₓ`, one for each site and one
for each unordered bond." The piece `piece V ι` (`Roots.lean`) at `ι = (u, w)` has its blocks at `(u, w)` and `(w, u)` only, so
`D̃_u (piece V ι) D̃_u = e^{κ|w-u|_∞} piece V ι` (`owt_piece_owt`); for a range-one `V` the piece vanishes unless `|w-u|_∞ ≤ 1`
(`piece_eq_zero_of_far`). Hence `oLoc_piece`: the piece is localized at `u` with constant `e^κ · 27‖V‖`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma piece_eq_mask (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Λ × Λ) :
    piece V ι = maskBlocks (fun u w => decide (canon u w ∈ ({ι} : Finset (Λ × Λ)))) V := by
  rw [← sum_piece, Finset.sum_singleton]

lemma block_piece_of_eq (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {ι : Λ × Λ} {u w : Λ} (h : canon u w = ι) :
    block (piece V ι) u w = block V u w := by
  rw [piece_eq_mask, block_maskBlocks]
  simp [h]

lemma entry_eq_block (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) : Y p q = block Y p.1 q.1 p.2 q.2 := rfl

/-- The weights at the root of a piece are constant on its blocks. -/
lemma owt_piece_owt (κ : ℝ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : Λ × Λ) :
    owt M κ ι.1 * piece V ι * owt M κ ι.1 = ((Real.exp (κ * supDist ι.2.1 ι.1.1) : ℝ) : ℂ) • piece V ι := by
  ext p q
  rw [owt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, entry_eq_block (piece V ι)]
  by_cases h : canon p.1 q.1 = ι
  · rcases canon_eq_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, QD.Lib.Walk.supDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      ring
    · rw [h1, h2, QD.Lib.Walk.supDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  · rw [block_piece_eq_zero V h]
    simp

/-- A piece of a range-one matrix at two sites farther than one apart vanishes. -/
lemma piece_eq_zero_of_far {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) {ι : Λ × Λ}
    (hd : ¬ supDist ι.2.1 ι.1.1 ≤ 1) : piece V ι = 0 := by
  have hne : ι.1 ≠ ι.2 := by
    intro e
    rw [e, QD.Lib.Walk.supDist_self] at hd
    exact hd zero_le_one
  have hnb : ∀ u w : Λ, (u = ι.1 ∧ w = ι.2) ∨ (u = ι.2 ∧ w = ι.1) → u ≠ w ∧ ¬ IsNNBond u.1 w.1 := by
    rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hne, fun hb => hd ?_⟩
      rw [QD.Lib.SupDist.supDist_comm]
      exact supDist_le_one_of_isNNBond hb
    · exact ⟨Ne.symm hne, fun hb => hd (supDist_le_one_of_isNNBond hb)⟩
  ext p q
  rw [entry_eq_block (piece V ι), Matrix.zero_apply]
  by_cases h : canon p.1 q.1 = ι
  · obtain ⟨h1, h2⟩ := hnb p.1 q.1 (canon_eq_cases h)
    rw [block_piece_of_eq V h, hV p.1 q.1 h1 h2]
    rfl
  · rw [block_piece_eq_zero V h]
    rfl

/-- **A piece is localized at its root**: `‖D̃_u (piece V ι) D̃_u‖ ≤ e^κ · 27‖V‖`. -/
lemma oLoc_piece {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : IsRangeOne V) {κ : ℝ} (hκ : 0 ≤ κ) (ι : Λ × Λ) :
    OLoc κ ι.1 (Real.exp κ * (27 * ‖V‖)) (piece V ι) := by
  rw [oLoc_iff, owt_piece_owt, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hP : ‖piece V ι‖ ≤ 27 * ‖V‖ := by
    rw [piece_eq_mask]
    exact norm_maskBlocks_le _ hV
  by_cases hd : supDist ι.2.1 ι.1.1 ≤ 1
  · refine mul_le_mul (Real.exp_le_exp.2 ?_) hP (norm_nonneg _) (Real.exp_pos _).le
    have : ((supDist ι.2.1 ι.1.1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hd
    nlinarith
  · rw [piece_eq_zero_of_far hV hd, norm_zero, mul_zero]
    positivity

/-- **The first term of the resolvent identity is localized**: `G' (piece V ι) G` with `G = Z⁻¹`, `G' = Z'⁻¹`. -/
lemma oLoc_res_piece_res {Z Z' V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ} (hc : ConjData Z κ b₁ b₂)
    (hc' : ConjData Z' κ b₁ b₂) (hV : IsRangeOne V) (ι : Λ × Λ) :
    OLoc κ ι.1 (2 * b₂ * (Real.exp κ * (27 * ‖V‖) * (2 * b₂))) (Z'⁻¹ * (piece V ι * Z⁻¹)) :=
  ((oLoc_piece hV hc.κ0 ι).mul_right (hc.norm_owt'_conj_inv_le ι.1)).mul_left
    (norm_owt_conj_inv_le hc'.range hc'.unit hc'.κ0 hc'.κ1 hc'.b₂0 hc'.off hc'.inv hc'.small ι.1)

/-- The site traces of a localized matrix: `|⟨Y⟩ₓ| ≤ K e^{-2κ|x-o|_∞}`. -/
lemma OLoc.siteTrace_le {κ : ℝ} {o : Λ} {K : ℝ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : OLoc κ o K Y) (x : Λ) :
    ‖siteTrace Y x‖ ≤ K * Real.exp (-(2 * κ * supDist x.1 o.1)) := by
  have h1 := norm_normTrace_le (block Y x x)
  have h2 := h.block_le x x
  have e : -(κ * supDist x.1 o.1 + κ * supDist x.1 o.1) = -(2 * κ * supDist x.1 o.1) := by ring
  rw [e] at h2
  exact h1.trans h2

end QD.Inputchange
