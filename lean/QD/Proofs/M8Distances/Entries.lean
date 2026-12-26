module

public import QD.Lib.Walk
public import QD.Lib.BlockNorm

/-!
# Lemma 13.8: entries of the two-resolvent matrix from blocks

"On the complement, Step 1 absorbs even `n^{200}` and the sum over entries." The entry `𝒳(Z, Z')_{xy} = M⁻¹Tr(Z_{xy}Z'_{yx})` is at
most `‖Z_{xy}‖‖Z'_{yx}‖` (`norm_twoRes_entry_le`), so the band bound (13.19) of the blocks bounds the far entries of `X⁺`
(`norm_twoRes_far_le`): this is the entry bound `δ` of `norm_dispMat_le` (`Displace.lean`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `𝒳(Z, Z')_{xy}` is the normalized trace of `Z_{xy} Z'_{yx}`. -/
lemma twoRes_apply_eq_trace (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes Z Z' x y = (M : ℂ)⁻¹ * Matrix.trace (block Z x y * block Z' y x) := by
  simp only [twoRes, Matrix.trace, Matrix.diag, Matrix.mul_apply, block]

/-- **An entry of the two-resolvent matrix**: `|𝒳(Z, Z')_{xy}| ≤ ‖Z_{xy}‖ ‖Z'_{yx}‖`. -/
lemma norm_twoRes_entry_le (hM : 0 < M) (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes Z Z' x y‖ ≤ ‖block Z x y‖ * ‖block Z' y x‖ := by
  rw [twoRes_apply_eq_trace, norm_mul, norm_inv, Complex.norm_natCast]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have htr : ‖Matrix.trace (block Z x y * block Z' y x)‖ ≤ M * (‖block Z x y‖ * ‖block Z' y x‖) := by
    calc ‖Matrix.trace (block Z x y * block Z' y x)‖ ≤ ∑ a : Fin M, ‖(block Z x y * block Z' y x) a a‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a : Fin M, ‖block Z x y‖ * ‖block Z' y x‖ := Finset.sum_le_sum fun a _ =>
          (QD.Lib.Walk.norm_entry_le_norm _ a a).trans (Matrix.l2_opNorm_mul _ _)
      _ = M * (‖block Z x y‖ * ‖block Z' y x‖) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (M : ℝ)⁻¹ * ‖Matrix.trace (block Z x y * block Z' y x)‖ ≤ (M : ℝ)⁻¹ * (M * (‖block Z x y‖ * ‖block Z' y x‖)) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ‖block Z x y‖ * ‖block Z' y x‖ := by field_simp

/-- `r < |d|_∞` gives a coordinate with `r < |dᵢ|`. -/
lemma exists_coord_of_lt_norm {r : ℝ} (hr : 0 ≤ r) {d : Fin 3 → ℝ} (h : r < ‖d‖) : ∃ i, r < |d i| := by
  by_contra hne
  push Not at hne
  exact absurd ((pi_norm_le_iff_of_nonneg hr).2 fun i => by rw [Real.norm_eq_abs]; exact hne i) (not_le.2 h)

/-- **The far entries of `X⁺ = 𝒳(G, G^*)`**: if the blocks of `G` with a coordinate distance `> r` are at most `K` and `‖G‖ ≤ B`,
the entries of `X⁺` with `|x - y|_∞ > r` are at most `KB`. -/
lemma norm_twoRes_far_le (hM : 0 < M) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {r K B : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hGn : ‖G‖ ≤ B) (hb : ∀ (i : Fin 3) (x y : Λ), r < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G x y‖ ≤ K) (x y : Λ)
    (hxy : r < ‖fun j => ((x.1 - y.1) j : ℝ)‖) : ‖twoRes G Gᴴ x y‖ ≤ K * B := by
  obtain ⟨i, hi⟩ := exists_coord_of_lt_norm hr hxy
  have hb' := hb i x y (by simpa using hi)
  have hn : ‖block Gᴴ y x‖ ≤ B := (QD.Lib.norm_block_le _ _ _).trans
    ((Matrix.l2_opNorm_conjTranspose G).le.trans hGn)
  exact (norm_twoRes_entry_le hM G Gᴴ x y).trans (mul_le_mul hb' hn (norm_nonneg _) hK)

end QD.M8Distances
