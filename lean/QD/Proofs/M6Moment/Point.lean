module

public import QD.Proofs.M6Moment.Good
public import QD.Proofs.M6Moment.Normal
public import QD.Proofs.M6Moment.Smooth
public import QD.Lib.SchattenNorm
public import QD.Lib.SchattenZero
public import QD.Lib.BlockRunDrift

/-!
# Lemma 10.9: the bounds at one time, in the forms of the far and near runs

The bounds read up to the stopping time (`Bounds`) give, at a time `t ≤ T`, the moment bound, the scalar test bounds
`≤ W h² f` and `≤ W h` with `W = C_B C_op⁴ C_q/M` (by the convolution bound `∑_w f f ≤ C_q min(h, h² f)`), the two drift bounds
and the far and near Schatten-8 bracket bounds (`run_point`). The start: `Y` of `m·1` is `|m|²` on the diagonal block and `0`
off it (`blockMoment_smul_one`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma normMoment_blockL (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    normMoment (blockL x y (Matrix.of.symm G)) = M6.blockMoment G x y := rfl

/-- The bounds at one time. -/
lemma run_point (D : Setup Λ M) (K : Consts) (x y : Λ) {t : ℝ} (htT : t ≤ D.T)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hB : Bounds D K x y t G) {Cq' : ℝ} (hCq' : 0 ≤ Cq') (hCB : 0 ≤ K.CB)
    (hCqB : 0 ≤ K.CqB)
    (hconv : ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1 ≤
      Cq' * min (heightLength (1 - t) D.z.im) (heightLength (1 - t) D.z.im ^ 2 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :
    normMoment (blockL x y (Matrix.of.symm G)) ≤ K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 t ∧
    (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
        K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t) ∧
    (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
        K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - t) D.z.im) ∧
    ‖Matrix.of ((∑ b : Root Λ, block (rootDrift D.S t G b) x y : Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ)‖ ≤
      K.CqB / (M : ℝ) ^ 2 * (heightLength (1 - t) D.z.im ^ 2 *
        profile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1) ∧
    ‖Matrix.of ((∑ b : Root Λ, block (rootDrift D.S t G b) x y : Matrix (Fin M) (Fin M) ℂ) : Fin M → Fin M → ℂ)‖ ≤
      K.CqB / (M : ℝ) ^ 2 * heightLength (1 - t) D.z.im ^ (3 / 2 : ℝ) ∧
    (t < K.Tf →
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (noise D.S t G x y i)ᴴ * noise D.S t G x y i) ≤
        K.CB * K.Cmom * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t ∧
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, noise D.S t G x y i * (noise D.S t G x y i)ᴴ) ≤
        K.CB * K.Cmom * heightLength (1 - t) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 t) ∧
    (K.Tf < t →
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (noise D.S t G x y i)ᴴ * noise D.S t G x y i) ≤
        K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - t) D.z.im ∧
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, noise D.S t G x y i * (noise D.S t G x y i)ᴴ) ≤
        K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - t) D.z.im) := by
  obtain ⟨hmom, hsc, hdr, hfar, hnr⟩ := hB
  have hlen : D.len t = heightLength (1 - t) D.z.im := D.len_eq htT
  simp only [prof, hlen] at hmom hsc hdr hfar hnr
  have e8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  have hk0 : 0 ≤ K.CB * K.Cop ^ 4 / M := by
    have := pow_nonneg (sq_nonneg K.Cop) 2
    rw [← pow_mul] at this
    positivity
  have hsc' : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 / M * (Cq' * min (heightLength (1 - t) D.z.im)
        (heightLength (1 - t) D.z.im ^ 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1)) :=
    fun ψ ψ' h1 h2 => (hsc ψ ψ' h1 h2).trans (mul_le_mul_of_nonneg_left hconv hk0)
  refine ⟨hmom, fun ψ ψ' h1 h2 => ?_, fun ψ ψ' h1 h2 => ?_, ?_, ?_, fun ht => ?_, fun ht => ?_⟩
  · refine (hsc' ψ ψ' h1 h2).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hCq') hk0) ?_)
    simp only [profAt]
    ring
  · refine (hsc' ψ ψ' h1 h2).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCq') hk0) ?_)
    ring
  · exact hdr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  · exact hdr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  · rcases hfar with h | h
    · exact absurd h (not_le.2 ht)
    · rw [e8]
      exact ⟨h.2, h.1⟩
  · rcases hnr with h | h
    · exact absurd h (not_le.2 ht)
    · rw [e8]
      exact ⟨h.2, h.1⟩

/-- `‖1‖₁₆ = M^{1/16}`. -/
lemma schattenNorm_one_sixteen :
    schattenNorm 16 (1 : Matrix (Fin M) (Fin M) ℂ) = (M : ℝ) ^ (1 / 16 : ℝ) := by
  unfold schattenNorm
  have hH := Matrix.isHermitian_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)
  have h1 : (1 : Matrix (Fin M) (Fin M) ℂ)ᴴ * 1 =
      1 * Matrix.diagonal (fun _ : Fin M => ((1 : ℝ) : ℂ)) * (1 : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
    simp
  rw [QD.Lib.SchattenNorm.sum_eigenvalues_of_diagonalization hH (fun _ => 1) (by simp) h1 (fun r => r ^ ((16 : ℝ) / 2))]
  simp

/-- `Y` of the start `m·1`. -/
lemma blockMoment_smul_one (hM : 0 < M) (m : ℂ) (x y : Λ) :
    M6.blockMoment (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) x y = if x = y then ‖m‖ ^ 2 else 0 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  unfold M6.blockMoment
  split_ifs with hxy
  · have e : block (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) x y = m • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      subst hxy
      ext a b
      simp [block, Matrix.one_apply]
    rw [e, QD.Lib.SchattenNorm.schattenNorm_smul (by norm_num), schattenNorm_one_sixteen, mul_pow,
      ← Real.rpow_natCast ((M : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hMr.le]
    rw [← mul_assoc, mul_comm _ (‖m‖ ^ 2), mul_assoc, ← Real.rpow_add hMr]
    norm_num
  · have e : block (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) x y = 0 := by
      ext a b
      simp [block, hxy]
    rw [e, QD.Lib.SchattenZero.schattenNorm_zero' (by norm_num)]
    simp

end QD.M6Moment
