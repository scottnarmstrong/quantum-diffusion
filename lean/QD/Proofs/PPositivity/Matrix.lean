module

public import QD.Defs.Setting.Boundary
public import QD.Lib.ImaginaryTools
public import Mathlib.Algebra.Order.Chebyshev
public import QD.Lib.DiagonalResolvent

/-!
# Proposition 15.3: Schur's test for `[Im G]` on a family of sites

"On every family as in the statement, the Schur test bounds the norm of the off-diagonal part
by `3J^{-15}`. … the compression is bounded below by `(¼J^{-ν₀} - 3J^{-15}) Id ≻ 0`."
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder InnerProductSpace

namespace QD.PPositivity

variable {M : ℕ}

/-- A lower bound in the Loewner order bounds the quadratic form. -/
lemma form_lower {X : Matrix (Fin M) (Fin M) ℂ} {c : ℝ}
    (h : (X - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef) (v : Fin M → ℂ) :
    c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ (star v ⬝ᵥ (X *ᵥ v)).re := by
  have hvv : (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 := (Complex.le_def.1 (h.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul, hvv, Complex.zero_re] at h1
  linarith only [h1]

/-- A bilinear form of a matrix is bounded by its operator norm. -/
lemma norm_form_le (X : Matrix (Fin M) (Fin M) ℂ) (v w : Fin M → ℂ) :
    ‖star v ⬝ᵥ (X *ᵥ w)‖ ≤ ‖WithLp.toLp 2 v‖ * (‖X‖ * ‖WithLp.toLp 2 w‖) := by
  have h : star v ⬝ᵥ (X *ᵥ w) = ⟪WithLp.toLp 2 v, WithLp.toLp 2 (X *ᵥ w)⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 w)

/-- **Schur's test** (proof of Proposition 15.3): diagonal blocks of the imaginary part bounded below by `α`, off-diagonal blocks
of norm at
most `β`, and `β · #S < α`. -/
lemma posDef_imBoundaryMatrix {S : Finset Site} (B : S → S → Matrix (Fin M) (Fin M) ℂ) {α β : ℝ} (hβ : 0 ≤ β)
    (hdiag : ∀ s, (matImPart (B s s) - ((α : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hoff : ∀ s t, s ≠ t → ‖B s t‖ ≤ β) (hα : β * S.card < α) : (imBoundaryMatrix B).PosDef := by
  have hH : (imBoundaryMatrix B).IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [imBoundaryMatrix, star_mul', star_sub, star_inv₀, Complex.star_def, Complex.conj_I, map_ofNat,
      Complex.conj_conj]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
  set w : S → Fin M → ℂ := fun s o => v (s, o) with hw
  set C : S → S → Matrix (Fin M) (Fin M) ℂ := fun s t => (2 * Complex.I)⁻¹ • (B s t - (B t s)ᴴ) with hC
  have hsplit : star v ⬝ᵥ (imBoundaryMatrix B *ᵥ v) = ∑ s, ∑ t, star (w s) ⬝ᵥ (C s t *ᵥ w t) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    rfl
  set a : S → ℝ := fun s => ‖WithLp.toLp 2 (w s)‖ with ha
  have hterm : ∀ s t, (if s = t then (α + β) * a s ^ 2 else 0) - β * (a s * a t) ≤
      (star (w s) ⬝ᵥ (C s t *ᵥ w t)).re := by
    intro s t
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl]
      have h : α * a s ^ 2 ≤ (star (w s) ⬝ᵥ (C s s *ᵥ w s)).re := form_lower (hdiag s) (w s)
      exact le_trans (le_of_eq (by ring)) h
    · rw [ite_eq_right hst, zero_sub]
      have hCn : ‖C s t‖ ≤ β := by
        have hI : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
        have h := norm_sub_le (B s t) (B t s)ᴴ
        rw [Matrix.l2_opNorm_conjTranspose] at h
        rw [hC]
        dsimp only
        rw [norm_smul, hI]
        linarith only [h, hoff s t hst, hoff t s (Ne.symm hst)]
      have h1 := norm_form_le (C s t) (w s) (w t)
      have h2 : a s * (‖C s t‖ * a t) ≤ β * (a s * a t) := by
        rw [mul_left_comm β]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCn (norm_nonneg _)) (norm_nonneg _)
      exact (neg_le_neg (h1.trans h2)).trans
        (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hpos : 0 < ∑ s, a s ^ 2 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hv
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p.1, Finset.mem_univ _, pow_pos (norm_pos_iff.2 fun h => hp ?_) 2⟩
    exact congrFun (congrArg WithLp.ofLp h) p.2
  have hsum : 0 < (star v ⬝ᵥ (imBoundaryMatrix B *ᵥ v)).re := by
    rw [hsplit, Complex.re_sum]
    simp only [Complex.re_sum]
    refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hterm s t)
    have he : ∑ s, ∑ t, ((if s = t then (α + β) * a s ^ 2 else 0) - β * (a s * a t)) =
        (α + β) * ∑ s, a s ^ 2 - β * (∑ s, a s) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
      rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
    have hcs : (∑ s, a s) ^ 2 ≤ (S.card : ℝ) * ∑ s, a s ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S)) (f := a)
      rwa [Finset.card_univ, Fintype.card_coe] at h
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hcs hβ
    have h2 := mul_pos (sub_pos.2 hα) hpos
    have h3 := mul_nonneg hβ hpos.le
    linarith only [h1, h2, h3]
  exact Complex.pos_iff.2 ⟨hsum, (hH.im_star_dotProduct_mulVec_self v).symm⟩

end QD.PPositivity
