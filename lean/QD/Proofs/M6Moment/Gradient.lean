module

public import QD.Proofs.M6Moment.Nuclear
public import QD.Lib.Eigenbasis
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma 10.9: the gradient of `‖·‖²₁₆` against the drift and the noise

"After normalization the nuclear norm of the gradient of `Y` is at most `2√Y`": with the gradient `Γ` of `F = ‖·‖²₁₆` from
(6.23) (i), `‖Γ‖₁ ≤ 2 M^{1/16} ‖Z‖₁₆`. Against a drift `D`, `|DF(Z) D| ≤ ‖Γ‖₁ ‖D‖`; against the noise, the bracket is
at most `‖Γ‖₁²` times the scalar variance bound.
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

/-- A bilinear test of a square matrix on unit vectors is at most its operator norm. -/
lemma norm_test_le {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) (ψ ψ' : n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hψ' : ∑ i, ‖ψ' i‖ ^ 2 = 1) : ‖star ψ ⬝ᵥ (D *ᵥ ψ')‖ ≤ ‖D‖ := by
  have hnv : ∀ f : n → ℂ, ∑ i, ‖f i‖ ^ 2 = 1 → QD.Lib.nv f = 1 := by
    intro f hf
    unfold QD.Lib.nv
    rw [EuclideanSpace.norm_eq]
    rw [hf, Real.sqrt_one]
  have h := QD.Lib.dot_le D ψ ψ'
  rwa [hnv ψ hψ, hnv ψ' hψ', mul_one, mul_one] at h

variable {M : ℕ}

/-- The nuclear norm of the gradient: `‖Γ‖₁ ≤ 2 M^{1/16} ‖Z‖₁₆`. -/
lemma nuclear_le (Z : Fin M → Fin M → ℂ) (Γ : Matrix (Fin M) (Fin M) ℂ)
    (hΓ : schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
      schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z)) :
    schattenNorm 1 Γ ≤ 2 * (M : ℝ) ^ (1 / 16 : ℝ) * schattenNorm 16 (Matrix.of Z) := by
  have e1 : (2 * ((8 : ℕ) : ℝ)) = 16 := by norm_num
  rw [e1] at hΓ
  refine hΓ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _))
  have hr : ((Matrix.of Z).rank : ℝ) ≤ M := by
    have := Matrix.rank_le_card_width (Matrix.of Z)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by norm_num)

/-- **The gradient against a drift.** -/
lemma abs_grad_le (Z : Fin M → Fin M → ℂ) (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ)
    (hL : ∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re)
    (hΓ : schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
      schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z)) (D : Matrix (Fin M) (Fin M) ℂ) :
    |L (D : Fin M → Fin M → ℂ)| ≤ 2 * (M : ℝ) ^ (1 / 16 : ℝ) * schattenNorm 16 (Matrix.of Z) * ‖D‖ := by
  have h := sum_sq_re_trace_le Γ (fun _ : Unit => D) (sq_nonneg ‖D‖) fun ψ ψ' hψ hψ' => by
    rw [Fintype.univ_unit, Finset.sum_singleton]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_test_le D ψ ψ' hψ hψ') 2
  rw [Fintype.univ_unit, Finset.sum_singleton, ← mul_pow] at h
  have h2 : |(Γᴴ * D).trace.re| ≤ schattenNorm 1 Γ * ‖D‖ :=
    abs_le.2 (abs_le_of_sq_le_sq' h (mul_nonneg (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _) (norm_nonneg _)))
  have e : L (D : Fin M → Fin M → ℂ) = (Γᴴ * D).trace.re := hL _
  rw [e]
  exact h2.trans (mul_le_mul_of_nonneg_right (nuclear_le Z Γ hΓ) (norm_nonneg _))

/-- **The bracket of the gradient against the noise.** -/
lemma sum_sq_grad_le (Z : Fin M → Fin M → ℂ) (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ)
    (hL : ∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re)
    (hΓ : schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
      schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {κ : Type*} [Fintype κ] (B : κ → Matrix (Fin M) (Fin M) ℂ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V) :
    ∑ ι, L (B ι : Fin M → Fin M → ℂ) ^ 2 ≤ 4 * (M : ℝ) ^ (1 / 8 : ℝ) * schattenNorm 16 (Matrix.of Z) ^ 2 * V := by
  have h := sum_sq_re_trace_le Γ B hV0 hV
  have e : ∑ ι, L (B ι : Fin M → Fin M → ℂ) ^ 2 = ∑ ι, ((Γᴴ * B ι).trace.re) ^ 2 :=
    Finset.sum_congr rfl fun ι _ => by rw [show L (B ι : Fin M → Fin M → ℂ) = (Γᴴ * B ι).trace.re from hL _]
  rw [e]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hV0)
  have h1 := nuclear_le Z Γ hΓ
  have h2 : schattenNorm 1 Γ ^ 2 ≤ (2 * (M : ℝ) ^ (1 / 16 : ℝ) * schattenNorm 16 (Matrix.of Z)) ^ 2 :=
    pow_le_pow_left₀ (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _) h1 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg M)]
  norm_num

end QD.M6Moment
