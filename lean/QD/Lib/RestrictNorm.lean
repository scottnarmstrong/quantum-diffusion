module

public import QD.Lib.CubeVec
public import QD.Lib.L1Shells

/-!
# Library: restricting a state to a finite set of sites does not increase its norm

Moved unchanged from Proposition 19.3 (`QD/Proofs/Shells/Retained.lean`), needed by Proposition 22.2 (the case `l = 0`, where the
coefficient of the spread is the restriction of `ψ` to the ball).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace QD.Lib.RestrictNorm

open QD.Lib.CubeVec QD.Lib.L1Shells

variable {M : ℕ}

lemma vecNorm2_restrict_le (S : Finset Site) (φ : Hil M) : vecNorm2 (restrictToCube S φ) ≤ ‖φ‖ := by
  set v := restrictToCube S φ with hv
  have h1 : ⟪extendCubeVec v, φ⟫_ℂ = ((vecNorm2 v ^ 2 : ℝ) : ℂ) := by
    rw [inner_ext_left, ← hv, vecNorm2_sq]
    push_cast
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul (v p)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (extendCubeVec v) φ
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_ext, sq] at h2
  rcases (vecNorm2_nonneg v).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left h2 h

end QD.Lib.RestrictNorm
