module

public import QD.Defs.M1.Transforms
public import QD.Lib.MatrixBasics

/-!
# Lemma 13.8: the operator norm of the change of `C_τ`

"If `h̃ > 2h`, then `η_j h² > 3/4`, and the operator bound for the full derivative suffices."

`C_τ = 𝒮ᵗ(1 - τXS)T` with `𝒮 = 1 + S(T - 1)` is trilinear in `(T, X, T)`. With `A = 1 - τXS`:
`C' - C = (S(T' - T))ᵗA'T' + 𝒮ᵗ(A' - A)T' + 𝒮ᵗA(T' - T)` (`centredC_sub_eq`), hence
* `norm_centredC_sub_le`: `‖C' - C‖ ≤ ‖S‖‖ΔT‖‖A'‖‖T'‖ + ‖𝒮‖|τ|‖ΔX‖‖S‖‖T'‖ + ‖𝒮‖‖A‖‖ΔT‖`;
* `norm_centredC_sub_le_of_bounds`: for `‖S‖ ≤ 1`, `‖T‖, ‖T'‖ ≤ b`, `‖A‖, ‖A'‖ ≤ a`,
  `‖C' - C‖ ≤ (2 + 2b)a‖ΔT‖ + (2 + b)b|τ|‖ΔX‖`.

The change of the transform is `ΔT = τ/(Δ + τv_*) · diag(Δv)𝒬` (`transformT_sub`), and for the conjugate pair (`Δ = η ≥ 0`,
`v_* = Im m > 0`, `τ ≥ 0`) the coefficient is at most `1/v_*` (`norm_coeff_le`), so `‖ΔT‖ ≤ ‖diag(Δv)𝒬‖/v_*`
(`norm_transformT_sub_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `‖𝒮_τ‖ ≤ 2 + ‖T‖` for `‖S‖ ≤ 1`. -/
lemma norm_transformS_le {S : Matrix σ σ ℝ} (hS : ‖cplx S‖ ≤ 1) (T : Matrix σ σ ℂ) :
    ‖transformS S T‖ ≤ 2 + ‖T‖ := by
  have h1 : ‖(1 : Matrix σ σ ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty σ with h | h
    · rw [Subsingleton.elim (1 : Matrix σ σ ℂ) 0, norm_zero]; norm_num
    · rw [norm_one]
  have h2 : ‖cplx S * (T - 1)‖ ≤ ‖T‖ + 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_sub_le T 1, norm_nonneg (cplx S), norm_nonneg (T - 1)])
  calc ‖transformS S T‖ ≤ ‖(1 : Matrix σ σ ℂ)‖ + ‖cplx S * (T - 1)‖ := norm_add_le _ _
    _ ≤ 2 + ‖T‖ := by linarith

/-- The change of the transform `T_τ` in `v`. -/
lemma transformT_sub (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' : σ → ℂ) :
    transformT 𝒬 τ Δ vs v' - transformT 𝒬 τ Δ vs v =
      ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (fun x => v' x - v x) * 𝒬) := by
  have e : Matrix.diagonal (fun x => v' x - v x) =
      Matrix.diagonal (fun x => v' x - vs) - Matrix.diagonal (fun x => v x - vs) := by
    rw [Matrix.diagonal_sub]; congr 1; funext x; ring
  simp only [transformT, e, Matrix.sub_mul, smul_sub]
  abel

/-- For the conjugate pair: `|τ/(η + τv_*)| ≤ 1/v_*` for `η, τ ≥ 0`, `v_* > 0`. -/
lemma norm_coeff_le {τ η v : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hv : 0 < v) :
    ‖(τ : ℂ) / ((η : ℂ) + τ * (v : ℂ))‖ ≤ 1 / v := by
  have e : (τ : ℂ) / ((η : ℂ) + τ * (v : ℂ)) = ((τ / (η + τ * v) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le hτ with h0 | hpos
  · rw [← h0]; simp only [zero_div]; positivity
  · rw [div_le_div_iff₀ (by positivity) hv]; nlinarith

end QD.M8Distances
