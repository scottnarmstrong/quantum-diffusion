module

public import QD.Proofs.Inputchange.Setup
public import QD.Lib.GridTerm
public import QD.Lib.InputchangeShared

/-!
# Proposition 12.3: the real transform near one ("the initial cell estimate")

At a real parameter `T - 1 = v_*⁻¹ diag(Im g - v_*) 𝒬`, and `‖diag(w)𝒬‖` is at most the largest cell root mean square of `w`
(`QD.Lib.GridTerm`), which is at most that of `g - m` since `|Im(g - m)| ≤ |g - m|`: `‖T - 1‖ ≤ μ/c` when every cell root
mean square is at most `μ` and `v_* ≥ c` (`realT_sub_one_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The real transform is near one**: `‖T - 1‖ ≤ μ/c`. -/
lemma realT_sub_one_le (𝒢 : Finpartition Λ) {τ : ℝ} (hτ : τ ≠ 0) {E μ c : ℝ} (hμ : 0 ≤ μ) (hc : 0 < c)
    (hv : c ≤ vStarReal E) {g : Λ → ℂ} (hrms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) :
    ‖transformT (cellAverage 𝒢) τ 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) - 1‖ ≤ μ / c := by
  have hv0 : 0 < vStarReal E := hc.trans_le hv
  have e : (τ : ℂ) / (0 + τ * ((vStarReal E : ℝ) : ℂ)) = (((vStarReal E)⁻¹ : ℝ) : ℂ) := by
    have h1 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    have h2 : ((vStarReal E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0.ne'
    rw [zero_add, Complex.ofReal_inv]
    field_simp
  unfold transformT
  rw [add_sub_cancel_left, e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hv0.le)]
  have hA := QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢
    (fun x => (((g x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ)) hμ fun Q hQ => QD.Lib.InputchangeShared.boxMean_sub_im_le (hrms Q hQ)
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hc hv) hA (norm_nonneg _) (inv_nonneg.2 hc.le)

end QD.Inputchange
