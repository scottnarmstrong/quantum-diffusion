module

public import QD.Proofs.M8Tail.Positive

/-!
# The size of the dual vector (proof of Lemma 13.9)

"This vector is known at `s₁`, with `‖u_s‖_∞ ≤ CR⁴ℓ_in^{8·10⁻⁸}`." `norm_dual_le`: for `X̄ ≥ 0` with `X̄w = v`, `w ≥ d > 0`,
`Re v ≤ V`, a stochastic `S ≥ 0` and `‖f‖_∞ ≤ 1`, the vector `u = f + δSX̄f` has `‖u‖_∞ ≤ 1 + δV/d`. With the continued Ward
identity of `continuation_pos` (`X̄_{s'}(η + τ'S Im g_{s₁}) = Im g_{s₁}`, `τ' = 1 - s'`), `w = η + τ'S Im g_{s₁} ≥ τ'R⁻²`,
`V = R²` and `δ = s' - s ≤ s' - s₁` this is `‖u_s‖_∞ ≤ 1 + R⁴(1 - s₁)/(1 - s') = 1 + R⁴(h̃(s')/h̃(s₁))²`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι]

lemma norm_mulVec_le_of_rowSum {X : Matrix ι ι ℂ} (hX : IsNonneg X) {w v : ι → ℂ} (hW : X *ᵥ w = v) {d V : ℝ}
    (hd : 0 < d) (hw : ∀ y, (d : ℂ) ≤ w y) (hV : ∀ x, (v x).re ≤ V) {f : ι → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (x : ι) :
    ‖(X *ᵥ f) x‖ ≤ V / d := by
  have hrow := rowSum_le hX hW hd hw x
  calc ‖(X *ᵥ f) x‖ ≤ ∑ y, ‖X x y‖ * ‖f y‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun y _ => norm_mul _ _
    _ ≤ ∑ y, ‖X x y‖ := Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (norm_nonneg _) (hf y)
    _ = (∑ y, X x y).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun y _ => norm_eq_re_of_nonneg (hX x y)
    _ ≤ (v x).re / d := hrow
    _ ≤ V / d := div_le_div_of_nonneg_right (hV x) hd.le

/-- `‖f + δSX̄f‖_∞ ≤ 1 + δV/d`. -/
lemma norm_dual_le {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y)
    (hrow : ∀ x, ∑ y, S x y = 1) {w v : ι → ℂ} (hW : X *ᵥ w = v) {d V : ℝ} (hd : 0 < d) (hw : ∀ y, (d : ℂ) ≤ w y)
    (hV : ∀ x, (v x).re ≤ V) {f : ι → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (x : ι) :
    ‖(f + (δ : ℂ) • ((cplx S * X) *ᵥ f)) x‖ ≤ 1 + δ * (V / d) := by
  have hXf := norm_mulVec_le_of_rowSum hX hW hd hw hV hf
  have hSXf : ‖((cplx S * X) *ᵥ f) x‖ ≤ V / d := by
    rw [← Matrix.mulVec_mulVec]
    calc ‖(cplx S *ᵥ (X *ᵥ f)) x‖ ≤ ∑ y, S x y * ‖(X *ᵥ f) y‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [norm_mul]
          simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hS x y)]
      _ ≤ ∑ y, S x y * (V / d) := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hXf y) (hS x y)
      _ = V / d := by rw [← Finset.sum_mul, hrow, one_mul]
  calc ‖(f + (δ : ℂ) • ((cplx S * X) *ᵥ f)) x‖ ≤ ‖f x‖ + δ * ‖((cplx S * X) *ᵥ f) x‖ := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
    _ ≤ 1 + δ * (V / d) := add_le_add (hf x) (mul_le_mul_of_nonneg_left hSXf hδ)

end QD.M8Tail
