module

public import QD.Proofs.Blocks.FreezeUse

/-!
# Proposition 21.1, step 3: the bound and the increments of `Y(t') = ⟪ψ₁, Υ(t')ψ₂⟫`

proof of Proposition 21.1. `|Y(t')| ≤ δ⁻¹ ‖F₁(H)ψ₁‖ ‖F₂(H)ψ₂‖`, and a block bound of `Υ(t') - Υ(t)` (20.2) bounds
`|Y(t') - Y(t)|`; these are the inputs `hYbd`, `hinc` of `chain_bound`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma norm_Y_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ) {E δ : ℝ}
    (hδ : 0 < δ) (r : ℝ) (q : R3) (t : ℝ) (ψ₁ ψ₂ : Hil M) :
    ‖⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q t ψ₂⟫_ℂ‖ ≤
      δ⁻¹ * (‖Φ (filterFn χ₁ E δ) ψ₁‖ * ‖Φ (filterFn χ₂ E δ) ψ₂‖) := by
  rw [inner_upsilon_eq hAlg hΦ, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_) (by positivity)
  have h1 := (ContinuousLinearMap.le_opNorm (evol Φ (r ^ 2 * t)) (Φ (filterFn χ₁ E δ) ψ₁)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_evol_le hAlg hΦ _))
  have h2 := (norm_phase_apply_le q r _).trans ((ContinuousLinearMap.le_opNorm (evol Φ (r ^ 2 * t))
    (Φ (filterFn χ₂ E δ) ψ₂)).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_evol_le hAlg hΦ _)))
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

lemma norm_Y_sub_le {T T' : Hil M →L[ℂ] Hil M} {x y : Site} {ε : ℝ} (h : matOpNorm (siteBlock M (T' - T) x y) ≤ ε)
    (u v : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪vecAt x u.ofLp, T (vecAt y v.ofLp)⟫_ℂ - ⟪vecAt x u.ofLp, T' (vecAt y v.ofLp)⟫_ℂ‖ ≤ ε := by
  rw [norm_sub_rev, ← inner_sub_right, ← sub_apply, ← bilin_siteBlock]
  have := bilin_le_matOpNorm (siteBlock M (T' - T) x y) u v
  rw [hu, hv, mul_one, mul_one] at this
  exact this.trans h

end QD.Blocks
