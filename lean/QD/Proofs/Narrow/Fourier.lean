module

public import QD.Proofs.Narrow.Inversion
public import QD.Lib.FourierProfile
public import QD.Lib.FourierParseval

/-!
# Proposition 21.4: the transforms `χ̂` of the profiles

The vector transform of `θ ↦ χ(θ)v` is `χ̂ v`; `χ̂` has an integrable first moment (it is
a Schwartz function up to scaling), which pays for dropping `e^{-2r²η|t - ω/(r²δ)|}` and for replacing the diffusion matrix;
and Parseval `∫ conj(χ̂₁) χ̂₂ = 2π ∫ χ₁χ₂` evaluates the constant test.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.FourierProfile
open scoped ContDiff Real FourierTransform InnerProductSpace ComplexConjugate Matrix

namespace QD.Narrow

variable {χ χ₁ χ₂ : ℝ → ℝ}

lemma fourierR_vecTest {m : ℕ} (χ : ℝ → ℝ) (v : Fin m → ℂ) (s : ℝ) :
    fourierR (vecTest χ v) s = fhat χ s • v := by
  unfold fourierR vecTest fhat fC fourierR
  simp_rw [smul_smul]
  exact integral_smul_const _ v

lemma pair_fourierR {m : ℕ} (χ₁ χ₂ : ℝ → ℝ) (v w : Fin m → ℂ) (T : Matrix (Fin m) (Fin m) ℂ) (s : ℝ) :
    star (fourierR (vecTest χ₁ v) s) ⬝ᵥ (T *ᵥ fourierR (vecTest χ₂ w) s) =
      star (fhat χ₁ s) * fhat χ₂ s * (star v ⬝ᵥ (T *ᵥ w)) := by
  rw [fourierR_vecTest, fourierR_vecTest]
  simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The first moment: `ω ↦ |ω| |χ̂(ω)|` is integrable. -/
lemma integrable_moment_fhat (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    Integrable fun s => |s| * ‖fhat χ s‖ := by
  set g := (hasCompactSupport_fC hc).toSchwartzMap (contDiff_fC hχ)
  have h := (𝓕 g).integrable_pow_mul volume 1
  rw [SchwartzMap.fourier_coe] at h
  have h2 := (h.comp_div (by positivity : (2 * π) ≠ 0)).const_mul (2 * π)
  refine h2.congr (ae_of_all _ fun s => ?_)
  change 2 * π * (‖s / (2 * π)‖ ^ 1 * ‖𝓕 (g : ℝ → ℂ) (s / (2 * π))‖) = |s| * ‖fhat χ s‖
  rw [fhat_eq, pow_one, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hg : (g : ℝ → ℂ) = fC χ := rfl
  rw [hg]
  field_simp

lemma norm_fhat_le' (χ : ℝ → ℝ) (s : ℝ) : ‖fhat χ s‖ ≤ ∫ θ, |χ θ| := by
  refine (norm_fhat_le s).trans (le_of_eq ?_)
  congr 1
  ext θ
  rw [fC, Complex.norm_real, Real.norm_eq_abs]

end QD.Narrow
