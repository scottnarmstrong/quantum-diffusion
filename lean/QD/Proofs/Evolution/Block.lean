module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Diffusion
public import QD.Defs.M13.Solution
public import QD.Lib.CalcAdjoint

/-!
# Proposition 3.7: the block of Proposition 21.1 at `δ = 1`, `E = 0`, `χ₁ = χ₂ = F` (proof of Proposition 3.7)

"Then `δΥ_q(t)_{xy} = P_xF(H)e^{ir²tH}𝗆_qe^{-ir²tH}F(H)P_y`": `F(H)* = F(H)` for real `F` (`QD.Lib.CalcAdjoint`). The integrand
of (21.1) with `χ₁ = χ₂ = F`, `E = 0`, `δ = 1` is the integrand of the target wherever the boundary blocks and the diffusion
matrices agree on `tsupport F`, and vanishes off `tsupport F`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix ComplexConjugate

namespace QD.Evolution

variable {M : ℕ}

/-- `δ Υ_q(t)` at `δ = 1`, `E = 0`, `χ₁ = χ₂ = F` is `F(H) e^{ir²tH} 𝗆_q e^{-ir²tH} F(H)`, for a real, continuous, bounded `F`. -/
lemma upsilon_one_eq {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {F : ℝ → ℝ}
    (hFc : Continuous F) (hFb : ∃ C : ℝ, ∀ s, ‖(F s : ℂ)‖ ≤ C) (r : ℝ) (q : R3) (t : ℝ) (x y : Site) :
    ((1 : ℝ) : ℂ) • siteBlock M (upsilonOp Φ F F 0 1 r q t) x y =
      siteBlock M (Φ (fun s => (F s : ℂ)) * evol Φ (-(r ^ 2 * t)) * phaseMultiplier M q r * evol Φ (r ^ 2 * t) *
        Φ (fun s => (F s : ℂ))) x y := by
  have hf : filterFn F 0 1 = fun s => (F s : ℂ) := funext fun s => by simp only [filterFn, sub_zero, div_one]
  have hadj : ContinuousLinearMap.adjoint (Φ fun s => (F s : ℂ)) = Φ fun s => (F s : ℂ) := by
    rw [QD.Lib.CalcAdjoint.adjoint_calc hΦ (f := fun s => (F s : ℂ)) (continuous_ofReal.comp hFc).measurable hFb]
    simp only [Complex.conj_ofReal]
  simp only [upsilonOp, hf, hadj, ofReal_one, inv_one, one_smul]
  rfl

/-- The integrand of (21.1) at `δ = 1`, `E = 0`, `χ₁ = χ₂ = F` is the target's integrand, entrywise, when the boundary
blocks and the diffusion matrices agree on `tsupport F`. -/
lemma blocks_integrand_eq {F : ℝ → ℝ} {DM D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ}
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ} {x y : Site} (t : ℝ) (q : R3)
    (hD : ∀ s ∈ tsupport F, DM s = D s) (hxy : ∀ s ∈ tsupport F, Gb s x y = G0 x y s)
    (hyx : ∀ s ∈ tsupport F, Gb s y x = G0 y x s) (s : ℝ) (o o' : Fin M) :
    (((F ((s - 0) / 1) * F ((s - 0) / 1) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
        ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))) o o' =
      ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
        ((2 * I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o))) := by
  simp only [sub_zero, div_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  by_cases hs : s ∈ tsupport F
  · rw [hD s hs, hxy s hs, hyx s hs, sq]
  · rw [image_eq_zero_of_notMem_tsupport hs]
    simp only [zero_mul, ofReal_zero, mul_zero, zero_pow two_ne_zero]

end QD.Evolution
