module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Lib.SiteTrace

/-!
# Library: the two Ward identities of the data at two parameters

§5.4: `G_s(z₂)⁻¹ - G_s(z₁)⁻¹ = 2i diag(Δ𝟙 + τSv)` and the two orders of the resolvent identity,
traced at each site, for two solutions of the shifted equation.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.WardData

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ} {s : ℝ}
  {z₁ z₂ : ℂ} {g₁ g₂ : σ → ℂ}

/-- `G_s(z₂)⁻¹ - G_s(z₁)⁻¹ = 2i diag(Δ𝟙 + τSv)`. -/
theorem shiftedArg_sub_shiftedArg :
    shiftedArg H' S s z₂ g₂ - shiftedArg H' S s z₁ g₁ = (2 * Complex.I) •
      orbDiag (fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x) := by
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hv : traceGap g₁ g₂ = (2 * Complex.I)⁻¹ • (g₁ - g₂) := by
    ext x
    simp [traceGap, div_eq_inv_mul]
  have hd : (2 * Complex.I) • (orbDiag (fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x) :
        Matrix (σ × Fin M) (σ × Fin M) ℂ) =
      (z₁ - z₂) • 1 + ((1 - s : ℝ) : ℂ) • (orbDiag (cplx S *ᵥ g₁) - orbDiag (cplx S *ᵥ g₂)) := by
    ext p q
    rcases eq_or_ne p q with rfl | hne
    · simp only [orbDiag, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, specGap, hv, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply,
        Pi.sub_apply]
      field_simp
    · simp [orbDiag, hne]
  rw [hd, shiftedArg, shiftedArg]
  module

/-- The Ward identities of the data: the two orders of the resolvent identity, traced at each site. -/
theorem data_pair
    (h₁ : SolvesShifted H' S s z₁ g₁) (h₂ : SolvesShifted H' S s z₂ g₂) :
    let G₁ := shiftedResolvent H' S s z₁ g₁
    let G₂ := shiftedResolvent H' S s z₂ g₂
    WardPair S (1 - s) (specGap z₁ z₂) (traceGap g₁ g₂) (twoRes G₁ G₂) ∧ twoRes G₂ G₁ = (twoRes G₁ G₂)ᵀ := by
  intro G₁ G₂
  refine ⟨?_, twoRes_swap G₁ G₂⟩
  set w : σ → ℂ := fun x => specGap z₁ z₂ + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ traceGap g₁ g₂)) x with hw
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hiff : IsUnit (shiftedArg H' S s z₁ g₁) ↔ IsUnit (shiftedArg H' S s z₂ g₂) := iff_of_true h₁.1 h₂.1
  have e₁ : G₁ - G₂ = (2 * Complex.I) • (G₁ * orbDiag w * G₂) := by
    simp only [G₁, G₂, shiftedResolvent]
    rw [Matrix.inv_sub_inv hiff, shiftedArg_sub_shiftedArg, ← hw, Matrix.mul_smul, Matrix.smul_mul]
  have e₂ : G₁ - G₂ = (2 * Complex.I) • (G₂ * orbDiag w * G₁) := by
    simp only [G₁, G₂, shiftedResolvent]
    rw [← neg_sub, Matrix.inv_sub_inv hiff.symm, ← neg_sub (shiftedArg H' S s z₂ g₂), Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, shiftedArg_sub_shiftedArg, ← hw, Matrix.mul_smul, Matrix.smul_mul]
  have key : ∀ Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ, G₁ - G₂ = (2 * Complex.I) • (Z * orbDiag w * Z') →
      twoRes Z Z' *ᵥ w = traceGap g₁ g₂ := by
    intro Z Z' h
    ext x
    have hx : siteTrace (G₁ - G₂) x = g₁ x - g₂ x := by
      rw [h₁.2 x, h₂.2 x]
      simp only [G₁, G₂, siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have hy : siteTrace (G₁ - G₂) x = (2 * Complex.I) * siteTrace (Z * orbDiag w * Z') x := by
      rw [h]
      simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← siteTrace_mul_orbDiag_mul, traceGap, ← hx, hy, mul_div_cancel_left₀ _ h2]
  refine ⟨key _ _ e₁, ?_⟩
  rw [← twoRes_swap]
  exact key _ _ e₂

end QD.Lib.WardData
