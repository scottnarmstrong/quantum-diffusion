/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QD.Proofs.GaussianIsoperimetry.OUFamily
public import QD.Proofs.GaussianIsoperimetry.CompactDerivativeBounds
public import QD.Proofs.GaussianIsoperimetry.BoundedComposition

/-! # Regularity and domination for the nonlinear OU family

Adapted from `Critical2DKPZ/Ehrhard/OUComposition.lean` in
https://github.com/scottnarmstrong/Critical2DKPZ.
-/

@[expose] public noncomputable section

open Set
open QD.GaussianIsoperimetry.Gaussian (coordinateDerivative)

namespace QD.GaussianIsoperimetry

/-- Ornstein–Uhlenbeck averaging preserves a uniform gradient bound for each coordinate derivative. -/
theorem abs_coordinateDerivative_ouAverage_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : HasPolynomiallyBoundedCoordinateDerivatives F) {G : ℝ}
    (hgrad : ∀ y, ‖fderiv ℝ F y‖ ≤ G) (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin n) : |coordinateDerivative (fun y => ouAverage F y t) j x| ≤ G := by
  have h := norm_fderiv_ouAverage_le hF hgrad x ht
  simpa only [coordinateDerivative, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] using
    ((fderiv ℝ (fun y => ouAverage F y t) x).le_opNorm (Pi.single j 1)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Ornstein–Uhlenbeck averaging preserves uniform bounds on second coordinate derivatives. -/
theorem abs_secondCoordinateDerivative_ouAverage_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : HasPolynomiallyBoundedSecondCoordinateDerivatives F) {H : ℝ}
    (hsecond : ∀ i j y, |coordinateDerivative (coordinateDerivative F i) j y| ≤ H)
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    |coordinateDerivative (coordinateDerivative (fun y => ouAverage F y t) i) j x| ≤ H := by
  rw [secondCoordinateDerivative_ouAverage hF, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have he : Real.exp (-t) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  exact (mul_le_mul he (abs_ouAverage_le (hsecond i j) x t) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- The compact range discharges every spatial growth condition in the
nonlinear backward-time differentiation theorem. -/
theorem hasPolynomiallyBoundedSecond_ouComposition {n k : ℕ}
    {f : Fin k → (Fin n → ℝ) → ℝ}
    (hf : ∀ i, HasPolynomiallyBoundedThirdCoordinateDerivatives (f i))
    {a b G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hbound : ∀ i y, f i y ∈ Icc a b)
    (hgrad : ∀ i y, ‖fderiv ℝ (f i) y‖ ≤ G)
    (hsecond : ∀ i j l y, |coordinateDerivative (coordinateDerivative (f i) j) l y| ≤ H)
    {Ψ : (Fin k → ℝ) → ℝ}
    (hΨ : ∀ z, (∀ i, z i ∈ Icc a b) → ContDiffAt ℝ 2 Ψ z)
    {t : ℝ} (ht : 0 ≤ t) :
    HasPolynomiallyBoundedSecondCoordinateDerivatives (fun y => Ψ (ouFamily f (t, y))) := by
  have hf₂ := fun i => hasPolynomiallyBoundedSecond_of_third (hf i)
  have hf₁ := fun i => hasPolynomiallyBoundedCoordinateDerivatives_of_second (hf₂ i)
  obtain ⟨M, hM, hv, _, hg, hh⟩ :=
    IsCompact.exists_bound_secondDerivatives (isCompact_probabilitySubbox a b) hΨ
  have hrange (y) := ouFamily_mem_Icc hf₁ hbound y t
  exact hasPolynomiallyBoundedSecond_comp_of_bounded
    (fun y => hΨ _ (hrange y)) (contDiff_ouFamily_space hf t) hM hG hH
    (fun y => hv _ (hrange y)) (fun i y => hg i _ (hrange y))
    (fun i j y => hh i j _ (hrange y))
    (fun i j y => abs_coordinateDerivative_ouAverage_le (hf₁ i) (hgrad i) y ht j)
    (fun i j l y => abs_secondCoordinateDerivative_ouAverage_le (hf₂ i) (hsecond i) y ht j l)

end QD.GaussianIsoperimetry

end
