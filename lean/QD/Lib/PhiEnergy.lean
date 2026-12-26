module

public import QD.Lib.SmoothCompare
public import QD.Lib.EnergyForm

/-!
# Library: the energy `ℰ_τ` at `τ = J^{-2}`

`‖f‖_ℰ ≤ ‖f‖`, `‖ℰ_τ‖_τ ≤ 1`, and `ℰ_τ` is an energy floor at `r = J`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal

open QD.Lib.RelNormForms QD.Lib.Smooth

namespace QD.Lib.PhiEnergy

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ}

/-- `‖f‖_ℰ ≤ ‖f‖`. -/
lemma formLen_phi_le (hS : IsWalk S) (J : ℝ) (f : Λ → ℂ) : formLen (phi J S) f ≤ √(sq f) := by
  refine Real.sqrt_le_sqrt ((phi_form_le hS J f 0).trans_eq ?_)
  have h0 : dform S (0 : Λ → ℂ) = 0 := by simp [dform]
  rw [sub_zero, h0, mul_zero, add_zero]

/-- `‖ℰ_τ‖_τ ≤ 1`. -/
lemma relNorm_phi_self_le (hS : IsWalk S) (J : ℝ) : relNorm (phi J S) (phi J S) ≤ ENNReal.ofReal 1 := by
  refine relNorm_le_of_norm_form_le zero_le_one fun f w => ?_
  have hΦ := phi_posSemidef hS J
  refine QD.Lib.DirichletForms.norm_form_le_of_sandwich (Φ := phi J S) (D := phi J S) zero_le_one ?_ ?_ f w
  · rw [Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  · rw [Complex.ofReal_one, one_smul]
    exact hΦ.add hΦ

/-- `ℰ_τ` has the floor of Lemma 5.16 at `r = J`, with `c₁ = 1/2`. -/
lemma isEnergyFloor_phi (hS : IsWalk S) (hL : (1 - cplx S).PosSemidef) {J : ℝ} (hJ : 0 < J) :
    IsEnergyFloor S (phi J S) J (1 / 2) := by
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ _
  have hr : J ≤ tauOf J ^ (-(1 / 2 : ℝ)) := by
    rw [tauOf, ← Real.rpow_mul hJ.le]
    norm_num
  have hsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => hS.symm y x
  have h := QD.Lib.EnergyForm.isEnergyFloor_cfc hsymm hL hτ le_rfl hJ hr
  have e : energyForm S (tauOf J) 0 = cfc (fun x : ℝ => (x + 0) / (x + (0 + tauOf J))) (1 - cplx S) := by
    rw [zero_add]
    have h2 := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 hτ).2
    rw [energyForm, zero_add]
    exact h2
  rw [← e, energyForm_eq_phi hS hJ] at h
  exact h

end QD.Lib.PhiEnergy
