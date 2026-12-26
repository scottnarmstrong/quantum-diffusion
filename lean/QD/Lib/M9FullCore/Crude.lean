module

public import QD.Lib.ProfileAnti
public import QD.Lib.ProfileBounds
public import QD.Lib.CrudeMono
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools

/-!
# Lemma 14.20: the crude bounds (G1) from the bounds of Lemma 14.19

proof of Lemma 14.20: "In particular `CJ^{γ₁}p_J` at the middle order is below `J^{ν₀/2}p_J` at order `q₀` for large
`M` by the fixed-order profile comparison." The profile decreases in its order (`QD.Lib.ProfileAnti.profile_anti`), and the upper
bound on `Im G_{xx}` follows from the block bound.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **(G1)'s crude bounds** from a block profile bound at a larger order and a lower bound on `Im G_{xx}`. -/
lemma crude_of_bounds {Cpr q₀ qMid J R C : ℝ} (hC : 0 < Cpr) (hJ : 0 < J) (hq₀ : 0 < q₀) (hq : q₀ ≤ qMid)
    (hC0 : 0 < C) (hCR : C ≤ R) {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : matOpNorm H ≤ R)
    (hblk : ∀ x y : Λ, matOpNorm (block G x y) ≤ C * profile Cpr qMid J x.1 y.1)
    (hIm : ∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - ((C⁻¹ : ℝ) : ℂ) • 1)) :
    CrudeBoundsCore Cpr q₀ J R H G := by
  have hR0 : 0 < R := hC0.trans_le hCR
  have hp : ∀ x y : Fin 3 → ℤ, 0 ≤ profile Cpr qMid J x y := fun x y => by
    have hqm : 0 < qMid := hq₀.trans_le hq
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨hH, fun x => ⟨?_, ?_⟩, fun x y => ?_⟩
  · have h1 : (((C⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
      rw [← sub_smul, ← Complex.ofReal_sub]
      refine Matrix.PosSemidef.one.smul ?_
      have : R⁻¹ ≤ C⁻¹ := inv_anti₀ hC0 hCR
      exact_mod_cast sub_nonneg.2 this
    have := (hIm x).add h1
    rwa [sub_add_sub_cancel] at this
  · have hn : ‖matImPart (block G x x)‖ ≤ R := by
      refine (QD.Lib.MatImPart.norm_matImPart_le _).trans ((hblk x x).trans ?_)
      have := QD.Lib.ProfileBounds.profile_le_one hC.le (hq₀.trans_le hq).le hJ.le x.1 x.1
      calc C * profile Cpr qMid J x.1 x.1 ≤ C * 1 := mul_le_mul_of_nonneg_left this hC0.le
        _ ≤ R := by linarith
    exact (QD.Lib.CrudeMono.posSemidef_of_norm_le (QD.Lib.ImaginaryTools.isHermitian_matImPart _) hR0 hn).1
  · refine (hblk x y).trans ?_
    calc C * profile Cpr qMid J x.1 y.1 ≤ R * profile Cpr qMid J x.1 y.1 :=
          mul_le_mul_of_nonneg_right hCR (hp _ _)
      _ ≤ R * profile Cpr q₀ J x.1 y.1 :=
          mul_le_mul_of_nonneg_left (QD.Lib.ProfileAnti.profile_anti hC hJ hq₀ hq _ _) hR0.le

end QD.Lib.M9FullCore
