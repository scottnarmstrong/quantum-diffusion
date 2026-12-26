module

public import QD.Defs.M6.Initial
public import QD.Lib.CrudeMono
public import QD.Lib.HeightLength

/-!
# Library: (G5) gives the initial estimate, for profile constants of either sign

§14.17, Definition 3.2 (G5), Definition 10.2. The general form of
`QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses`: no sign condition on the profile constants `C_pr` and `q₀`,
since the block bound of (G5) itself shows that the profile is nonnegative.
-/

public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.Lib.GoodInitialSigned

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A positive crude constant forces the profile to be nonnegative on `Λ`, so the crude bounds may be weakened. -/
lemma crude_weaken {Cpr q J R R' : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G)
    (hR0 : 0 < R) (hR : R ≤ R') : CrudeBoundsCore Cpr q J R' H G :=
  QD.Lib.CrudeMono.crude_mono h
    (fun x y => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.2.2 x y)) hR0) hR0 hR

/-- **The initial estimate from (G5)**, with the upper solutions of (G5) as witnesses and any real `C_pr`, `q₀`. -/
theorem initialEstimateUpper_of_goodClauses_signed {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ CG J μ E₀ : ℝ}
    {𝒢 : Finpartition Λ} {Z : List ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {gZ : ℂ → Λ → ℂ}
    (hH : H.IsHermitian) (hr : IsRangeOne H) (hsol : ∀ z ∈ Z, IsUpperSolution H S (timeOf J) z (gZ z))
    (hG : GoodClauses S Cpr ν₀ Cemp q₀ CG J E₀ 𝒢 Z H g gZ) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ) (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 Z H := by
  obtain ⟨hcrude, hexc, hpair, hdisp, -⟩ := hG
  have hJ0 : (0 : ℝ) < J := by linarith only [hJ]
  refine ⟨hH, hr, gZ, hsol, fun z hz => ?_, fun z hz Q hQ hs => ?_, fun z₁ h₁ z₂ h₂ => ?_, fun z hz i => ?_⟩
  · exact crude_weaken (hcrude z hz) (Real.rpow_pos_of_pos hJ0 _)
      (Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν]))
  · exact (hexc z hz Q hQ hs).imp (fun h => h.trans hform) (fun h => h.trans hform)
  · obtain ⟨hopp, heq⟩ := hpair z₁ h₁ z₂ h₂
    have hb : 0 < tauOf J + z₁.im := add_pos (Real.rpow_pos_of_pos hJ0 _) (hsol z₁ h₁).1
    have hh : heightLength (tauOf J) z₁.im ^ (-2 : ℝ) = tauOf J + z₁.im := by
      have h0 : 0 ≤ heightLength (tauOf J) z₁.im := Real.rpow_nonneg hb.le _
      rw [Real.rpow_neg h0, Real.rpow_two, QD.Lib.HeightLength.heightLength_sq hb, inv_inv]
    rw [sameSignError, hh] at heq
    exact ⟨hopp.trans (ENNReal.ofReal_le_ofReal hform), heq.trans hsame⟩
  · exact (hdisp z hz i).trans (by norm_num [Numbers.displacementBound])

end QD.Lib.GoodInitialSigned
