module

public import QD.Defs.M6.Initial
public import QD.Lib.CrudeMono

/-!
# Library: clause (G5) of a good datum is the initial estimate of Definition 10.2

Definition 3.2 (G5) and (Definition 10.2): for a datum `(Λ, E₀, 𝒢, Z)` the clauses (G5) at
the upper parameters of `Z` give the initial estimate at `Z` with every error `μ` above the two errors of (G5). The energy `E₀` of
the datum need not be the real part of the parameters (proof of Lemma 15.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.Lib.GoodInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The initial estimate from (G5)**, at all the parameters of the datum. -/
theorem initialEstimateUpper_of_goodClauses {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ CG J μ E₀ : ℝ} {𝒢 : Finpartition Λ}
    {Z : List ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {gZ : ℂ → Λ → ℂ} (hH : H.IsHermitian)
    (hr : IsRangeOne H) (hsol : ∀ z ∈ Z, IsUpperSolution H S (timeOf J) z (gZ z))
    (hG : GoodClauses S Cpr ν₀ Cemp q₀ CG J E₀ 𝒢 Z H g gZ) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ) (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 Z H := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hprofile : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1 := by
    intro x y
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hmono : J ^ (3 * ν₀ / 4) ≤ J ^ ν₀ := Real.rpow_le_rpow_of_exponent_le hJ (by linarith only [hν])
  have htau : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  refine ⟨hH, hr, gZ, hsol, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact QD.Lib.CrudeMono.crude_mono (hG.1 z hz) hprofile (Real.rpow_pos_of_pos hJ0 _) hmono
  · intro z hz Q hQ hsides
    obtain ⟨hfirst, hsecond⟩ := hG.2.1 z hz Q hQ hsides
    exact ⟨hfirst.trans hform, hsecond.trans hform⟩
  · intro z₁ h₁ z₂ h₂
    obtain ⟨hdist, herr⟩ := hG.2.2.1 z₁ h₁ z₂ h₂
    have him : 0 ≤ tauOf J + z₁.im := add_nonneg htau.le (hsol z₁ h₁).1.le
    have hinv : heightLength (tauOf J) z₁.im ^ (-2 : ℝ) = tauOf J + z₁.im := by
      rw [heightLength, ← Real.rpow_mul him, show (-(1 / 2 : ℝ)) * -2 = 1 by norm_num, Real.rpow_one]
    rw [sameSignError, hinv] at herr
    exact ⟨hdist.trans (ENNReal.ofReal_le_ofReal hform), herr.trans hsame⟩
  · intro z hz i
    refine (hG.2.2.2.1 z hz i).trans ?_
    unfold Numbers.displacementBound
    norm_num

end QD.Lib.GoodInitial
