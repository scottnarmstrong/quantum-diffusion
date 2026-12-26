module

public import QD.Defs.M8.Law
public import QD.Defs.M8.Stopping

/-!
# Declarations shared by Lemma 13.10 and proofs

General forms of four declarations that proofs of the statements hold and Lemma 13.10 also needs:
* `DriftConsts`: eight real constants, the shape of `M6Rows.Consts`, with the field names of the live drift bound;
* `lengthR_tenPow16_eq_radius`: the length `R` of §3 at the exponent `10⁻¹⁶` is the radius of §13 (`M8O11Claim/Steps`);
* `zero_le_boxdataQf`: `Q_f ≥ 0` (`Box/Sample`);
* `fourthPowerHyp_of_strictTests`: the strict fourth-power test gives the fourth-power hypothesis (`M8Tail/LiveData`).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Eight real constants of a bound along the live flow: `C_f`, `C_k`, `C_U`, `C_V`, the length threshold `L₀`, the radius
`ε₀`, a spectral margin `δ` and a bound `A'` on the spectral parameter. -/
structure DriftConsts where
  Cf : ℝ
  Ck : ℝ
  CU : ℝ
  CV : ℝ
  L₀ : ℝ
  ε₀ : ℝ
  δ : ℝ
  A' : ℝ

/-- `M3.lengthR L 10⁻¹⁶` is the radius `M8.radius L = L^{10^{-16}}`. -/
lemma lengthR_tenPow16_eq_radius (L : ℝ) : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
  have e : (1 / 10 ^ 16 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) := by norm_num
  rw [M3.lengthR, M8.radius, e]

/-- The quadratic form `Q_f` of the box data is nonnegative, for every height `h`. -/
lemma zero_le_boxdataQf (h : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    0 ≤ M8.boxdataQf h Λobs G := by
  have hv : ∀ v : Λ → ℂ, 0 ≤ M3.euclidNormSq v := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_nonneg (inv_nonneg.2 (sq_nonneg h)) (add_nonneg (hv _) (hv _))

/-- The strict fourth-power test of `M8.JumpTestsStrict` (threshold `L^{-0.08}h²`) gives the fourth-power hypothesis
`M3.FourthPowerHyp` with `υ = L^{-0.04}`. -/
lemma fourthPowerHyp_of_strictTests {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {L η s : ℝ} {qpol qstar qmax : ℕ} (hL : 0 < L) (hh : 0 ≤ heightLength (1 - s) η)
    (ht : M8.JumpTestsStrict S g₀ G₀ G L η s qpol qstar qmax) :
    M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) (heightLength (1 - s) η) G := by
  intro G' hG' x₀ ψ hψ
  have hυ : 0 ≤ L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s) η := mul_nonneg (Real.rpow_nonneg hL.le _) hh
  have hsq : M4.wJump L (heightLength (1 - s) η) = (L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s) η) ^ 2 := by
    have hpow : (L ^ (-(4 / 100 : ℝ))) ^ 2 = L ^ (-(8 / 100 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hL.le]
      norm_num
    rw [M4.wJump, mul_pow, hpow]
  refine (Real.sqrt_le_sqrt ((ht G' hG').1 x₀ ψ hψ).1.le).trans_eq ?_
  rw [hsq, Real.sqrt_sq hυ]

end QD.Lib.M8SquareShared
