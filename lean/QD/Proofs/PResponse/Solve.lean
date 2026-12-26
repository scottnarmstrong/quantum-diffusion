module

public import QD.Lib.TransferSums
public import QD.Defs.M7.Continuation

/-!
# Proposition 17.1: the equation for the continuation and the continuation error at time one

proof of Proposition 17.1 (Step 2, (17.14)): factoring `Id - τXS = (Id + τX(Id - S))𝓕'` gives
`(𝓕')⁻¹ = Id + τ𝒴`, so `r²τ𝒞'u' = T'ᵗf` gives `τ𝒴f = r²τT'u' - f` (`tau_continuation_mulVec`), and the same for the transposes
(`tau_continuation_transpose_mulVec`).

Source: (Step 4): at time one the multiplier of the operator norm in the distance (5.28) is
`|Δ|` for opposite signs and `η` for equal signs (`norm_mul_sub_continuation_le_of_opp`, `mul_sub_continuation_le_of_same`).
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `𝓕'(Id + τ𝒴) = Id`, from `Id - τXS = (Id + τX(Id - S))𝓕'` (proof of Proposition 17.1). -/
lemma transfer_mul_one_add_continuation (S : Matrix n n ℝ) (t : ℝ) (X : Matrix n n ℂ)
    (hN : IsUnit (1 + (t : ℂ) • (X * (1 - cplx S)))) (hA : IsUnit (1 - (t : ℂ) • (X * cplx S))) :
    transfer S t X * (1 + (t : ℂ) • continuation S t X) = 1 := by
  rw [QD.Lib.TransferSums.transfer_eq_factor S t X hN, continuation]
  have hAd := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have e : (1 - (t : ℂ) • (X * cplx S)) * (1 + (t : ℂ) • ((1 - (t : ℂ) • (X * cplx S))⁻¹ * X)) =
      1 + (t : ℂ) • (X * (1 - cplx S)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAd,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    module
  rw [Matrix.mul_assoc, e, Matrix.nonsing_inv_mul _ hBd]

/-- Solving `κ Tᵗ F T u = Tᵗ f` with a left inverse `R` of `F` and an invertible `T`: `κ T u = R f`. -/
lemma smul_mulVec_eq_of_leftInv {F R T : Matrix n n ℂ} {κ : ℂ} {u f : n → ℂ} (hRF : R * F = 1) (hT : IsUnit T)
    (hu : κ • ((Tᵀ * F * T) *ᵥ u) = Tᵀ *ᵥ f) : κ • (T *ᵥ u) = R *ᵥ f := by
  have hTt : IsUnit Tᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hT
  have h1 : κ • (F *ᵥ (T *ᵥ u)) = f := by
    have h := congrArg (fun w => (Tᵀ)⁻¹ *ᵥ w) hu
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTt, Matrix.one_mul, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec] at h
  have h := congrArg (fun w => R *ᵥ w) h1
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
  rwa [← Matrix.mul_assoc, hRF, Matrix.one_mul] at h

/-- **(17.14)** (proof of Proposition 17.1): if `κ𝒞'u = T'ᵗf` with `𝒞' = T'ᵗ𝓕'T'`, then `τ𝒴f = κT'u - f`. With `κ = r²τ`
this is
`r^{-2}𝒴f = T'u - (r²τ)^{-1}f`. -/
theorem tau_continuation_mulVec {S : Matrix n n ℝ} {t : ℝ} {X T : Matrix n n ℂ} {κ : ℂ} {u f : n → ℂ}
    (hN : IsUnit (1 + (t : ℂ) • (X * (1 - cplx S)))) (hA : IsUnit (1 - (t : ℂ) • (X * cplx S))) (hT : IsUnit T)
    (hu : κ • (comparisonC T (transfer S t X) *ᵥ u) = Tᵀ *ᵥ f) :
    (t : ℂ) • (continuation S t X *ᵥ f) = κ • (T *ᵥ u) - f := by
  have hFR := transfer_mul_one_add_continuation S t X hN hA
  have hRF : (1 + (t : ℂ) • continuation S t X) * transfer S t X = 1 := mul_eq_one_comm.1 hFR
  rw [smul_mulVec_eq_of_leftInv hRF hT hu, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

/-- **(17.14) for the transposes** (proof of Proposition 17.1, "Replacing `𝒞'` by its transpose"): if
`κ𝒞'ᵗu = T'ᵗf`, then
`τ𝒴ᵗf = κT'u - f`. -/
theorem tau_continuation_transpose_mulVec {S : Matrix n n ℝ} {t : ℝ} {X T : Matrix n n ℂ} {κ : ℂ} {u f : n → ℂ}
    (hN : IsUnit (1 + (t : ℂ) • (X * (1 - cplx S)))) (hA : IsUnit (1 - (t : ℂ) • (X * cplx S))) (hT : IsUnit T)
    (hu : κ • ((comparisonC T (transfer S t X))ᵀ *ᵥ u) = Tᵀ *ᵥ f) :
    (t : ℂ) • ((continuation S t X)ᵀ *ᵥ f) = κ • (T *ᵥ u) - f := by
  have hFR := transfer_mul_one_add_continuation S t X hN hA
  have hRF : (1 + (t : ℂ) • (continuation S t X)ᵀ) * (transfer S t X)ᵀ = 1 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← Matrix.transpose_add, ← Matrix.transpose_mul, hFR,
      Matrix.transpose_one]
  have hu' : κ • ((Tᵀ * (transfer S t X)ᵀ * T) *ᵥ u) = Tᵀ *ᵥ f := by
    rw [comparisonC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc] at hu
    exact hu
  rw [smul_mulVec_eq_of_leftInv hRF hT hu', Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

/-- **Step 4, opposite signs** (proof of Proposition 17.1): at time one the distance (5.28) contains `|Δ|‖X - 𝒴‖`.
-/
theorem norm_mul_sub_continuation_le_of_opp {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {sa : ℝ}
    {Δ vs : ℂ} {v va : Λ → ℂ} {X Xa : Matrix Λ Λ ℂ} {b : ℝ} (hb : 0 ≤ b) (h : M7.contErrorOpp S 𝒬 1 sa Δ vs v X va Xa ≤ ENNReal.ofReal b) :
    ‖Δ‖ * matOpNorm (X - continuation S (1 - sa) Xa) ≤ b := by
  unfold M7.contErrorOpp distOpp at h
  rw [sub_self, zero_add] at h
  have h2 : ENNReal.ofReal (‖Δ‖ * matOpNorm (X - continuation S (1 - sa) Xa)) ≤ ENNReal.ofReal b :=
    (le_add_right le_add_self).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h2

/-- **Step 4, equal signs** (proof of Proposition 17.1): at time one the distance for equal signs is
`η‖X - 𝒴‖`. -/
theorem mul_sub_continuation_le_of_same {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {sa η : ℝ} {X Xa : Matrix Λ Λ ℂ}
    {b : ℝ}
    (h : M7.contErrorSame S 1 sa η X Xa ≤ b) : η * matOpNorm (X - continuation S (1 - sa) Xa) ≤ b := by
  unfold M7.contErrorSame distSame at h
  rwa [sub_self, zero_add] at h

end QD.PResponse
