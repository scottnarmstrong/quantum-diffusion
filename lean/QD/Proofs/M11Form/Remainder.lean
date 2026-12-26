module

public import QD.Proofs.M11Form.Kernel
public import QD.Proofs.M11Form.Forms
public import QD.Lib.RealFactors
public import QD.Defs.M11.Cube

/-!
# Lemma 16.5, (16.11) and the commutators of the remainder (proof of Lemma 16.5)

`‖(Id + τX⁺(Id - S))⁻¹‖ ≤ 2` by a perturbation of the walk, and the product rule bounds the commutators of
`𝓡 = 𝒞_s - ℰ_τ` through order `200`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

open QD.Lib.Smooth

namespace QD.M11Form

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ}

/-- The commutators of the walk, "by its range and its row and column sums" (proof of Lemma 16.5).
-/
lemma dbd_walk (hS : IsWalk S) {J : ℝ} (hJ : 1 ≤ J) (i : Fin 3) : DBd (coordW J i) (cplx S) 1 := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  refine dbd_of_weighted _ _ (fun _ => 1) S zero_le_one hS.nonneg (fun x y => ?_) (fun x y h => ?_)
    (fun x => (hS.row x).le) fun y => ?_
  · rw [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hS.nonneg x y), one_mul]
  · refine norm_coordW_sub_le_one hJ0 i (le_trans ?_ hJ)
    exact_mod_cast hS.supDist_le x y h
  · simp only [one_pow, one_mul]
    simp_rw [hS.symm _ y]
    exact (hS.row y).le

/-- "(16.11)": `Id + τX(Id - S)` has an inverse of norm at most `2` when `τ(X - K⁺)` is small. -/
lemma norm_inv_le_two (hS : IsWalk S) (hL : (1 - cplx S).PosSemidef) (hSn : ‖cplx S‖ ≤ 1) {J : ℝ} (hJ : 1 ≤ J)
    {m : ℂ} (hm : walkLambda m (conj m) = 1)
    (hu : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (timeOf J : ℂ) • cplx S)) (X : Matrix Λ Λ ℂ)
    (hX : ‖(tauOf J : ℂ) • (X - walkKernel S (timeOf J) m (conj m))‖ ≤ 1 / 4)
    (hN : IsUnit (1 + (tauOf J : ℂ) • (X * (1 - cplx S)))) :
    ‖(1 + (tauOf J : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 2 := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  set τ := tauOf J with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hs : timeOf J = 1 - τ := rfl
  set K := walkKernel S (timeOf J) m (conj m) with hK
  set P := 1 - (timeOf J : ℂ) • cplx S with hP
  rw [hm, one_smul] at hu
  have hKP : K * P = 1 := by
    rw [hK, walkKernel, hm, one_smul]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  set Q := 1 - cplx S + (((0 : ℝ) + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) with hQ
  have hQu : IsUnit Q := by
    rw [hQ, zero_add]
    exact (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 hτ0).1
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQu)
  have hPQ : P = (τ : ℂ) ^ 2 • 1 + (1 - (τ : ℂ)) • Q := by
    rw [hP, hQ, hs, zero_add, Complex.ofReal_sub, Complex.ofReal_one]
    module
  have hPQτ : P = Q - (τ : ℂ) • (1 - cplx S) := by
    rw [hP, hQ, hs, zero_add, Complex.ofReal_sub, Complex.ofReal_one]
    module
  have hB : 1 + (τ : ℂ) • (K * (1 - cplx S)) = K * Q := by
    have e : Q = P + (τ : ℂ) • (1 - cplx S) := by
      rw [hPQτ]
      abel
    rw [e, Matrix.mul_add, hKP, Matrix.mul_smul]
  clear_value P Q
  have hcomm : Commute Q P := by
    rw [hPQ]
    exact ((Commute.one_right Q).smul_right _).add_right ((Commute.refl Q).smul_right _)
  have hBi : 1 - (τ : ℂ) • energyForm S τ 0 = P * Q⁻¹ := by
    have e : energyForm S τ 0 = (1 - cplx S) * Q⁻¹ := by
      rw [energyForm, hQ, Complex.ofReal_zero, zero_smul, add_zero]
    rw [e, hPQτ, Matrix.sub_mul Q, hQQ, Matrix.smul_mul]
  have hone : (1 - (τ : ℂ) • energyForm S τ 0) * (1 + (τ : ℂ) • (K * (1 - cplx S))) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [hBi, hB, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hcomm.eq, Matrix.mul_assoc P, hQQ, Matrix.mul_one, hKP]
  have hn : ‖1 - (τ : ℂ) • energyForm S τ 0‖ ≤ 1 := by
    rw [hτ, energyForm_eq_phi hS hJ0]
    exact norm_one_sub_smul_phi_le hS J hτ0.le hτ1
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_one_matrix_le (n := Λ)
    linarith
  have hdiff : ‖(1 + (τ : ℂ) • (K * (1 - cplx S))) - (1 + (τ : ℂ) • (X * (1 - cplx S)))‖ ≤ 1 / 2 := by
    have e : (1 + (τ : ℂ) • (K * (1 - cplx S))) - (1 + (τ : ℂ) • (X * (1 - cplx S))) =
        -(((τ : ℂ) • (X - K)) * (1 - cplx S)) := by
      rw [Matrix.smul_mul, Matrix.sub_mul]
      module
    rw [e, norm_neg]
    refine (norm_mul_le _ _).trans ((mul_le_mul hX h1S (norm_nonneg _) (by norm_num)).trans_eq ?_)
    norm_num
  have h := QD.Lib.RealFactors.norm_inv_le_of_near hN hone hn hdiff (by norm_num)
  rwa [mul_one] at h

/-- The bound of the commutators of `𝓡`, from those of `τX` (by `βX`) and of `ℰ_τ` (by `βE`). -/
noncomputable def remBound (βX βE : ℝ) : ℝ :=
  2 ^ 200 * (2 ^ 200 * (2 * (1 + 2 ^ 200 * (invBound (1 + 2 ^ 200 * (βX * (1 + 1))) 2 * βX))) * 2) + βE

/-- The product rule and (16.11) give the bounds through order `200` for `𝓡` (proof of Lemma 16.5). -/
lemma dbd_remainder {a : Λ → ℂ} {T Φ X : Matrix Λ Λ ℂ} {τ βX βE : ℝ} (hT : DBd a T 2) (hSd : DBd a (cplx S) 1)
    (hX : DBd a ((τ : ℂ) • X) βX) (hΦ : DBd a Φ βE) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hinv : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 2) :
    DBd a (symPart (comparisonC T (transfer S τ X)) - Φ) (remBound βX βE) := by
  have hL : DBd a (1 - cplx S) (1 + 1) := (dbd_one a).sub hSd
  have hNd : DBd a (1 + (τ : ℂ) • (X * (1 - cplx S))) (1 + 2 ^ 200 * (βX * (1 + 1))) := by
    have h := (dbd_one a).add (hX.mul hL)
    rwa [Matrix.smul_mul] at h
  have hFd : DBd a (transfer S τ X) (1 + 2 ^ 200 * (invBound (1 + 2 ^ 200 * (βX * (1 + 1))) 2 * βX)) :=
    (dbd_one a).sub ((hNd.inv hN hinv).mul hX)
  have hC := (hT.transpose.mul hFd).mul hT
  have h := ((hC.add hC.transpose).smul (1 / 2 : ℂ)).sub hΦ
  refine h.mono (le_of_eq ?_)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2, remBound]
  ring

end QD.M11Form
