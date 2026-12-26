module

public import QD.Statements.M9.Endnorm
public import QD.Lib.SiteFacts
public import QD.Lib.RefInverse

/-!
# The event at the energy `E`: the repeated inverse bound and the factor bounds

proof of Lemma 14.20, §14.15. "The repeated inverse bound follows from the first assertion of Lemma 14.2":
the same-sign comparison of (G1) gives `‖τX⁺⁺S‖ ≤ 1/2`, the crude bounds give `Im g_x ≤ J^{ν₀} Im g_y`. The factors of
(14.11) at `E`: the repeated half from the same-sign comparison (`QD.Lib.RealFactors.repeated_bounds`), the transfer
half by perturbing the reference inverse with `τ‖X⁺ - K⁺‖ ≤ ε`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9EventClaim

open QD.Lib.RefInverse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The transfer factor bounds at `E`** with the constant `6`. -/
lemma transfer_at_E {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E s ε : ℝ} (hE : E ^ 2 ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s < 1) {T Xp : Matrix Λ Λ ℂ} (hT : ‖T - 1‖ ≤ 1)
    (hfac : IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xp * (1 - cplx (walkMatrix c Λ)))))
    (hK : (1 - s) * ‖Xp - walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε)
    (hε : ε ≤ 1 / 12) : TransferFactorBounds (walkMatrix c Λ) (1 - s) 6 T Xp := by
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  set S := walkMatrix c Λ with hSdef
  set τ : ℝ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  set Kp := walkKernel S s (mscBoundary E) (conj (mscBoundary E)) with hKp
  have hKe : Kp = ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹ := by rw [hKp, walkKernel, walkLambda_opp hE]
  obtain ⟨Bi, hBi, hBn⟩ := ref_inverse hS hs0 hs1
  rw [← hτdef, ← hKe] at hBi
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := Λ)
    linarith
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have he : ‖(1 + (τ : ℂ) • (Kp * (1 - cplx S))) - (1 + (τ : ℂ) • (Xp * (1 - cplx S)))‖ ≤ 2 * ε := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, norm_smul, hτn]
    calc τ * ‖(Kp - Xp) * (1 - cplx S)‖ ≤ τ * (‖Kp - Xp‖ * 2) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1S (norm_nonneg _))) hτ.le
      _ = 2 * (τ * ‖Xp - Kp‖) := by rw [norm_sub_rev]; ring
      _ ≤ 2 * ε := by linarith
  have hinv := QD.Lib.RealFactors.norm_inv_le_of_near hfac hBi hBn he (by linarith)
  have hKn := QD.Lib.RealFactors.norm_kernel_opp (Λ := Λ) hc hdeg hE hs0 hs1
  rw [← hSdef, ← hKp] at hKn
  refine ⟨?_, ?_, hfac, ?_⟩
  · change ‖T‖ ≤ 6
    have h2 := norm_le_norm_add_norm_sub' T 1
    have := QD.Lib.Approx.norm_one_le (n := Λ)
    linarith
  · change ‖(τ : ℂ) • Xp‖ ≤ 6
    rw [norm_smul, hτn]
    have h1 : ‖Xp‖ ≤ ‖Kp‖ + ‖Xp - Kp‖ := norm_le_norm_add_norm_sub' _ _
    have h2 : τ * ‖Kp‖ ≤ 1 := (mul_le_mul_of_nonneg_left hKn hτ.le).trans (mul_inv_cancel₀ hτ.ne').le
    have h3 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add] at h3
    linarith
  · change ‖(1 + (τ : ℂ) • (Xp * (1 - cplx S)))⁻¹‖ ≤ 6
    linarith

/-- The imaginary parts of the traces lie between `R⁻¹` and `R` under the crude bounds. -/
lemma im_trace_bounds (hM : 0 < M) {Cpr q J R : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hcr : CrudeBoundsCore Cpr q J R H G) (hg : ∀ x, g x = siteTrace G x) (x : Λ) :
    R⁻¹ ≤ (g x).im ∧ (g x).im ≤ R := by
  rw [hg x]
  exact QD.Lib.SiteFacts.im_siteTrace_bounds hM (block G x x) (hcr.2.1 x).1 (hcr.2.1 x).2

/-- **The repeated inverse bound** (Lemma 14.2, first assertion) **and the repeated factor bounds at `E`**. -/
lemma repeated_at_E (hEN : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {Cpr q E A J R μ : ℝ} (hE : |E| ≤ A)
    (hA : A < 2) (hJ : 1 ≤ J) {g : Λ → ℂ} (hpb : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (hcr : CrudeBoundsCore Cpr q J R H (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) (hR : 0 < R)
    (hpp : tauOf J * ‖twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤ μ)
    (hμ : tauOf J * (8 / (4 - A ^ 2)) + μ ≤ 1 / 2) (hμ16 : μ * (16 / (4 - A ^ 2)) ≤ 1 / 2)
    (hX3 : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ)) :
    let S := walkMatrix c Λ
    let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S))⁻¹ < J ^ (0.001 : ℝ) ∧
      RepeatedFactorBounds S (tauOf J) (1 + 40 / (4 - A ^ 2)) (twoRes G G) := by
  intro S G
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc' hdeg
  obtain ⟨-, -, hE4⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos (by linarith) _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hs0 : 0 ≤ timeOf J := by
    have : timeOf J = 1 - tauOf J := rfl
    linarith
  have hs1 : timeOf J < 1 := by linarith
  set Xpp := twoRes G G with hXpp
  set Kpp := walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E) with hKpp
  have hτn : ‖((tauOf J : ℝ) : ℂ)‖ = tauOf J := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  -- `‖τX⁺⁺‖ ≤ 1/2`
  have hKn : ‖Kpp‖ ≤ 8 / (4 - A ^ 2) :=
    QD.Lib.WalkKernelReal.norm_walkKernel_real_le hE hA hc' hdeg hs0 hs1.le
  have hτX : ‖((tauOf J : ℝ) : ℂ) • Xpp‖ ≤ 1 / 2 := by
    rw [norm_smul, hτn]
    have h1 : ‖Xpp‖ ≤ ‖Kpp‖ + ‖Xpp - Kpp‖ := norm_le_norm_add_norm_sub' _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hτ0.le
    have h3 := mul_le_mul_of_nonneg_left hKn hτ0.le
    rw [mul_add] at h2
    linarith
  have hY : ‖((1 - timeOf J : ℝ) : ℂ) • (Xpp * cplx S)‖ ≤ 1 / 2 := by
    rw [hst, ← Matrix.smul_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul hτX hS (norm_nonneg _) (by norm_num)).trans (by norm_num))
  -- Lemma 14.2
  have hEN1 := hEN.1 cstar hc0 hc12 n Λ hcube c hc hdeg M hM H hH (timeOf J) hs0 hs1.le E 0 le_rfl g
    (Or.inr ⟨rfl, hpb⟩)
  obtain ⟨hu, hinf⟩ := hEN1 hY
  have hϱ : ∀ x y, (g x).im ≤ R ^ 2 * (g y).im := by
    intro x y
    obtain ⟨-, hx⟩ := im_trace_bounds hM hcr hpb.2.1.2 x
    obtain ⟨hy, -⟩ := im_trace_bounds hM hcr hpb.2.1.2 y
    calc (g x).im ≤ R := hx
      _ = R ^ 2 * R⁻¹ := by field_simp
      _ ≤ R ^ 2 * (g y).im := mul_le_mul_of_nonneg_left hy (sq_nonneg R)
  have hinf' := hinf (R ^ 2) hϱ
  rw [hst] at hu hinf'
  refine ⟨hu, lt_of_le_of_lt hinf' hX3, ?_⟩
  -- the repeated factor bounds
  have hpp' : (1 - timeOf J) * ‖Xpp - Kpp‖ ≤ μ := by rw [hst]; exact hpp
  have hbru : IsUnit (1 - ((1 - timeOf J : ℝ) : ℂ) • (Xpp * cplx S)) := by rw [hst]; exact hu
  have hrep := QD.Lib.RealFactors.repeated_bounds hc' hdeg hE hA hs0 hs1 hpp' hbru hμ16
  rw [hst] at hrep
  have hμ1 : μ ≤ 1 := by
    have : 0 ≤ tauOf J * (8 / (4 - A ^ 2)) := by positivity
    linarith
  have h8 : 0 ≤ 8 / (4 - A ^ 2) := by positivity
  refine ⟨?_, hu, ?_⟩
  · change ‖((tauOf J : ℝ) : ℂ) • Xpp‖ ≤ _
    have h40 : 8 / (4 - A ^ 2) ≤ 40 / (4 - A ^ 2) := div_le_div_of_nonneg_right (by norm_num) h4A.le
    linarith [hrep.1]
  · change ‖(1 - ((tauOf J : ℝ) : ℂ) • (Xpp * cplx S))⁻¹‖ ≤ _
    have h40 : 32 / (4 - A ^ 2) ≤ 40 / (4 - A ^ 2) := div_le_div_of_nonneg_right (by norm_num) h4A.le
    linarith [hrep.2]

end QD.M9EventClaim
