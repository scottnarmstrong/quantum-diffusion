module

public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Proofs.M9Change.Blocks
public import QD.Proofs.M9Change.Large
public import QD.Statements.M9.Endnorm
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.MomentKernel
public import QD.Lib.ProfileBounds
public import QD.Lib.WalkKernelReal
public import QD.Lib.WalkKernelSame

/-!
# Lemma 14.19: the bounds of Proposition 12.1 at the old parameter

proof of Lemma 14.19: "Lemma 14.2 applies at the old parameter, since the repeated matrix has
`‖τX⁺⁺S‖ ≤ 1/2`. … the bounds required by Proposition 12.1 still hold, since they are strict here".
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma solves_of_branch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S s z g) : SolvesShifted H S s z g := by
  rcases h with h | ⟨h0, h⟩
  · exact h.2.1
  · have e : (z.re : ℂ) = z := Complex.ext rfl (by rw [Complex.ofReal_im, h0])
    rw [← e]
    exact h.2.1

/-- `‖τX⁺⁺S‖ ≤ 1/2` from the distance to the same-sign reference. -/
lemma norm_tau_le_half {X K S : Matrix Λ Λ ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hS : ‖S‖ ≤ 1) (hX : τ * ‖X - K‖ ≤ 1 / 4)
    (hK : τ * ‖K‖ ≤ 1 / 4) : ‖((τ : ℝ) : ℂ) • (X * S)‖ ≤ 1 / 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  have h1 : ‖X * S‖ ≤ ‖K‖ + ‖X - K‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans (norm_le_insert' _ _))
  have h2 := mul_le_mul_of_nonneg_left h1 hτ
  linarith

/-- The same-sign reference is bounded on the bulk. -/
lemma norm_sameRef_le {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 ≤ z.im) (him1 : z.im ≤ 1)
    {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    ‖walkKernel (walkMatrix c Λ) s (mscAt z) (mscAt z)‖ ≤ 256 / (4 - A ^ 2) := by
  rw [mscAt_def]
  split_ifs with h
  · refine (QD.Lib.WalkKernelReal.norm_walkKernel_real_le hre hA hc hdeg (by linarith) hs1).trans ?_
    have h4 : 0 < 4 - A ^ 2 := by
      have := abs_le.1 (show |A| ≤ A from (abs_of_nonneg ((abs_nonneg _).trans hre)).le)
      nlinarith [(abs_nonneg _).trans hre]
    exact div_le_div_of_nonneg_right (by norm_num) h4.le
  · exact QD.Lib.WalkKernelSame.norm_walkKernel_same_le hA hre (him.lt_of_ne' h) him1 hc hdeg hs hs1

/-- **The old parameter** satisfies the hypotheses of Proposition 12.1, strictly. -/
lemma old_conditions (hend : QD.Endnorm.Stmt) {C : Consts} {J Cpr q : ℝ} (hL : Large C J)
    (hEb : C.Eb < 2) (hC₁ : 0 < C.C₁) (hCpr : 0 ≤ Cpr) (hq : 0 ≤ q) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n n' : ℕ} [Nonempty Λ] (hcube : IsCubeOfSide Λ n') (hn' : n' ≤ n) (hn : (n : ℝ) ≤ J ^ (C.B ^ 3))
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} {g : Λ → ℂ}
    (hre : |z.re| ≤ C.Eb) (him : 0 ≤ z.im) (him1 : z.im ≤ 1)
    (hbr : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z g) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : G = shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)
    (hblock : ∀ x y : Λ, ‖block G x y‖ ≤ C.C₁ * J ^ C.γ₁ * profile Cpr q J x.1 y.1)
    (hpsd : ∀ x : Λ, (matImPart (block G x x) - (((C.C₁ * J ^ C.γ₁)⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hX : tauOf J * ‖twoRes G G - walkKernel (walkMatrix c Λ) (timeOf J) (mscAt z) (mscAt z)‖ ≤ 1 / 4) :
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) ∧
      (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) ∧
      (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) ∧
      normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) G) < J ^ (0.001 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hL.h16
  have hc0' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set R : ℝ := C.C₁ * J ^ C.γ₁ with hR
  have hR0 : 0 < R := mul_pos hC₁ (Real.rpow_pos_of_pos hJ0 _)
  have hRlt : R < J ^ (0.001 : ℝ) := hL.crude
  have hGR : ∀ x y : Λ, ‖block G x y‖ ≤ R := fun x y =>
    (hblock x y).trans (mul_le_of_le_one_right hR0.le
      (QD.Lib.ProfileBounds.profile_le_one hCpr hq hJ0.le _ _))
  have hτ : 0 ≤ tauOf J := Real.rpow_nonneg hJ0.le _
  have hτs : 1 - timeOf J = tauOf J := by
    unfold timeOf tauOf
    ring
  have hτ2 : tauOf J ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ J by linarith [hL.h16]) (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith [hL.h16])
  have hs : 1 / 2 ≤ timeOf J := by linarith
  have hs1 : timeOf J ≤ 1 := by linarith
  have hK : tauOf J * ‖walkKernel (walkMatrix c Λ) (timeOf J) (mscAt z) (mscAt z)‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (norm_sameRef_le hEb hre him him1 hc0' hdeg hs hs1) hτ).trans hL.ref
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc0' hdeg
  have hY := norm_tau_le_half hτ hS hX hK
  have hsol := solves_of_branch hbr
  have hg : ∀ x, g x = siteTrace G x := fun x => by rw [hG]; exact hsol.2 x
  have hgR : ∀ x y, (g x).im ≤ R ^ 2 * (g y).im := by
    intro x y
    have h1 : (g x).im ≤ R := by
      rw [hg]
      exact (Complex.im_le_norm _).trans ((QD.Lib.BranchRegularity.norm_siteTrace_le hM G x).trans (hGR x x))
    have h2 : R⁻¹ ≤ (g y).im := by
      rw [hg]
      exact le_im_siteTrace hM G y (hpsd y)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg R)
    have e : R ^ 2 * R⁻¹ = R := by
      field_simp
    linarith
  have hbranch : (0 < z.im ∧ IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨z.re, z.im⟩ g) ∨
      (z.im = 0 ∧ IsPositiveBranch H (walkMatrix c Λ) (timeOf J) z.re g) := by
    rcases hbr with h | h
    · exact Or.inl ⟨h.1, h⟩
    · exact Or.inr h
  have h := hend.1 cstar hc0 hc1 n' Λ hcube c hc hdeg M hM H hH (timeOf J) (by linarith) hs1 z.re z.im him g
    hbranch
  simp only [Complex.eta] at h
  rw [← hG, hτs] at h
  obtain ⟨hU, hinv⟩ := h hY
  have hnorm : normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ)))⁻¹ < J ^ (0.001 : ℝ) :=
    (hinv (R ^ 2) hgR).trans_lt (hL.endnorm n' (le_trans (by exact_mod_cast hn') hn))
  refine ⟨hU, fun x y => (hGR x y).trans_lt hRlt, fun x => ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ hRlt
    have h1 := norm_inv_matImPart_le (inv_pos.2 hR0) (block G x x) (hpsd x)
    rwa [inv_inv] at h1
  · unfold traceSolve
    rw [hτs]
    exact hnorm

end QD.M9Change
