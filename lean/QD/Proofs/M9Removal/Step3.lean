module

public import QD.Proofs.M9Removal.Step12
public import QD.Lib.SiteTrace
public import QD.Lib.OrbSiteFacts

/-!
# Removing a correction: Step 3, the trial inverse and the fixed point (proof of Lemma 14.17)

For a trial trace `g̃ + w` with `‖w‖₂ ≤ r` the inverse `(A' - τ diag(Sw))⁻¹` is expanded from `G' = A'⁻¹`. Its weighted bound and
its distance to `G'` follow from `QD.Lib.M9RemovalWeighted`. The trace map `w ↦ siteTrace G(w) - g̃` has the derivative
`τ 𝒳(G(w₁), G(w₂)) S`, of norm at most `1/2`, and so has a fixed point in the ball.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalWeighted QD.Lib.M9RemovalShift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDiag_sub' (d₁ d₂ : Λ → ℂ) :
    (orbDiag d₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - orbDiag d₂ = orbDiag (d₁ - d₂) := by
  ext p q
  simp only [orbDiag, Matrix.sub_apply, Matrix.diagonal_apply, Pi.sub_apply]
  split_ifs <;> simp

lemma orbDiag_zero' : (orbDiag (0 : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  ext p q
  simp [orbDiag]

lemma siteTrace_sub' (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace (Z - Z') x = siteTrace Z x - siteTrace Z' x := by
  simp only [siteTrace, Matrix.sub_apply, sum_sub_distrib, mul_sub]

/-- The shifted argument at the trial trace `g̃ + w`. -/
lemma arg_add (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (gt w : Λ → ℂ) :
    shiftedArg H S s z (gt + w) =
      shiftedArg H S s z gt - orbDiag (fun u => ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ w) u) := by
  ext p q
  simp only [shiftedArg, orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.mulVec_add,
    Pi.add_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The row sums of the insertion: `∑ᵤ p_J(x,u) ‖τ (Sw)ᵤ‖ ≤ 8 C_pr q J τ r`. -/
lemma row_bound {Cpr q J : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) {S : Matrix Λ Λ ℝ}
    (hSn : ‖cplx S‖ ≤ 1) {τ r : ℝ} (hτ : 0 ≤ τ) {w : Λ → ℂ} (hw : nrm2 w ≤ r) (x : Λ) :
    ∑ u : Λ, profile Cpr q J x.1 u.1 * ‖((τ : ℝ) : ℂ) * (cplx S *ᵥ w) u‖ ≤ 8 * (Cpr * q * J) * τ * r := by
  simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun u : Λ => profile Cpr q J x.1 u.1)
    (fun u => ‖(cplx S *ᵥ w) u‖)
  have h1 : √(∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2) ≤ 8 * (Cpr * q * J) := by
    have h := QD.Lib.M9RemovalProfile.sum_profile_sq_le (Λ := Λ) hC hq hJ hL x.1
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h2 : √(∑ u : Λ, ‖(cplx S *ᵥ w) u‖ ^ 2) ≤ r :=
    (nrm2_mulVec_le _ _).trans ((mul_le_mul hSn hw (nrm2_nonneg _) zero_le_one).trans_eq (one_mul r))
  have e : ∑ u : Λ, profile Cpr q J x.1 u.1 * (τ * ‖(cplx S *ᵥ w) u‖) =
      τ * ∑ u : Λ, profile Cpr q J x.1 u.1 * ‖(cplx S *ᵥ w) u‖ := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  rw [e]
  have h3 : ∑ u : Λ, profile Cpr q J x.1 u.1 * ‖(cplx S *ᵥ w) u‖ ≤ 8 * (Cpr * q * J) * r :=
    cs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
  calc τ * ∑ u : Λ, profile Cpr q J x.1 u.1 * ‖(cplx S *ᵥ w) u‖ ≤ τ * (8 * (Cpr * q * J) * r) :=
        mul_le_mul_of_nonneg_left h3 hτ
    _ = 8 * (Cpr * q * J) * τ * r := by ring

/-- **Step 3**: the fixed point of the trial trace map in the ball of radius `r`. -/
theorem step3 {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gt : Λ → ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {Cpr q J Cp KG θ r : ℝ} (hs : 0 < 1 - s) (hSn : ‖cplx S‖ ≤ 1)
    (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J) (hCp : 0 ≤ Cp)
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr q J x u * profile Cpr q J u y ≤
      Cp * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y))
    (hA'u : IsUnit (shiftedArg H S s E gt)) (hKG0 : 0 ≤ KG)
    (hKG : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) KG (shiftedArg H S s E gt)⁻¹)
    (hr : 0 ≤ r) (h0 : nrm2 (fun x => siteTrace (shiftedArg H S s E gt)⁻¹ x - gt x) ≤ r / 2)
    (hθ : (1 - s) * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹‖ ≤ θ)
    (hρ : 2 * Cp * (8 * (Cpr * q * J) * (1 - s) * r) * KG ≤ 1 / 2)
    (hcontr : θ + (1 - s) * ((2 * (2 * Cp * (8 * (Cpr * q * J) * (1 - s) * r) * KG) * KG) * (2 * KG) +
      KG * (2 * (2 * Cp * (8 * (Cpr * q * J) * (1 - s) * r) * KG) * KG)) * (54 * (Cpr * q * J) ^ 2) ≤ 1 / 2) :
    ∃ w : Λ → ℂ, nrm2 w ≤ r ∧
      IsUnit (shiftedArg H S s E (gt + w)) ∧ (∀ x, (gt + w) x = siteTrace (shiftedArg H S s E (gt + w))⁻¹ x) ∧
      ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) (2 * KG) (shiftedArg H S s E (gt + w))⁻¹ ∧
      ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1)
        (2 * (2 * Cp * (8 * (Cpr * q * J) * (1 - s) * r) * KG) * KG)
        ((shiftedArg H S s E (gt + w))⁻¹ - (shiftedArg H S s E gt)⁻¹) ∧
      (1 - s) * ‖twoRes (shiftedArg H S s E (gt + w))⁻¹ (shiftedArg H S s E (gt + w))⁻¹‖ ≤ 1 / 2 ∧
      √(∑ x : Λ, ‖block ((shiftedArg H S s E (gt + w))⁻¹ - (shiftedArg H S s E gt)⁻¹) x x‖ ^ 2) ≤
        2 * KG ^ 2 * (54 * (Cpr * q * J) ^ 2) * ((1 - s) * r) ∧
      ‖shiftedArg H S s E gt - shiftedArg H S s E (gt + w)‖ ≤ (1 - s) * r := by
  set τ := 1 - s with hτdef
  set A' := shiftedArg H S s E gt with hA'
  set G' := A'⁻¹ with hG'
  set P : Λ → Λ → ℝ := fun u v => profile Cpr q J u.1 v.1 with hPdef
  set L := Cpr * q * J with hLdef
  set σ := 8 * L * τ * r with hσ
  set ρ := 2 * Cp * σ * KG with hρdef
  have hL0 : 0 < L := one_pos.trans_le hL
  have hP : ∀ x y, 0 < P x y := fun x y => QD.Lib.M9RemovalProfile.profile_pos hL0 _ _
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y => (hP x y).le
  have hprodΛ : ∀ x u y : Λ, P x u * P u y ≤ Cp * P x y * (P x u + P u y) := fun x u y => hprod x.1 u.1 y.1
  have hAG : A' * G' = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA'u)
  have hGA : G' * A' = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA'u)
  have hσ0 : 0 ≤ σ := by positivity
  have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp) hσ0) hKG0
  have hρ1 : ρ < 1 := by linarith
  set dfun : (Λ → ℂ) → Λ → ℂ := fun w u => ((τ : ℝ) : ℂ) * (cplx S *ᵥ w) u with hdfun
  have hA : ∀ w, shiftedArg H S s E (gt + w) = A' - orbDiag (dfun w) := fun w => arg_add H S s E gt w
  have hrow : ∀ w, nrm2 w ≤ r → ∀ x, ∑ u, P x u * ‖dfun w u‖ ≤ σ := fun w hw x =>
    row_bound hC hq hJ hL hSn hs.le hw x
  have hcol : ∀ w, nrm2 w ≤ r → ∀ y, ∑ u, P u y * ‖dfun w u‖ ≤ σ := fun w hw y => by
    have e : ∀ u, P u y = P y u := fun u => QD.Lib.M9RemovalProfile.profile_symm _ _
    simp_rw [e]
    exact hrow w hw y
  have hU : ∀ w, nrm2 w ≤ r → IsUnit (A' - orbDiag (dfun w)) := fun w hw =>
    isUnit_sub hAG hGA hP hprodΛ (hrow w hw) (hcol w hw) hKG0 hKG hρ1
  have hdiv : KG / (1 - ρ) ≤ 2 * KG := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB : ∀ w, nrm2 w ≤ r → ProfBound P (2 * KG) (A' - orbDiag (dfun w))⁻¹ := fun w hw =>
    (inv_bound hAG hGA hP hprodΛ (hrow w hw) (hcol w hw) hKG0 hKG hρ1).mono hdiv hP0
  have hBd : ∀ w, nrm2 w ≤ r → ProfBound P (2 * ρ * KG) ((A' - orbDiag (dfun w))⁻¹ - G') := fun w hw =>
    (inv_sub_bound hAG hGA hP hprodΛ (hrow w hw) (hcol w hw) hKG0 hKG hρ1).mono
      (by
        have := mul_le_mul_of_nonneg_left hdiv hρ0
        calc ρ * (KG / (1 - ρ)) ≤ ρ * (2 * KG) := this
          _ = 2 * ρ * KG := by ring) hP0
  have htw : ∀ w₁ w₂, nrm2 w₁ ≤ r → nrm2 w₂ ≤ r →
      τ * ‖twoRes (A' - orbDiag (dfun w₁))⁻¹ (A' - orbDiag (dfun w₂))⁻¹‖ ≤ 1 / 2 := by
    intro w₁ w₂ hw₁ hw₂
    have hc := norm_twoRes_close_le hC hq hJ hL (by positivity) hKG0 (by positivity) (hBd w₁ hw₁) (hBd w₂ hw₂)
      hKG (hB w₂ hw₂)
    have h1 : ‖twoRes (A' - orbDiag (dfun w₁))⁻¹ (A' - orbDiag (dfun w₂))⁻¹‖ ≤
        ‖twoRes G' G'‖ + (2 * ρ * KG * (2 * KG) + KG * (2 * ρ * KG)) * (54 * L ^ 2) := by
      have e : twoRes (A' - orbDiag (dfun w₁))⁻¹ (A' - orbDiag (dfun w₂))⁻¹ =
          (twoRes (A' - orbDiag (dfun w₁))⁻¹ (A' - orbDiag (dfun w₂))⁻¹ - twoRes G' G') + twoRes G' G' := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    calc τ * ‖twoRes (A' - orbDiag (dfun w₁))⁻¹ (A' - orbDiag (dfun w₂))⁻¹‖
        ≤ τ * (‖twoRes G' G'‖ + (2 * ρ * KG * (2 * KG) + KG * (2 * ρ * KG)) * (54 * L ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hs.le
      _ = τ * ‖twoRes G' G'‖ + τ * (2 * ρ * KG * (2 * KG) + KG * (2 * ρ * KG)) * (54 * L ^ 2) := by ring
      _ ≤ 1 / 2 := by linarith
  set Φ : (Λ → ℂ) → Λ → ℂ := fun w x => siteTrace (A' - orbDiag (dfun w))⁻¹ x - gt x with hΦ
  have hΦ0 : nrm2 (Φ 0) ≤ r / 2 := by
    have e : dfun 0 = 0 := by funext u; simp [hdfun]
    simp only [hΦ, e, orbDiag_zero', sub_zero]
    exact h0
  have hdsub : ∀ w₁ w₂, dfun w₁ - dfun w₂ = ((τ : ℝ) : ℂ) • (cplx S *ᵥ (w₁ - w₂)) := fun w₁ w₂ => by
    funext u
    simp only [hdfun, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub, smul_eq_mul]
    ring
  have hnd : ∀ v : Λ → ℂ, nrm2 (((τ : ℝ) : ℂ) • (cplx S *ᵥ v)) ≤ τ * nrm2 v := fun v => by
    rw [nrm2_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left ((nrm2_mulVec_le _ _).trans
      ((mul_le_mul_of_nonneg_right hSn (nrm2_nonneg _)).trans_eq (one_mul _))) hs.le
  have hc : ∀ w w', nrm2 w ≤ r → nrm2 w' ≤ r → nrm2 (Φ w - Φ w') ≤ nrm2 (w - w') / 2 := by
    intro w w' hw hw'
    have e : Φ w - Φ w' = twoRes (A' - orbDiag (dfun w))⁻¹ (A' - orbDiag (dfun w'))⁻¹ *ᵥ (dfun w - dfun w') := by
      funext x
      simp only [hΦ, Pi.sub_apply, sub_sub_sub_cancel_right]
      rw [← siteTrace_sub', inv_sub_inv (hU w hw) (hU w' hw'), orbDiag_sub', QD.Lib.siteTrace_mul_orbDiag_mul]
    rw [e, hdsub]
    refine (nrm2_mulVec_le _ _).trans ?_
    have h1 := htw w w' hw hw'
    calc ‖twoRes (A' - orbDiag (dfun w))⁻¹ (A' - orbDiag (dfun w'))⁻¹‖ *
          nrm2 (((τ : ℝ) : ℂ) • (cplx S *ᵥ (w - w')))
        ≤ ‖twoRes (A' - orbDiag (dfun w))⁻¹ (A' - orbDiag (dfun w'))⁻¹‖ * (τ * nrm2 (w - w')) :=
          mul_le_mul_of_nonneg_left (hnd _) (norm_nonneg _)
      _ = τ * ‖twoRes (A' - orbDiag (dfun w))⁻¹ (A' - orbDiag (dfun w'))⁻¹‖ * nrm2 (w - w') := by ring
      _ ≤ 1 / 2 * nrm2 (w - w') := mul_le_mul_of_nonneg_right h1 (nrm2_nonneg _)
      _ = nrm2 (w - w') / 2 := by ring
  obtain ⟨w, hw, hfix⟩ := exists_fixed_l2 Φ hr hΦ0 hc
  have hdw : nrm2 (dfun w) ≤ τ * r := by
    have : dfun w = ((τ : ℝ) : ℂ) • (cplx S *ᵥ w) := by funext u; simp [hdfun]
    rw [this]
    exact (hnd w).trans (mul_le_mul_of_nonneg_left hw hs.le)
  refine ⟨w, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA w]; exact hU w hw
  · intro x
    have h := congrFun hfix x
    simp only [hΦ] at h
    rw [hA w, Pi.add_apply, ← h]
    ring
  · rw [hA w]; exact hB w hw
  · rw [hA w]; exact hBd w hw
  · rw [hA w]; exact htw w w hw hw
  · rw [hA w]
    have e : (A' - orbDiag (dfun w))⁻¹ - G' = G' * orbDiag (dfun w) * (A' - orbDiag (dfun w))⁻¹ := by
      nth_rewrite 1 [inv_eq_add hGA (hU w hw)]; abel
    rw [e]
    set a : Λ → ℝ := fun x => ∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * ‖dfun w u‖ with ha
    have hb : ∀ x, ‖block (G' * orbDiag (dfun w) * (A' - orbDiag (dfun w))⁻¹) x x‖ ≤ 2 * KG ^ 2 * a x := by
      intro x
      rw [QD.Lib.BlockSum.block_mul_orbDiag_mul]
      refine (norm_sum_le _ _).trans ?_
      rw [ha, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [norm_smul]
      have h1 := hKG x u
      have h2 := hB w hw u x
      have hpx : profile Cpr q J u.1 x.1 = profile Cpr q J x.1 u.1 := QD.Lib.M9RemovalProfile.profile_symm _ _
      simp only [hPdef, hpx] at h1 h2
      calc ‖dfun w u‖ * ‖block G' x u * block (A' - orbDiag (dfun w))⁻¹ u x‖
          ≤ ‖dfun w u‖ * (KG * profile Cpr q J x.1 u.1 * (2 * KG * profile Cpr q J x.1 u.1)) :=
            mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
              (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hKG0 (hP0 x u)))) (norm_nonneg _)
        _ = 2 * KG ^ 2 * (profile Cpr q J x.1 u.1 ^ 2 * ‖dfun w u‖) := by ring
    have ha0 : ∀ x, 0 ≤ a x := fun x => sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hS := sum_sq_profile_sq_le hC hq hJ hL (fun u => ‖dfun w u‖)
    have hd2 : ∑ u : Λ, ‖dfun w u‖ ^ 2 ≤ (τ * r) ^ 2 := by
      have h := pow_le_pow_left₀ (nrm2_nonneg _) hdw 2
      rwa [nrm2, Real.sq_sqrt (sum_nonneg fun u _ => sq_nonneg _)] at h
    rw [Real.sqrt_le_left (by positivity)]
    calc ∑ x : Λ, ‖block (G' * orbDiag (dfun w) * (A' - orbDiag (dfun w))⁻¹) x x‖ ^ 2
        ≤ ∑ x : Λ, (2 * KG ^ 2) ^ 2 * a x ^ 2 := sum_le_sum fun x _ => by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      _ = (2 * KG ^ 2) ^ 2 * ∑ x : Λ, a x ^ 2 := by rw [mul_sum]
      _ ≤ (2 * KG ^ 2) ^ 2 * ((54 * L ^ 2) ^ 2 * (τ * r) ^ 2) :=
          mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hd2 (sq_nonneg _))) (sq_nonneg _)
      _ = (2 * KG ^ 2 * (54 * L ^ 2) * (τ * r)) ^ 2 := by ring
  · rw [hA w, sub_sub_cancel]
    refine QD.Lib.OrbSiteFacts.norm_orbDiag_le (by positivity) fun u => (?_ : ‖dfun w u‖ ≤ τ * r)
    refine le_trans ?_ hdw
    rw [nrm2]
    exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun v => ‖dfun w v‖ ^ 2) (fun v _ => sq_nonneg _) (mem_univ u))

end QD.M9Removal
