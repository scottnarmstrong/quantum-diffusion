module

public import QD.Proofs.Column.Force
public import QD.Proofs.Column.Phi
public import QD.Proofs.Column.Splits

/-!
# Lemma 8.19: the forcing of the column test

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The forcing of the column test** (proof of Lemma 8.19): Step 1 and Minkowski over the splits, the mixed splits being given
by
Steps 2 and 3 at the base order and by the small coefficients above it. -/
lemma sum_forcing_colT_le (S : Matrix Λ Λ ℝ) (hSnn : ∀ x y, 0 ≤ S x y) (g₀ : Λ → ℂ)
    (hW0 : ∀ x, 0 ≤ M4.weightField S g₀ x) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Wm Nf : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hNf : ∀ ι, Nf ι = -(G * Wm ι * G))
    {γ : ℕ → ℝ} (hγpos : ∀ j, 0 < γ j) (hγ0 : γ 0 = 1) {CB : ℝ} (hCB : 0 < CB)
    (hbrk : ∀ (j : Fin 3 → ℕ) (u₃ f : Λ × Fin M → ℂ), ∑ ι, ‖f ⬝ᵥ (orbDisplaceNorm γ j (Wm ι) *ᵥ u₃)‖ ^ 2 ≤
      CB * (γ (multiIndexAbs j) ^ 2)⁻¹ / M * ∑ i, (S *ᵥ fun x => nsq x u₃) i.1 * ‖f i‖ ^ 2)
    (x₀ : Λ) (ψ : Fin M → ℂ) (k : Fin 3 → ℕ) {h ht U R Cw Kq Cc L : ℝ} {q qstar : ℕ}
    (hγh : ∀ j, 1 ≤ j → h ≤ γ j) (hh0 : 0 < h) (hht0 : 0 < ht) (hU0 : 0 < U) (hR0 : 0 < R) (hCw : 1 ≤ Cw)
    (hkq : q ≤ multiIndexAbs k) (w : (Fin 3 → ℕ) → ℝ)
    (hPsi : ∀ k₁ k₂ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ ≤ multiIndexAbs k → multiIndexAbs k₃ ≤ multiIndexAbs k →
      M4.psiTerm S g₀ G x₀ ψ γ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * w k₁ * w k₃ * U ∧
      M4.psiTerm S g₀ G x₀ ψ γ k₁ k₂ k₃ ≤ (γ (multiIndexAbs k₂) ^ 2)⁻¹ * (6 * R ^ 2 * h ^ 2) * w k₃ * U)
    (hwle : ∀ j, 0 ≤ w j ∧ w j ≤ 24 * (1 + Cw) * ht ^ 2)
    (hwtop : ∀ j : Fin 3 → ℕ, q ≤ multiIndexAbs j → w j ≤ 24 * (1 + Cw) * h ^ 2)
    (htot : ∑ t ∈ splitIdx k, splitWt γ k t ≤ Kq) (hKR : 12 * (1 + Cw) * Kq * R ≤ h)
    (cont : Bool)
    (hcont : cont = true → ht = h ∧ multiIndexAbs k = q ∧ ∑ t ∈ splitIdx k, splitWt γ k t = 3 ^ q ∧
      ∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = q → 1 ≤ multiIndexAbs k₁ → 1 ≤ multiIndexAbs k₃ →
        M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ ≤ h ^ 4 * U / 9 ^ q)
    (hbase : cont = false → multiIndexAbs k = qstar → multiIndexAbs k = q ∧
      ∑ t ∈ splitIdx k, splitWt γ k t = 3 ^ q ∧
      ∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = q → 1 ≤ multiIndexAbs k₁ → 1 ≤ multiIndexAbs k₃ →
        M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ ≤ ht ^ 2 * h ^ 2 * U / 9 ^ q)
    (hhigh : cont = false → multiIndexAbs k ≠ qstar →
      ∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t) ≤ Cc * L ^ (-10 : ℤ))
    (hL1 : 1 ≤ L) (hRL : R ≤ √L) (hCcL : 12 * (1 + Cw) * Cc ≤ √L) :
    ∑ ι, ‖colT (M4.weightField S g₀) γ k (embed x₀ ψ) (Matrix.of.symm (Nf ι))‖ ^ 2 ≤
      2500 * CB * (1 + Cw) ^ 2 * ht ^ 2 * (h ^ 2 * U) := by
  have hL0 : 0 < L := one_pos.trans_le hL1
  set P : ℝ := √U with hP
  have hP0 : 0 < P := Real.sqrt_pos.2 hU0
  have hP2 : P ^ 2 = U := Real.sq_sqrt hU0.le
  have hCw1 : 0 < 1 + Cw := by linarith
  have hmixsum : 0 ≤ ∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t) ∧
      ∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t) ≤
        ∑ t ∈ splitIdx k, splitWt γ k t := by
    refine ⟨Finset.sum_nonneg fun t _ => ?_, Finset.sum_le_sum fun t _ => ?_⟩
    · split_ifs
      · exact le_rfl
      · exact splitCoeff_nonneg hγpos _ _ _
    · split_ifs
      · exact splitCoeff_nonneg hγpos _ _ _
      · exact le_rfl
  have hmix : ∃ mixed : ℝ, 0 < mixed ∧
      (∀ k₁ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ + multiIndexAbs k₃ = multiIndexAbs k → 1 ≤ multiIndexAbs k₁ →
        1 ≤ multiIndexAbs k₃ → M4.psiTerm S g₀ G x₀ ψ γ k₁ 0 k₃ ≤ mixed ^ 2) ∧
      (∑ t ∈ splitIdx k, (if t.1 = k ∨ t.2 = k ∨ k - t.1 - t.2 = k then 0 else splitWt γ k t)) * mixed ≤
        ht * h * P := by
    have h3q : (0 : ℝ) < 3 ^ q := by positivity
    have h9q : ((3 : ℝ) ^ q) ^ 2 = 9 ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    cases hct : cont
    · by_cases h0 : multiIndexAbs k = qstar
      · obtain ⟨e2, hsum, hb⟩ := hbase hct h0
        refine ⟨ht * h * P / 3 ^ q, by positivity, fun k₁ k₃ hk13 hk1 hk3 => ?_, ?_⟩
        · refine (hb k₁ k₃ (by omega) hk1 hk3).trans_eq ?_
          rw [div_pow, h9q, ← hP2]
          ring
        · refine (mul_le_mul_of_nonneg_right (hmixsum.2.trans_eq hsum) (by positivity)).trans_eq ?_
          rw [mul_div_cancel₀ _ h3q.ne']
      · refine ⟨12 * (1 + Cw) * R * h * ht * P, by positivity, fun k₁ k₃ hk13 _ _ => ?_, ?_⟩
        · have h8 := (hPsi k₁ 0 k₃ (by omega) (by omega)).2
          have hγ0' : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by
            simp [multiIndexAbs, hγ0]
          rw [hγ0', one_mul] at h8
          refine h8.trans ?_
          have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwle k₃).2
            (show 0 ≤ 6 * R ^ 2 * h ^ 2 by positivity)) hU0.le
          refine h9.trans ?_
          have h10 : (1 + Cw) * (R * h * ht * P) ^ 2 ≤ (1 + Cw) ^ 2 * (R * h * ht * P) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (sq_nonneg _)
          rw [← hP2]
          have h11 : 0 ≤ (1 + Cw) * (R * h * ht * P) ^ 2 := mul_nonneg hCw1.le (sq_nonneg _)
          linarith only [h10, h11]
        · refine (mul_le_mul_of_nonneg_right (hhigh hct h0) (by positivity)).trans ?_
          have h10 : 12 * (1 + Cw) * Cc * R * L ^ (-10 : ℤ) ≤ 1 := by
            have h16 := mul_le_mul hCcL hRL hR0.le (Real.sqrt_nonneg _)
            rw [Real.mul_self_sqrt hL0.le] at h16
            have h17 : L ≤ L ^ 10 := le_self_pow₀ hL1 (by norm_num)
            rw [zpow_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
            exact h16.trans (le_trans h17 (le_of_eq (by norm_cast)))
          have h18 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ ht * h * P by positivity)
          refine le_of_eq_of_le (by ring) (h18.trans_eq (one_mul _))
    · obtain ⟨hht', -, hsum, hb⟩ := hcont hct
      refine ⟨h ^ 2 * P / 3 ^ q, by positivity, fun k₁ k₃ hk13 hk1 hk3 => ?_, ?_⟩
      · refine (hb k₁ k₃ (by have := (hcont hct).2.1; omega) hk1 hk3).trans_eq ?_
        rw [div_pow, h9q, ← hP2]
        ring
      · refine (mul_le_mul_of_nonneg_right (hmixsum.2.trans_eq hsum) (by positivity)).trans_eq ?_
        rw [mul_div_cancel₀ _ h3q.ne', hht']
        ring
  obtain ⟨mixed, hmixed, hmixb, hmixs⟩ := hmix
  obtain ⟨lam, hlam0, hΨlam, hlamsum⟩ := exists_split_bounds hγpos hγ0 hγh hh0 hht0 hP0 hP2 hU0 hR0 hCw k hkq
    (M4.psiTerm S g₀ G x₀ ψ γ) hPsi hwle hwtop hmixed hmixb htot hKR hmixs
  have hforce := sum_forcing_le S hSnn g₀ hW0 G Wm Nf hNf hγpos hγ0 hCB hbrk x₀ ψ k lam hlam0 hΨlam hlamsum
  simp only [norm_colT_sq hW0]
  refine hforce.trans_eq ?_
  rw [← hP2]
  ring

end QD.Column
