module

public import QD.Lib.M9FullCore.FullStep

/-!
# Lemma 14.20: the return from the common parameter to `E` on the full cube

proof of Lemma 14.20 ("Lemma 14.19 on the whole cube now permits a return to `E`"), with the estimates of
Proposition 12.1 (proof of Lemma 14.19: "The trace and block changes are at most `J^{-7}` and the unnormalized changes of
`X` for
either sign are at most `J^{-5}`"). `step_back`: from the upper solution `g₁` at `z₀ = E + iJ^{-10}` (blocks `≤ R`,
`Im ⪰ R⁻¹`, repeated error `ε₁`) to the positive branch `g` at `E`: the four comparisons of `ParStep`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The comparisons at `E` with the upper solution at `z₀`.** -/
theorem step_back (hEnd : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {J A E : ℝ} (hJ : 2 ≤ J) (hA : A < 2)
    (hE : |E| ≤ A) (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2)
    (hps : ∀ (z z' : ℂ) (g : Λ → ℂ), 0 ≤ z.im → z.im ≤ J ^ (-10 : ℝ) → 0 ≤ z'.im → z'.im ≤ J ^ (-10 : ℝ) →
      ‖z' - z‖ ≤ J ^ (-10 : ℝ) → M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) z g → ParOld J c H z g →
      ParStep J c H z z' g)
    {g₁ : Λ → ℂ} (hup : IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) {R : ℝ} (hR : 1 ≤ R)
    (hblk : ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) x y) ≤ R)
    (hIm : ∀ x, (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) x x) -
      ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) {ε₁ : ℝ}
    (hpp : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) -
        walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) ≤ ε₁)
    (hsmall0 : ε₁ + tauOf J * (2 * (256 / (4 - A ^ 2)) +
      32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ 1 / 2)
    (hsmall : R < J ^ (0.001 : ℝ)) (hsmall2 : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ))
    {g : Λ → ℂ} (hg : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g) :
    let G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g
    let G₁ := shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁
    (∀ x x' y, ‖g x - g₁ x‖ + matOpNorm (block (G - G₁) x' y) ≤ J ^ (-7 : ℝ)) ∧ matOpNorm (G - G₁) ≤ J ^ (-5 : ℝ) ∧
      matOpNorm (twoRes G Gᴴ - twoRes G₁ G₁ᴴ) ≤ J ^ (-5 : ℝ) ∧ matOpNorm (twoRes G G - twoRes G₁ G₁) ≤ J ^ (-5 : ℝ) := by
  intro G G₁
  have hJ0 : 0 < J := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg
  have hτ4 : tauOf J ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ J ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    rw [tauOf, Real.rpow_neg hJ0.le, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hst : timeOf J = 1 - tauOf J := by rw [← one_sub_timeOf]; ring
  have ht : 1 / 2 ≤ timeOf J := by rw [hst]; linarith
  have ht1 : timeOf J < 1 := by rw [hst]; linarith
  obtain ⟨-, hsh⟩ := kernel_shift_le hS (by linarith) ht1 hE hA hη hη1 hκ
  rw [one_sub_timeOf] at hsh
  have hK0 : ‖walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)‖ ≤ 2 * (256 / (4 - A ^ 2)) +
        32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2 := by
    have h1 := norm_walkKernel_same_real_le (Λ := Λ) hA hE hc' hdeg ht ht1
    have h2 := norm_sub_norm_le (walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E))
    linarith
  have hY := norm_tau_twoRes_walk_le hS hτ0.le _ _ hpp hK0 hsmall0
  have hold := parOld_of_bounds hEnd hc0 hc1 hΛ hc hdeg hM hH (by linarith) (Or.inl ⟨hη, hup⟩) hR hblk hIm hY hsmall
    hsmall2
  have hz : ‖(E : ℂ) - ⟨E, J ^ (-10 : ℝ)⟩‖ ≤ J ^ (-10 : ℝ) := by
    rw [← upper_eq, norm_sub_rev, norm_upper_sub E _ hη.le]
  exact (hps ⟨E, J ^ (-10 : ℝ)⟩ (E : ℂ) g₁ hη.le le_rfl (by simp) (by simpa using hη.le) hz (Or.inl hup) hold).2 g
    (isStabilityBranch_real hg)

end QD.M9Full
