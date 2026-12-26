module

public import QD.Lib.M9FullCore.G1Full
public import QD.Lib.M9FullCore.SubStep
public import QD.Lib.M9FullCore.SubChange
public import QD.Lib.MomentKernel
public import QD.Lib.M9FullCore.Kernel2

/-!
# Lemma 14.20: from `z₀` back to `E` on the full cube (end of Step 3)

Proposition 12.1 from `z₀ = E + iJ^{-10}` to `E` on the full cube. `full_back`:
`Old` at the upper solution `g₁` at `z₀` (`parOld_of_bounds`, with `‖τ𝒳(G₁, G₁)S‖ ≤ 1/2` from the same-sign error at `z₀` and
the kernel bound at `E` shifted to `z₀`), then `ParStep z₀ → E` at the positive branch `g` at `E`: the comparisons of
Proposition 12.1, and the normalized conjugate error at `E` at most `τJ^{-5} + ε₁ + τ·32κτ^{-2}` (`err_at_E`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **From `z₀` to `E` on the full cube.** -/
theorem full_back (hEnd : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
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
    (hp : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)ᴴ -
        walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ ε₁)
    (hpp : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) -
        walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)) ≤ ε₁)
    (hsmall0 : ε₁ + tauOf J * (2 * (256 / (4 - A ^ 2)) +
      32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ 1 / 2)
    (hsmall : R < J ^ (0.001 : ℝ)) (hsmall2 : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * R ^ 2 < J ^ (0.001 : ℝ))
    {g : Λ → ℂ} (hg : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g) :
    let G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g
    tauOf J * matOpNorm (twoRes G Gᴴ - walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤
      tauOf J * J ^ (-5 : ℝ) + ε₁ + tauOf J * (32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) := by
  intro G
  have hJ0 : 0 < J := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg
  have ht : 1 / 2 ≤ timeOf J := by
    have : J ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg hJ0.le]
      have : (4 : ℝ) ≤ J ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    simp only [timeOf]
    linarith
  have ht1 : timeOf J < 1 := by
    have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
    simp only [timeOf]
    linarith
  have hτs : 1 - timeOf J = tauOf J := one_sub_timeOf J
  obtain ⟨hsh1, hsh2⟩ := kernel_shift_le hS (by linarith) ht1 hE hA hη hη1 hκ
  rw [hτs] at hsh1 hsh2
  have hK := norm_walkKernel_same_real_le (Λ := Λ) hA hE hc' hdeg ht ht1
  have hK0 : ‖walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)‖ ≤ 2 * (256 / (4 - A ^ 2)) +
        32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2 := by
    have := norm_add_le (walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) - walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E))
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E))
    rw [sub_add_cancel] at this
    linarith
  have hpp' := hpp
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at hpp'
  have hY := norm_tau_twoRes_walk_le hS hτ0.le _ _ hpp' hK0 hsmall0
  have hbr : (0 < (⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im ∧
      IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) ∨
      ((⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im = 0 ∧
        IsPositiveBranch H (walkMatrix c Λ) (timeOf J) (⟨E, J ^ (-10 : ℝ)⟩ : ℂ).re g₁) := Or.inl ⟨hη, hup⟩
  have hold := parOld_of_bounds hEnd hc0 hc1 hΛ hc hdeg hM hH (by linarith) hbr hR hblk hIm hY hsmall hsmall2
  have hz : ‖(E : ℂ) - ⟨E, J ^ (-10 : ℝ)⟩‖ ≤ J ^ (-10 : ℝ) := by
    rw [← upper_eq, norm_sub_rev, norm_upper_sub E _ hη.le]
  have hstep := hps ⟨E, J ^ (-10 : ℝ)⟩ (E : ℂ) g₁ hη.le le_rfl (by simp) (by simpa using hη.le) hz (Or.inl hup) hold
  obtain ⟨-, -, hXp, -⟩ := hstep.2 g (isStabilityBranch_real hg)
  have herr := err_at_E (k := 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) hXp
    (le_div_iff₀' hτ0 |>.2 hp) hsh1
  calc tauOf J * matOpNorm (twoRes G Gᴴ - walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E)))
      ≤ tauOf J * (J ^ (-5 : ℝ) + ε₁ / tauOf J +
          32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left herr hτ0.le
    _ = _ := by rw [mul_add, mul_add, mul_div_cancel₀ _ hτ0.ne']

end QD.Lib.M9FullCore
