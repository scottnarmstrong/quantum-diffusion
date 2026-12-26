module

public import QD.Lib.M9FullCore.Old
public import QD.Lib.M9FullCore.Kernel2
public import QD.Lib.ProfileBounds
public import QD.Lib.MomentKernel

/-!
# Lemma 14.20: the hypotheses `Old` of Proposition 12.1 on a subcube at `E` (Step 1)

proof of Lemma 14.20: Proposition 12.1 (with `h_* = J`) passes on each subcube from `E` to
`E + iJ^{-10}`; its hypotheses `Old` at `E` come from the conclusions of Lemma 14.17 (the block profile `J^{γ₁}p ≤ J^{γ₁}`, the
floor `Im G_{xx} ⪰ J^{-γ₁}`), the smallness of `τ𝒳(G, G)S` (the same-sign error and `‖K⁺⁺(E)‖ ≤ 512/(4 - A²)`, `Kernel2`) and
Lemma 14.2 part 1 (`parOld_of_bounds` with `R = J^{γ₁}`). `parOld_sub` is this instance.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`Old` at `E` on a subcube** from the conclusions of Lemma 14.17 and the same-sign error. -/
theorem parOld_sub (hEnd : QD.Endnorm.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {J A E γ₁ Cpr qMid εX : ℝ} (hJ : 2 ≤ J)
    (hA : A < 2) (hE : |E| ≤ A) {g : Λ → ℂ} (hg : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (hCpr : 0 ≤ Cpr) (hq : 0 ≤ qMid)
    (hblk : ∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤
      J ^ γ₁ * profile Cpr qMid J x.1 y.1)
    (him : ∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
      ((J ^ (-γ₁) : ℝ) : ℂ) • 1))
    (hpp : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ εX)
    (hsmall0 : εX + tauOf J * (2 * (256 / (4 - A ^ 2))) ≤ 1 / 2) (hR1 : 1 ≤ J ^ γ₁)
    (hsmall : J ^ γ₁ < J ^ (0.001 : ℝ))
    (hsmall2 : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ γ₁) ^ 2 < J ^ (0.001 : ℝ)) :
    ParOld J c H (E : ℂ) g := by
  have hJ0 : 0 < J := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hbr : (0 < (E : ℂ).im ∧ IsUpperSolution H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) ∨
      ((E : ℂ).im = 0 ∧ IsPositiveBranch H (walkMatrix c Λ) (timeOf J) (E : ℂ).re g) :=
    Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have hb : ∀ x y, ‖block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y‖ ≤ J ^ γ₁ := fun x y => by
    have h1 := hblk x y
    have h2 := QD.Lib.ProfileBounds.profile_le_one hCpr hq hJ0.le (Cpr := Cpr) x.1 y.1
    have h3 : 0 ≤ J ^ γ₁ := Real.rpow_nonneg hJ0.le _
    exact h1.trans (by nlinarith)
  have hi : ∀ x, (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
      (((J ^ γ₁)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := fun x => by
    rw [← Real.rpow_neg hJ0.le]
    exact him x
  have hτ0 : 0 ≤ tauOf J := Real.rpow_nonneg hJ0.le _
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
  have hK := norm_walkKernel_same_real_le (Λ := Λ) hA hE hc' hdeg ht ht1
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at hpp
  have hY := norm_tau_twoRes_walk_le (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc' hdeg) hτ0 _ _ hpp hK hsmall0
  exact parOld_of_bounds hEnd hc0 hc1 hΛ hc hdeg hM hH (by linarith) hbr hR1 hb hi hY hsmall hsmall2

end QD.Lib.M9FullCore
