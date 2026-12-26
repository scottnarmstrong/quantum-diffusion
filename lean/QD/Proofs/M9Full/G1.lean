module

public import QD.Lib.M9FullCore.Crude
public import QD.Lib.M9FullCore.RefBand
public import QD.Lib.M9FullCore.Old

/-!
# Lemma 14.20: (G1) and the invertibility at `E`

Source: ("the normalized repeated error is at most `C((J₋ / J)² + J₋^{-0.1} + J^{-0.4}) ≤ M^{-0.43}`
… This gives the real branch and the claimed block … bounds"; proof of Lemma 14.18 for `IsUnit (1 + τX⁺(1 - S))`). `g1_at`:
(G1) of the
full cube at `E` from the block bound `C₂J^{γ₁}` at the middle order with `Im ⪰ C₂⁻¹J^{-γ₁}`, the repeated error `≤ M^{-0.43}`
and the displacement errors; the invertibility from a conjugate error `≤ 1/12`. Unlike `G1Full.real_easy`, the two errors are
bounded separately: the conjugate error is only `o_M(1)`, the repeated one is quantitative.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **(G1) and `IsUnit (1 + τX⁺(1 - S))` at `E`.** -/
theorem g1_at {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Cpr ν₀ q₀ qMid γ₁ J E C₂ ep ε : ℝ} {g : Λ → ℂ} (hCpr : 0 < Cpr) (hJ : 1 < J) (hq₀ : 0 < q₀)
    (hq : q₀ ≤ qMid) (hC₂ : 0 < C₂) (hE : E ^ 2 ≤ 4) (hH : matOpNorm H ≤ J ^ (ν₀ / 2))
    (hCR : C₂ * J ^ γ₁ ≤ J ^ (ν₀ / 2))
    (hblk : ∀ x y : Λ, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) ≤
      C₂ * J ^ γ₁ * profile Cpr qMid J x.1 y.1)
    (him : ∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x) -
      (((C₂⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1))
    (hep : tauOf J * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ep) (hep12 : ep ≤ 1 / 12)
    (hepp : J ^ (-2 : ℝ) * matOpNorm (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ (M : ℝ) ^ (-Numbers.sameSignExp))
    (hdisp : ∀ i, displacementError (tauOf J) 0 i
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε)
    (hε : ε ≤ Numbers.displacementBound) :
    RegularG1 (walkMatrix c Λ) Cpr ν₀ q₀ J E H g ∧
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx (walkMatrix c Λ)))) := by
  have hJ0 : 0 < J := by linarith
  have hτ0 : 0 ≤ tauOf J := Real.rpow_nonneg hJ0.le _
  have hC0 : 0 < C₂ * J ^ γ₁ := mul_pos hC₂ (Real.rpow_pos_of_pos hJ0 _)
  have hinv : (C₂ * J ^ γ₁)⁻¹ = C₂⁻¹ * J ^ (-γ₁) := by rw [mul_inv, Real.rpow_neg hJ0.le]
  have hcrude := crude_of_bounds hCpr hJ0 hq₀ hq hC0 hCR hH hblk (fun x => by rw [hinv]; exact him x)
  have hτ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ.le (by norm_num)
  have hτpos : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ timeOf J := by unfold timeOf; linarith
  have hs1 : timeOf J < 1 := by unfold timeOf; linarith
  have hX : ‖((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)ᴴ -
        walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E)))‖ ≤ ep := by
    rw [one_sub_timeOf, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    exact hep
  obtain ⟨hU, -⟩ := isUnit_and_norm_inv_le_six (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg) hs0 hs1 hE hX
    hep12
  rw [one_sub_timeOf] at hU
  exact ⟨⟨hcrude, hepp, fun i => (hdisp i).trans hε⟩, hU⟩

end QD.M9Full
