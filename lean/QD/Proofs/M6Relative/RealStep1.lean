module

public import QD.Lib.ContinuationInverses
public import QD.Lib.Coeff

/-!
# Lemma 10.7 at `η = 0`, Step 1: the factors of `𝒞_{τ'}` and its coefficients at one time (proof of Lemma 10.7)

"At `η = 0` the inverse in (10.28) has norm at most two, by perturbation from the reference where `K_{s'}^+(1 - S)` is positive
semidefinite. … In (10.27) and (10.28) every occurrence of `𝒴` has a factor `τ' ≤ h₀⁻²`. All undifferentiated factors
are bounded. The product rule and differentiation of an inverse … give (10.29)."

At one time `t ≤ s' < 1` with `(s' - t)h(t)² ≤ 3/4` and `‖X - K_t‖ ≤ εh(t)²`, `ε ≤ 1/256` (`h(t)² = (1 - t)⁻¹`):
`R = (1 + τ'𝒴(1 - S))⁻¹` exists with `‖R‖ ≤ 2` (`QD.Lib.ContinuationInverses.transfer_inverse_bounds`), and since
`τ'‖𝒴‖ ≤ 9τ'h(t)² ≤ 9`, the transfer `𝓕 = 1 - Rτ'𝒴`, the factor `1 - (1 - S)Rτ'𝒴` and `(1 - S)R` have norm at most `37`
(`comparison_factor_bounds`). With `‖T‖ ≤ 37` and the bounds `σ`, `δ` of the noise and drift of `v` and `τ'𝒴` over a set of
roots, `QD.Lib.Coeff.comparison_bounds` gives the noise and drift of `𝒞_{τ'}` over those roots (`comparison_point_bounds`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal ComplexConjugate

namespace QD.M6Relative

open QD.Lib.ContinuationInverses QD.Lib.TransformLine QD.Lib.Coeff

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The factors of `𝒞_{τ'}`** at one time, from the distance of `X` to the walk kernel. -/
lemma comparison_factor_bounds {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {t s' ε : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hX : ‖twoRes G₁ G₂ - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹) (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹)
    (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) :
    IsUnit (facM S (1 - s') (M7.contPoint S t s' G₁ G₂)) ∧
      ‖(facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹‖ ≤ 2 ∧
      ‖facF S (1 - s') (M7.contPoint S t s' G₁ G₂)‖ ≤ 37 ∧
      ‖1 - (1 - cplx S) * ((facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹ *
        (((1 - s' : ℝ) : ℂ) • Matrix.of (M7.contPoint S t s' G₁ G₂).2))‖ ≤ 37 ∧
      ‖(1 - cplx S) * (facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹‖ ≤ 37 := by
  have hT := transfer_inverse_bounds hS ht hts hs1 hδH hX hK hε hε0
  have ht1 : 0 < 1 - t := by linarith
  have hH : 0 ≤ (1 - t)⁻¹ := (inv_pos.2 ht1).le
  have hb := continuation_bounds hS (sub_nonneg.2 hts) hH hδH hK hX (hε.trans (by norm_num))
  set Y := continuation S (s' - t) (twoRes G₁ G₂) with hY
  set R := (facM S (1 - s') (M7.contPoint S t s' G₁ G₂))⁻¹ with hR
  have eM : facM S (1 - s') (M7.contPoint S t s' G₁ G₂) = 1 + ((1 - s' : ℝ) : ℂ) • (Y * (1 - cplx S)) := rfl
  have eY : Matrix.of (M7.contPoint S t s' G₁ G₂).2 = Y := rfl
  have hRn : ‖R‖ ≤ 2 := by
    rw [hR, eM]
    exact hT.2
  have hτY : ‖((1 - s' : ℝ) : ℂ) • Y‖ ≤ 9 := by
    have hτ0 : 0 ≤ 1 - s' := by linarith
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h1 : (1 - s') * (1 - t)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one ht1]
      linarith
    calc (1 - s') * ‖Y‖ ≤ (1 - s') * (9 * (1 - t)⁻¹) := mul_le_mul_of_nonneg_left hb.2.2.2 hτ0
      _ = 9 * ((1 - s') * (1 - t)⁻¹) := by ring
      _ ≤ 9 := by linarith
  have hSm : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_one_le (Λ := Λ)
    linarith
  have hRY : ‖R * (((1 - s' : ℝ) : ℂ) • Y)‖ ≤ 18 := by
    have := norm_mul_le_mul hRn hτY
    linarith
  have hone : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := norm_one_le
  refine ⟨by rw [eM]; exact hT.1, hRn, ?_, ?_, ?_⟩
  · change ‖1 - R * (((1 - s' : ℝ) : ℂ) • Y)‖ ≤ 37
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [eY]
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le_mul hSm hRY
    linarith
  · have := norm_mul_le_mul hSm hRn
    linarith

/-- **(10.29) for `𝒞_{τ'}` at one time**: its noise and drift over a set of roots `𝒮`, from those of `v` and `τ'𝒴`. -/
lemma comparison_point_bounds {S Q₀ : Matrix Λ Λ ℝ} {Q : Matrix Λ Λ ℂ} (hQ : Q = cplx Q₀) (hS : ‖cplx S‖ ≤ 1) {vStar : ℂ}
    {t s' ε σ δ : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒮 : Finset (Root Λ)}
    (hX : ‖twoRes G₁ G₂ - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹) (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹)
    (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε)
    (hT : ‖transformT Q (1 - s') 0 vStar (M7.contPoint S t s' G₁ G₂).1‖ ≤ 37)
    (hT₁ : cnorm (fun ι => tOne Q (1 - s') 0 vStar (onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι)) ≤ σ)
    (hN₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι) ≤ σ)
    (hdT : ‖tOne Q (1 - s') 0 vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b)‖ ≤ δ)
    (hdN : ‖((1 - s' : ℝ) : ℂ) • ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ δ) :
    cnorm (onRoots 𝒮 (M7.comparisonNoise S Q 0 vStar t s' G₁ G₂)) ≤ 3 * 37 ^ 4 * σ ∧
      ‖∑ b ∈ 𝒮, M7.comparisonRootDrift S Q 0 vStar t s' G₁ G₂ b‖ ≤ 3 * 37 ^ 4 * δ + 4 * 37 ^ 5 * σ ^ 2 := by
  obtain ⟨hM, hR, hF, hZ, hW⟩ := comparison_factor_bounds hS ht hts hs1 hδH hX hK hε hε0
  exact comparison_bounds hQ (by norm_num) hM (hR.trans (by norm_num)) hF hZ hW hT hT₁ hN₁ hdT hdN

end QD.M6Relative
