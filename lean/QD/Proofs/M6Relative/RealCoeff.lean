module

public import QD.Lib.ModDirection
public import QD.Lib.ResidualAlgebra
public import QD.Lib.ContinuationMap
public import QD.Lib.FamilyVariance
public import QD.Proofs.M6Relative.RealStep1

/-!
# Lemma 10.7 at `η = 0`, Step 1: (10.29) for `𝒞_{τ'}` over a box, from (10.20) (proof of Lemma 10.7)

"For `T` it follows from the first line of (10.20), since its variations are diagonal and `τ'/(η + τ' Im m) ≤ C`. In
(10.27) and (10.28) every occurrence of `𝒴` has a factor `τ' ≤ h₀⁻²`. All undifferentiated factors are bounded."

At one time `t ≤ s' < 1` with the datum `X⁺ = 𝒳(G, G^*)` near the walk kernel, the bounds of `M6EntriesClaim` for `G` (the
per-site sums of the squared trace coefficients `≤ c₁`, of the root trace drifts `≤ d₁`) and over the roots of a box `𝒮`
(`√𝒱` of the pair noise `≤ σ₂`, the summed pair drift `≤ d₂`), with `‖κ_{τ'}‖ ≤ k` and `‖𝒬‖ ≤ 1`, bound the noise and the
summed drift of `𝒞_{τ'}` over `𝒮` (`comparison_box_bounds`): the noise by `3·37⁴σ` and the drift by `3·37⁴δ + 4·37⁵σ²`,
`σ = k√c₁ + 64τ'σ₂`, `δ = kd₁ + 64τ'(d₂ + 8(s' - t)σ₂²)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator NNReal ComplexConjugate

namespace QD.M6Relative

open QD.Lib.ContinuationInverses QD.Lib.TransformLine QD.Lib.Coeff

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The per-site bound of the squared trace coefficients over the roots of `𝒮` passes to the noise of `v = Im g`. -/
lemma traceGapNoise_sq_le (S : Matrix Λ Λ ℝ) {t c₁ : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ))
    (hv : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ c₁) (x : Λ) :
    ∑ ι, ‖onRoots 𝒮 (M7.traceGapNoise S t G Gᴴ) ι x‖ ^ 2 ≤ c₁ := by
  have hon : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ ι : CubeDirection Λ M, ‖traceCoeff S t H (direction S ι) x‖ = ‖traceCoeff S t G (direction S ι) x‖) →
      ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t H (direction S ι)) ι x‖ ^ 2 ≤ c₁ := by
    intro H hH
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (hv x)
    rw [← hH ι]
    unfold onRoots
    split_ifs
    · exact le_rfl
    · simp
  refine sum_norm_sq_traceGapNoise_le x (hon G fun _ => rfl) (hon Gᴴ fun ι => ?_)
  rw [QD.Lib.traceCoeff_conjTranspose S t G _ (QD.Lib.Direction.isHermitian_direction S ι).eq, Pi.star_apply, norm_star]

/-- The per-site bound of the root trace drifts passes to the drift of `v` over `𝒮`. -/
lemma traceGapDrift_le (S : Matrix Λ Λ ℝ) {t d₁ : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ))
    (hvd : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ d₁) (x : Λ) :
    ‖(∑ b ∈ 𝒮, M7.traceGapRootDrift S t G Gᴴ b) x‖ ≤ d₁ := by
  have hon : ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ r : Root Λ, ‖rootTraceDrift S t H r x‖ = ‖rootTraceDrift S t G r x‖) → ‖M3.traceDriftOn S t H 𝒮 x‖ ≤ d₁ := by
    intro H hH
    rw [← Lib.ResidualAlgebra.sum_rootTraceDrift, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (hvd x)
    simp only [hH]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ 𝒮) fun _ _ _ => norm_nonneg _
  refine norm_traceGapDrift_le x (hon G fun _ => rfl) (hon Gᴴ fun r => ?_)
  rw [QD.Lib.ContinuationMap.rootTraceDrift_conjTranspose S t G r, Pi.star_apply, norm_star]

/-- **(10.29) for `𝒞_{τ'}` over a box** at one time, from the bounds of (10.20). -/
lemma comparison_box_bounds {S Q₀ : Matrix Λ Λ ℝ} (hQ : ‖cplx Q₀‖ ≤ 1) (hS : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) {vStar : ℂ} {t s' ε k c₁ d₁ σ₂ d₂ : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒮 : Finset (Root Λ)}
    (hX : ‖twoRes G Gᴴ - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹) (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹)
    (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε)
    (hT : ‖transformT (cplx Q₀) (1 - s') 0 vStar (M7.contPoint S t s' G Gᴴ).1‖ ≤ 37)
    (hκ : ‖kappa (1 - s') 0 vStar‖ ≤ k) (hc₁ : 0 ≤ c₁)
    (hv : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ c₁)
    (hvd : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ d₁) (hd₁ : 0 ≤ d₁)
    (hN : √(familyVariance (fun ι : CubeDirection Λ M => if ι.root ∈ 𝒮 then pairNoise S t G Gᴴ ι else 0)) ≤ σ₂)
    (hD : ‖∑ r ∈ 𝒮, pairRootDrift S t G Gᴴ r‖ ≤ d₂) :
    cnorm (onRoots 𝒮 (M7.comparisonNoise S (cplx Q₀) 0 vStar t s' G Gᴴ)) ≤
        3 * 37 ^ 4 * (k * √c₁ + (1 - s') * (64 * σ₂)) ∧
      ‖∑ b ∈ 𝒮, M7.comparisonRootDrift S (cplx Q₀) 0 vStar t s' G Gᴴ b‖ ≤
        3 * 37 ^ 4 * (k * d₁ + (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2)))) +
          4 * 37 ^ 5 * (k * √c₁ + (1 - s') * (64 * σ₂)) ^ 2 := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hκ
  have hτ0 : 0 ≤ 1 - s' := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hb := continuation_bounds hS (sub_nonneg.2 hts) (inv_pos.2 ht1).le hδH hK hX (hε.trans (by norm_num))
  have hN' : cnorm (onRoots 𝒮 (pairNoise S t G Gᴴ)) ≤ σ₂ := by
    classical
    rw [cnorm_eq, ← QD.Lib.FamilyVariance.sqrt_familyVariance]
    exact hN
  have hσ₂ : 0 ≤ σ₂ := (cnorm_nonneg _).trans hN'
  have hσ0 : 0 ≤ k * √c₁ := mul_nonneg hk0 (Real.sqrt_nonneg _)
  have hτσ : 0 ≤ (1 - s') * (64 * σ₂) := by positivity
  have hd₂ : 0 ≤ d₂ := (norm_nonneg _).trans hD
  -- the noise of `v`
  have hT₁ : cnorm (fun ι => tOne (cplx Q₀) (1 - s') 0 vStar (onRoots 𝒮 (M7.traceGapNoise S t G Gᴴ) ι)) ≤
      k * √c₁ + (1 - s') * (64 * σ₂) := by
    have e : (fun ι => tOne (cplx Q₀) (1 - s') 0 vStar (onRoots 𝒮 (M7.traceGapNoise S t G Gᴴ) ι)) =
        fun ι => kappa (1 - s') 0 vStar • (1 * Matrix.diagonal (onRoots 𝒮 (M7.traceGapNoise S t G Gᴴ) ι) * cplx Q₀) := by
      funext ι
      rw [Matrix.one_mul]
      rfl
    rw [e, cnorm_smul]
    have h1 := cnorm_mul_le norm_one_le (cnorm_diagonal_le hc₁ (traceGapNoise_sq_le S G 𝒮 hv)) hQ
    have h2 : ‖kappa (1 - s') 0 vStar‖ * cnorm (fun ι => 1 * Matrix.diagonal (onRoots 𝒮 (M7.traceGapNoise S t G Gᴴ) ι) *
        cplx Q₀) ≤ k * √c₁ := by
      refine mul_le_mul hκ (h1.trans (le_of_eq (by ring))) (cnorm_nonneg _) hk0
    linarith
  -- the noise of `τ'𝒴`
  have hN₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • onRoots 𝒮 (M7.contNoise S t s' G Gᴴ) ι) ≤
      k * √c₁ + (1 - s') * (64 * σ₂) := by
    rw [cnorm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h := cnorm_contNoise_le hb.2.1 hb.2.2.1 hN'
    have := mul_le_mul_of_nonneg_left h hτ0
    linarith
  -- the drifts
  have hdT : ‖tOne (cplx Q₀) (1 - s') 0 vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G Gᴴ b)‖ ≤
      k * d₁ + (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2))) := by
    have h1 : ‖tOne (cplx Q₀) (1 - s') 0 vStar (∑ b ∈ 𝒮, M7.traceGapRootDrift S t G Gᴴ b)‖ ≤ k * (d₁ * 1) := by
      unfold tOne
      rw [norm_smul]
      exact mul_le_mul hκ (norm_mul_le_mul (norm_diagonal_le_of hd₁ (traceGapDrift_le S G 𝒮 hvd)) hQ)
        (norm_nonneg _) hk0
    have h2 : 0 ≤ (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2))) := by
      have : 0 ≤ s' - t := sub_nonneg.2 hts
      positivity
    linarith
  have hdN : ‖((1 - s' : ℝ) : ℂ) • ∑ b ∈ 𝒮, M7.contRootDrift S t s' G Gᴴ b‖ ≤
      k * d₁ + (1 - s') * (64 * (d₂ + (s' - t) * (8 * σ₂ ^ 2))) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h := norm_contDrift_le hS0 hsymm hS hts hb.2.1 hb.2.2.1 hN'
      ((Lib.ResidualAlgebra.sum_pairRootDrift S hS0 hsymm t G Gᴴ 𝒮).symm ▸ hD)
    have := mul_le_mul_of_nonneg_left h hτ0
    have : 0 ≤ k * d₁ := mul_nonneg hk0 hd₁
    linarith
  exact comparison_point_bounds rfl hS ht hts hs1 hδH hX hK hε hε0 hT hT₁ hN₁ hdT hdN

end QD.M6Relative
