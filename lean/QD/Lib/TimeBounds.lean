module

public import QD.Lib.Coeff
public import QD.Lib.ContinuationInverses

/-!
# The inverses and the coefficient bounds of `𝒴`, `C°_{τ'}` and `𝒞_{τ'}` at one time

Library module, moved from `QD.Proofs.Increments.Facts` (Proposition 7.1, Steps 1-3 of proposition 7.1,
proof of Proposition 7.1); used by Lemma 10.7 (Step 1, (10.29), proof of Lemma 10.7).
The inverses and the coefficient bounds of the three processes, from the bounds for the noise, the drifts and the distances.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.TimeBounds

open QD.Lib.TransformLine QD.Lib.ContinuationInverses QD.Lib.Coeff

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The coefficients `τ' / (Δ + τ' v_*)` and `α_{τ'}` are bounded. -/
lemma kappa_alpha_bounds {τ c : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c) {Δ vStar : ℂ} (hΔ : 0 ≤ Δ.re) (hv : c ≤ vStar.re)
    (hv1 : ‖vStar‖ ≤ 1) : ‖kappa τ Δ vStar‖ ≤ c⁻¹ ∧ ‖alphaTau τ Δ vStar‖ ≤ 1 + c⁻¹ := by
  have h1 : ‖kappa τ Δ vStar‖ ≤ c⁻¹ := by
    unfold kappa
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ]
    rcases hτ.eq_or_lt with h | h
    · rw [← h, zero_div]
      positivity
    have h2 : τ * c ≤ ‖Δ + τ * vStar‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left hv h.le
      linarith
    have h3 : 0 < τ * c := mul_pos h hc
    refine (div_le_div_of_nonneg_left h.le h3 h2).trans (le_of_eq ?_)
    field_simp
  refine ⟨h1, ?_⟩
  by_cases h0 : Δ + τ * vStar = 0
  · unfold alphaTau
    rw [h0, div_zero, norm_zero]
    positivity
  have e : alphaTau τ Δ vStar = 1 - kappa τ Δ vStar * vStar := by
    unfold alphaTau kappa
    field_simp
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have := mul_le_mul h1 hv1 (norm_nonneg _) (inv_nonneg.2 hc.le)
  linarith

/-- The inverses of the continuation on both sides. -/
lemma continuation_facts {S : Matrix Λ Λ ℝ} (hSn : ‖cplx S‖ ≤ 1) {δ H ε : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hδH : δ * H ≤ 3 / 4) {X K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H) (hX : ‖X - K‖ ≤ ε * H) (hε : ε ≤ 1 / 8) :
    IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ ‖contFactorLeft S δ X‖ ≤ 8 ∧
      ‖contFactorRight S δ X‖ ≤ 8 ∧ ‖continuation S δ X‖ ≤ 9 * H := by
  obtain ⟨h1, h2, h3, h4⟩ := continuation_bounds hSn hδ hH hδH hK hX hε
  refine ⟨h1, ?_, h2, h3, h4⟩
  rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
  have e : (1 - (δ : ℂ) • (cplx S * X)).det = (1 - (δ : ℂ) • (X * cplx S)).det := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul]
    exact Matrix.det_one_sub_mul_comm _ _
  rwa [e]

/-- The coefficients of `v` and of `T_{τ'}` at one time. -/
lemma transform_facts {Q₀ : Matrix Λ Λ ℝ} (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1)
    (hQn : ‖cplx Q₀‖ ≤ 1) (hQt : (cplx Q₀)ᵀ = cplx Q₀) {Δ vStar : ℂ} {τ c : ℝ} (hc : 0 < c)
    (hκ : ‖kappa τ Δ vStar‖ ≤ c⁻¹) {q : CubeDirection Λ M → Λ → ℂ} {Qb : ℝ} (hQb : 0 ≤ Qb)
    (hq : ∀ x, ∑ ι, ‖q ι x‖ ^ 2 ≤ Qb ^ 2) :
    cnorm (fun ι => tOne (cplx Q₀) τ Δ vStar (q ι)) ≤ c⁻¹ * Qb ∧
      cnorm (fun ι => Matrix.diagonal ((tOne (cplx Q₀) τ Δ vStar (q ι))ᵀ *ᵥ fun _ => 1)) ≤ c⁻¹ * Qb := by
  have hq' : cnorm (fun ι => Matrix.diagonal (q ι)) ≤ Qb := by
    have h := cnorm_diagonal_le (sq_nonneg Qb) hq
    rwa [Real.sqrt_sq hQb] at h
  constructor
  · unfold tOne
    rw [cnorm_smul]
    have h1 := cnorm_right_le hQn hq' norm_one_le
    rw [mul_one] at h1
    exact mul_le_mul hκ h1 (cnorm_nonneg _) (inv_nonneg.2 hc.le)
  have e : ∀ ι, Matrix.diagonal ((tOne (cplx Q₀) τ Δ vStar (q ι))ᵀ *ᵥ fun _ => 1) =
      kappa τ Δ vStar • Matrix.diagonal (cplx Q₀ *ᵥ q ι) := by
    intro ι
    have h1 : (tOne (cplx Q₀) τ Δ vStar (q ι))ᵀ *ᵥ (fun _ => 1) = kappa τ Δ vStar • (cplx Q₀ *ᵥ q ι) := by
      unfold tOne
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hQt, Matrix.diagonal_transpose, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec]
      congr 2
      funext x
      rw [Matrix.mulVec_diagonal, mul_one]
    rw [h1, Matrix.diagonal_smul]
  simp only [e]
  rw [cnorm_smul]
  have h2 : cnorm (fun ι => Matrix.diagonal (cplx Q₀ *ᵥ q ι)) ≤ Qb := by
    have h := cnorm_diagonal_le (sq_nonneg Qb) (fun x => sum_norm_sq_average_le hQ0 hQrow hq x)
    rwa [Real.sqrt_sq hQb] at h
  exact mul_le_mul hκ h2 (cnorm_nonneg _) (inv_nonneg.2 hc.le)

/-- The drift of `T_{τ'}` at one time. -/
lemma transform_drift {Q₀ : Matrix Λ Λ ℝ} (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1)
    (hQn : ‖cplx Q₀‖ ≤ 1) (hQt : (cplx Q₀)ᵀ = cplx Q₀) {Δ vStar : ℂ} {τ c : ℝ} (hc : 0 < c)
    (hκ : ‖kappa τ Δ vStar‖ ≤ c⁻¹) {d : Λ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hd : ∀ x, ‖d x‖ ≤ D) :
    ‖tOne (cplx Q₀) τ Δ vStar d‖ ≤ c⁻¹ * D ∧
      ‖Matrix.diagonal ((tOne (cplx Q₀) τ Δ vStar d)ᵀ *ᵥ fun _ => 1)‖ ≤ c⁻¹ * D := by
  constructor
  · unfold tOne
    rw [norm_smul]
    have h1 := norm_mul_le_mul (norm_diagonal_le_of hD hd) hQn
    rw [mul_one] at h1
    exact mul_le_mul hκ h1 (norm_nonneg _) (inv_nonneg.2 hc.le)
  have h1 : (tOne (cplx Q₀) τ Δ vStar d)ᵀ *ᵥ (fun _ => 1) = kappa τ Δ vStar • (cplx Q₀ *ᵥ d) := by
    unfold tOne
    rw [Matrix.transpose_smul, Matrix.transpose_mul, hQt, Matrix.diagonal_transpose, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 2
    funext x
    rw [Matrix.mulVec_diagonal, mul_one]
  have h2 : ∀ x, ‖(cplx Q₀ *ᵥ d) x‖ ≤ D := by
    intro x
    change ‖∑ y, (Q₀ x y : ℂ) * d y‖ ≤ D
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun y => Q₀ x y * D) fun y _ => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ0 x y)]
      exact mul_le_mul_of_nonneg_left (hd y) (hQ0 x y)
    · rw [← Finset.sum_mul, hQrow, one_mul]
  rw [h1, Matrix.diagonal_smul, norm_smul]
  exact mul_le_mul hκ (norm_diagonal_le_of hD h2) (norm_nonneg _) (inv_nonneg.2 hc.le)

/-- The size of `T_{τ'}` on the stopped interval. -/
lemma norm_transformT_le {Q : Matrix Λ Λ ℂ} {Δ vStar : ℂ} {τ c ε : ℝ} (hc : 0 < c) (hε : ε ≤ c)
    (hκ : ‖kappa τ Δ vStar‖ ≤ c⁻¹) {v : Λ → ℂ} (hv : ‖Matrix.diagonal (fun x => v x - vStar) * Q‖ ≤ ε) :
    ‖transformT Q τ Δ vStar v‖ ≤ 2 ∧ ‖transformT Q τ Δ vStar v - 1‖ ≤ 1 := by
  have h1 : ‖transformT Q τ Δ vStar v - 1‖ ≤ 1 := by
    have e : transformT Q τ Δ vStar v - 1 = kappa τ Δ vStar • (Matrix.diagonal (fun x => v x - vStar) * Q) := by
      unfold transformT kappa
      rw [add_sub_cancel_left]
    rw [e, norm_smul]
    refine (mul_le_mul hκ (hv.trans hε) (norm_nonneg _) (inv_nonneg.2 hc.le)).trans (le_of_eq ?_)
    exact inv_mul_cancel₀ hc.ne'
  refine ⟨?_, h1⟩
  have h2 := norm_add_le_of_le (norm_one_le (Λ := Λ)) h1
  rw [add_sub_cancel] at h2
  linarith

/-- Steps 1-3 at one time for `𝒴` and `C°_{τ'}`. -/
lemma time_bounds {S Q₀ : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hSn : ‖cplx S‖ ≤ 1) (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1) (hQn : ‖cplx Q₀‖ ≤ 1)
    (hQt : (cplx Q₀)ᵀ = cplx Q₀) {t s' H ε c : ℝ} (hts : t ≤ s') (hs1 : s' ≤ 1) (hH : 0 ≤ H)
    (hδH : (s' - t) * H ≤ 3 / 4) (hτH : (1 - s') * H ≤ 1) (hε : ε ≤ 1 / 256) (hc : 0 < c) (hεc : ε ≤ c)
    {Δ vStar : ℂ} (hΔ : 0 ≤ Δ.re) (hv : c ≤ vStar.re) (hv1 : ‖vStar‖ ≤ 1)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ H)
    (hX : ‖twoRes G₁ G₂ - K‖ ≤ ε * H)
    (hdist : ‖Matrix.diagonal (fun x => traceGap (siteTraces G₁) (siteTraces G₂) x - vStar) * cplx Q₀‖ ≤ ε)
    {𝒮 : Finset (Root Λ)} {aN r Qb dr σ δ β : ℝ} (hβ : 300 ≤ β) (hβα : 1 + c⁻¹ ≤ β) (hN : cnorm (onRoots 𝒮 (pairNoise S t G₁ G₂)) ≤ aN)
    (hres : ‖M3.residualDrift S t G₁ G₂ 𝒮‖ ≤ r) (hQb : 0 ≤ Qb)
    (htr₁ : ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₁ (direction S ι)) ι x‖ ^ 2 ≤ Qb ^ 2)
    (htr₂ : ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2 ≤ Qb ^ 2)
    (hdr : 0 ≤ dr) (hd₁ : ∀ x, ‖M3.traceDriftOn S t G₁ 𝒮 x‖ ≤ dr) (hd₂ : ∀ x, ‖M3.traceDriftOn S t G₂ 𝒮 x‖ ≤ dr)
    (hσ1 : c⁻¹ * Qb ≤ σ) (hσ2 : (1 - s') * (64 * aN) ≤ σ) (hδ1 : c⁻¹ * dr ≤ δ)
    (hδ2 : (1 - s') * (64 * (r + (s' - t) * (8 * aN ^ 2))) ≤ δ) :
    (IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)) ∧
        IsUnit (1 - ((s' - t : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂))) ∧
      (cnorm (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂)) ≤ 64 * aN ∧
        ‖∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ 64 * (r + (s' - t) * (8 * aN ^ 2))) ∧
      (cnorm (onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G₁ G₂)) ≤ 4 * β ^ 2 * σ ∧
        ‖∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b‖ ≤ 4 * β ^ 2 * δ + 3 * β * σ ^ 2) := by
  have hδ0 : 0 ≤ s' - t := sub_nonneg.2 hts
  have hτ0 : 0 ≤ 1 - s' := sub_nonneg.2 hs1
  obtain ⟨hu1, hu2, hf1, hf2, hY⟩ := continuation_facts (ε := ε) hSn hδ0 hH hδH hK hX (hε.trans (by norm_num))
  have h1 := cnorm_contNoise_le (t := t) (𝒮 := 𝒮) hf1 hf2 hN
  have h2 := norm_contDrift_le hS0 hsymm hSn hts hf1 hf2 hN hres
  refine ⟨⟨hu1, hu2⟩, ⟨h1, h2⟩, ?_⟩
  obtain ⟨hκ, hα⟩ := kappa_alpha_bounds hτ0 hc hΔ hv hv1
  obtain ⟨hT, hT1⟩ := norm_transformT_le hc hεc hκ hdist
  have hU : ‖facU S (cplx Q₀) (1 - s') Δ vStar (M7.contPoint S t s' G₁ G₂)‖ ≤ 2 := by
    have h3 := norm_add_le_of_le (norm_one_le (Λ := Λ)) (norm_mul_le_mul hSn hT1)
    refine h3.trans (le_of_eq (by norm_num))
  have hτY : (1 - s') * ‖continuation S (s' - t) (twoRes G₁ G₂)‖ ≤ 9 := by
    refine (mul_le_mul_of_nonneg_left hY hτ0).trans ?_
    linear_combination 9 * hτH
  have hB : ‖facB S (1 - s') (M7.contPoint S t s' G₁ G₂)‖ ≤ 10 := by
    have h3 : ‖((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) (twoRes G₁ G₂) * cplx S)‖ ≤ 9 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
      have h4 := norm_mul_le_mul (le_refl ‖continuation S (s' - t) (twoRes G₁ G₂)‖) hSn
      rw [mul_one] at h4
      exact (mul_le_mul_of_nonneg_left h4 hτ0).trans hτY
    exact (norm_sub_le_of_le (norm_one_le (Λ := Λ)) h3).trans (le_of_eq (by norm_num))
  have haN : 0 ≤ aN := (cnorm_nonneg _).trans hN
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hq : ∀ x, ∑ ι, ‖onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι x‖ ^ 2 ≤ Qb ^ 2 := fun x =>
    sum_norm_sq_traceGapNoise_le x (htr₁ x) (htr₂ x)
  obtain ⟨hT₁, hD⟩ := transform_facts hQ0 hQrow hQn hQt hc hκ hQb hq
  have hdv : ∀ x, ‖(∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b) x‖ ≤ dr := fun x =>
    norm_traceGapDrift_le x (hd₁ x) (hd₂ x)
  obtain ⟨hdT, hdD⟩ := transform_drift hQ0 hQrow hQn hQt hc hκ hdr hdv
  have hB₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι * cplx S)) ≤ σ := by
    rw [cnorm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ0) hσ2
    have h3 := cnorm_right_le hSn h1 norm_one_le
    rwa [mul_one] at h3
  have hdB : ‖((1 - s' : ℝ) : ℂ) • ((∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b) * cplx S)‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ0) hδ2
    have h3 := norm_mul_le_mul h2 hSn
    rwa [mul_one] at h3
  have hβ' : (10 : ℝ) ≤ β := le_trans (by norm_num) hβ
  have h2β : (2 : ℝ) ≤ β := le_trans (by norm_num) hβ'
  exact centred_bounds (β := β) rfl hSn (le_trans one_le_two h2β) (hU.trans h2β) (hB.trans hβ') (hT.trans h2β)
    (hα.trans hβα) (hT₁.trans hσ1) (hD.trans hσ1) hB₁ (hdT.trans hδ1) (hdD.trans hδ1) hdB

/-- Steps 1-3 at one time for `𝒞_{τ'}`, at a real conjugate pair. -/
lemma time_bounds_real {S Q₀ : Matrix Λ Λ ℝ} (hSn : ‖cplx S‖ ≤ 1) (hQ0 : ∀ x y, 0 ≤ Q₀ x y)
    (hQrow : ∀ x, ∑ y, Q₀ x y = 1) (hQn : ‖cplx Q₀‖ ≤ 1) (hQt : (cplx Q₀)ᵀ = cplx Q₀) {t s' ε c : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1) (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) (hε : ε ≤ 1 / 256)
    (hε0 : 0 ≤ ε) (hc : 0 < c) (hεc : ε ≤ c) {Δ vStar : ℂ} (hΔ : 0 ≤ Δ.re) (hv : c ≤ vStar.re) (hv1 : ‖vStar‖ ≤ 1)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hK : ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹)
    (hX : ‖twoRes G₁ G₂ - walkKernel S t 1 1‖ ≤ ε * (1 - t)⁻¹)
    (hdist : ‖Matrix.diagonal (fun x => traceGap (siteTraces G₁) (siteTraces G₂) x - vStar) * cplx Q₀‖ ≤ ε)
    {𝒮 : Finset (Root Λ)} {aN r Qb dr σ δ β : ℝ} (hβ : 300 ≤ β)
    (hN : cnorm (onRoots 𝒮 (M7.contNoise S t s' G₁ G₂)) ≤ 64 * aN)
    (hres : ‖∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ 64 * (r + (s' - t) * (8 * aN ^ 2)))
    (hY : ‖continuation S (s' - t) (twoRes G₁ G₂)‖ * (1 - s') ≤ 9) (hQb : 0 ≤ Qb)
    (htr₁ : ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₁ (direction S ι)) ι x‖ ^ 2 ≤ Qb ^ 2)
    (htr₂ : ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2 ≤ Qb ^ 2)
    (hdr : 0 ≤ dr) (hd₁ : ∀ x, ‖M3.traceDriftOn S t G₁ 𝒮 x‖ ≤ dr) (hd₂ : ∀ x, ‖M3.traceDriftOn S t G₂ 𝒮 x‖ ≤ dr)
    (hσ1 : c⁻¹ * Qb ≤ σ) (hσ2 : (1 - s') * (64 * aN) ≤ σ) (hδ1 : c⁻¹ * dr ≤ δ)
    (hδ2 : (1 - s') * (64 * (r + (s' - t) * (8 * aN ^ 2))) ≤ δ) :
    IsUnit (facM S (1 - s') (M7.contPoint S t s' G₁ G₂)) ∧
      cnorm (onRoots 𝒮 (M7.comparisonNoise S (cplx Q₀) Δ vStar t s' G₁ G₂)) ≤ 3 * β ^ 4 * σ ∧
        ‖∑ b ∈ 𝒮, M7.comparisonRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b‖ ≤ 3 * β ^ 4 * δ + 4 * β ^ 5 * σ ^ 2 := by
  have hτ0 : 0 ≤ 1 - s' := sub_nonneg.2 hs1.le
  obtain ⟨hMu, hMi⟩ := transfer_inverse_bounds hSn ht hts hs1 hδH hX hK hε hε0
  have eM : facM S (1 - s') (M7.contPoint S t s' G₁ G₂) =
      1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) (twoRes G₁ G₂) * (1 - cplx S)) := rfl
  rw [← eM] at hMu hMi
  refine ⟨hMu, ?_⟩
  obtain ⟨hκ, -⟩ := kappa_alpha_bounds hτ0 hc hΔ hv hv1
  obtain ⟨hT, -⟩ := norm_transformT_le hc hεc hκ hdist
  set p := M7.contPoint S t s' G₁ G₂ with hp
  have hS1 : ‖1 - cplx S‖ ≤ 2 :=
    (norm_sub_le_of_le (norm_one_le (Λ := Λ)) hSn).trans (le_of_eq (by norm_num))
  have hτY : ‖((1 - s' : ℝ) : ℂ) • Matrix.of p.2‖ ≤ 9 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_comm]
    exact hY
  have hRY : ‖(facM S (1 - s') p)⁻¹ * (((1 - s' : ℝ) : ℂ) • Matrix.of p.2)‖ ≤ 18 :=
    (norm_mul_le_mul hMi hτY).trans (le_of_eq (by norm_num))
  have eF : facF S (1 - s') p = 1 - (facM S (1 - s') p)⁻¹ * (((1 - s' : ℝ) : ℂ) • Matrix.of p.2) := rfl
  have hF : ‖facF S (1 - s') p‖ ≤ 19 := by
    rw [eF]
    exact (norm_sub_le_of_le (norm_one_le (Λ := Λ)) hRY).trans (le_of_eq (by norm_num))
  have hZ : ‖1 - (1 - cplx S) * ((facM S (1 - s') p)⁻¹ * (((1 - s' : ℝ) : ℂ) • Matrix.of p.2))‖ ≤ 37 :=
    (norm_sub_le_of_le (norm_one_le (Λ := Λ)) (norm_mul_le_mul hS1 hRY)).trans (le_of_eq (by norm_num))
  have hW : ‖(1 - cplx S) * (facM S (1 - s') p)⁻¹‖ ≤ 4 :=
    (norm_mul_le_mul hS1 hMi).trans (le_of_eq (by norm_num))
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hq : ∀ x, ∑ ι, ‖onRoots 𝒮 (M7.traceGapNoise S t G₁ G₂) ι x‖ ^ 2 ≤ Qb ^ 2 := fun x =>
    sum_norm_sq_traceGapNoise_le x (htr₁ x) (htr₂ x)
  obtain ⟨hT₁, -⟩ := transform_facts hQ0 hQrow hQn hQt hc hκ hQb hq
  have hdv : ∀ x, ‖(∑ b ∈ 𝒮, M7.traceGapRootDrift S t G₁ G₂ b) x‖ ≤ dr := fun x =>
    norm_traceGapDrift_le x (hd₁ x) (hd₂ x)
  obtain ⟨hdT, -⟩ := transform_drift hQ0 hQrow hQn hQt hc hκ hdr hdv
  have hN₁ : cnorm (fun ι => ((1 - s' : ℝ) : ℂ) • onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι) ≤ σ := by
    rw [cnorm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    exact (mul_le_mul_of_nonneg_left hN hτ0).trans hσ2
  have hdN : ‖((1 - s' : ℝ) : ℂ) • ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    exact (mul_le_mul_of_nonneg_left hres hτ0).trans hδ2
  have h19 : (19 : ℝ) ≤ β := le_trans (by norm_num) hβ
  exact comparison_bounds (β := β) rfl (le_trans (by norm_num) hβ) hMu (hMi.trans (le_trans (by norm_num) h19))
    (hF.trans h19) (hZ.trans (le_trans (by norm_num) hβ)) (hW.trans (le_trans (by norm_num) h19))
    (hT.trans (le_trans (by norm_num) h19)) (hT₁.trans hσ1) hN₁ (hdT.trans hδ1) hdN

end QD.Lib.TimeBounds
