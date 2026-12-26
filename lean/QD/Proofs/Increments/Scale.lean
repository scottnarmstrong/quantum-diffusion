module

public import QD.Defs.M3.Columns
public import QD.Lib.TimeBounds

/-!
# The scales of proposition 7.1 at one time (proof of Proposition 7.1)

With `h² = (1 - t + η)⁻¹` and `h₀ ≤ h ≤ 2h₀`, the variances and drifts of the three processes are at most
`K R^{2000} υ_* h₀²`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Increments

open QD.Lib.TransformLine QD.Lib.Coeff QD.Lib.TimeBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cut-off `β` for the factors of `C°` and `𝒞`. -/
@[expose] noncomputable def betaC (c : ℝ) : ℝ := 301 + c⁻¹

/-- The constant of the noise of `v` and `𝒴`. -/
@[expose] noncomputable def noiseC (CN CT c : ℝ) : ℝ := c⁻¹ * CT + 64 * √CN

/-- The constant of the drift of `v` and `𝒴`. -/
@[expose] noncomputable def driftC (CN CR CD c : ℝ) : ℝ := c⁻¹ * CD + 64 * (CR + 8 * CN)

/-- The constant of the variances and the drifts of the three processes. -/
@[expose] noncomputable def sizeC (CN CR CT CD c : ℝ) : ℝ :=
  4096 * 64 * CN + 1024 * (CR + 8 * CN) +
    4 * (16 * betaC c ^ 4 * noiseC CN CT c ^ 2 + 9 * betaC c ^ 8 * noiseC CN CT c ^ 2 +
      4 * betaC c ^ 2 * driftC CN CR CD c + 3 * betaC c * noiseC CN CT c ^ 2 +
      3 * betaC c ^ 4 * driftC CN CR CD c + 4 * betaC c ^ 5 * noiseC CN CT c ^ 2)

lemma sizeC_facts {CN CR CT CD c : ℝ} (hCN : 0 < CN) (hCR : 0 < CR) (hCD : 0 < CD) (hc : 0 < c) :
    0 < sizeC CN CR CT CD c ∧ 4096 * 64 * CN ≤ sizeC CN CR CT CD c ∧ 1024 * (CR + 8 * CN) ≤ sizeC CN CR CT CD c ∧
      4 * (16 * betaC c ^ 4 * noiseC CN CT c ^ 2) ≤ sizeC CN CR CT CD c ∧
      4 * (9 * betaC c ^ 8 * noiseC CN CT c ^ 2) ≤ sizeC CN CR CT CD c ∧
      4 * (4 * betaC c ^ 2 * driftC CN CR CD c + 3 * betaC c * noiseC CN CT c ^ 2) ≤ sizeC CN CR CT CD c ∧
      4 * (3 * betaC c ^ 4 * driftC CN CR CD c + 4 * betaC c ^ 5 * noiseC CN CT c ^ 2) ≤ sizeC CN CR CT CD c := by
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hβ : 0 < betaC c := by unfold betaC; linarith
  have hd : 0 < driftC CN CR CD c := by
    unfold driftC
    have := mul_nonneg hc1 hCD.le
    linarith
  unfold sizeC
  have h1 : 0 ≤ 16 * betaC c ^ 4 * noiseC CN CT c ^ 2 := by positivity
  have h2 : 0 ≤ 9 * betaC c ^ 8 * noiseC CN CT c ^ 2 := by positivity
  have h3 : 0 ≤ 4 * betaC c ^ 2 * driftC CN CR CD c := by positivity
  have h4 : 0 ≤ 3 * betaC c * noiseC CN CT c ^ 2 := by positivity
  have h5 : 0 ≤ 3 * betaC c ^ 4 * driftC CN CR CD c := by positivity
  have h6 : 0 ≤ 4 * betaC c ^ 5 * noiseC CN CT c ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A bound `a R^p υ h²` is at most `K R^{2000} υ_* h₀²`. -/
lemma le_size {a K R υ υs h h₀ x : ℝ} {p : ℕ} (hx : x ≤ a * R ^ p * υ * h ^ 2) (ha : 0 ≤ a) (haK : 4 * a ≤ K)
    (hR : 1 ≤ R) (hp : p ≤ 2000) (hυ : 0 ≤ υ) (hυs : υ ≤ υs) (hh : 0 ≤ h) (h2 : h ≤ 2 * h₀) :
    x ≤ K * R ^ 2000 * υs * h₀ ^ 2 := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h1 : h ^ 2 ≤ 4 * h₀ ^ 2 := by
    have := pow_le_pow_left₀ hh h2 2
    linear_combination this
  have hυs0 : 0 ≤ υs := hυ.trans hυs
  refine hx.trans ?_
  have h3 : a * R ^ p * υ * h ^ 2 ≤ a * R ^ 2000 * υs * (4 * h₀ ^ 2) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hp) ha) hυs hυ ?_) h1
      (sq_nonneg _) ?_
    · exact mul_nonneg ha (pow_nonneg hR0 _)
    · exact mul_nonneg (mul_nonneg ha (pow_nonneg hR0 _)) hυs0
  refine h3.trans ?_
  have h4 : 0 ≤ R ^ 2000 * υs * h₀ ^ 2 := mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hυs0) (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_right haK h4
  linear_combination h5

/-- The noise of the pair over a set of roots from Lemma 7.7. -/
lemma cnorm_onRoots_of_forms {𝒮 : Finset (Root Λ)} {X : CubeDirection Λ M → Matrix Λ Λ ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ D : Finset (CubeDirection Λ M), ∀ f : Λ → ℂ,
      ∑ ι ∈ D, (M3.euclidNormSq (X ι *ᵥ f) + M3.euclidNormSq ((X ι)ᵀ *ᵥ f)) ≤ C * M3.euclidNormSq f) :
    cnorm (onRoots 𝒮 X) ≤ √C := by
  classical
  have h0 : ∀ v : Λ → ℂ, 0 ≤ M3.euclidNormSq v := fun v => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ (F : Matrix Λ Λ ℂ → Matrix Λ Λ ℂ), F 0 = 0 → ∀ v : Λ → ℂ,
      (∀ ι, M3.euclidNormSq (F (X ι) *ᵥ v) ≤
        M3.euclidNormSq (X ι *ᵥ v) + M3.euclidNormSq ((X ι)ᵀ *ᵥ v)) →
      ∑ ι, M3.euclidNormSq (F (onRoots 𝒮 X ι) *ᵥ v) ≤ C * M3.euclidNormSq v := by
    intro F hF v hle
    refine le_trans ?_ (h (Finset.univ.filter fun ι => ι.root ∈ 𝒮) v)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ι _ => ?_
    unfold onRoots
    split_ifs
    · exact hle ι
    · rw [hF, Matrix.zero_mulVec]
      simp [M3.euclidNormSq]
  exact cnorm_le_of_forms hC
    (fun v => key (fun Z => Z) rfl v fun ι => le_add_of_nonneg_right (h0 _))
    (fun v => key (fun Z => Zᵀ) Matrix.transpose_zero v fun ι => le_add_of_nonneg_left (h0 _))

/-- The trace coefficients over a set of roots from Lemma 7.3. -/
lemma sum_sq_onRoots_of_sqrt {𝒮 : Finset (Root Λ)} {f : CubeDirection Λ M → Λ → ℂ} {b : ℝ} (hb : 0 ≤ b) (x : Λ)
    (h : ∀ r ∈ 𝒮, √(∑ r' ∈ 𝒮, ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = r'), ‖f ι x‖ ^ 2) ≤ b) :
    ∑ ι, ‖onRoots 𝒮 f ι x‖ ^ 2 ≤ b ^ 2 := by
  have e : ∑ ι, ‖onRoots 𝒮 f ι x‖ ^ 2 =
      ∑ r' ∈ 𝒮, ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = r'), ‖f ι x‖ ^ 2 := by
    have h1 := sum_directionSet 𝒮 (fun ι : CubeDirection Λ M => ‖f ι x‖ ^ 2)
    unfold M7.directionSet at h1
    rw [h1]
    refine Finset.sum_congr rfl fun ι _ => ?_
    unfold onRoots
    split_ifs
    · rfl
    · simp
  rw [e]
  rcases 𝒮.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
  · rw [h0, Finset.sum_empty]
    exact sq_nonneg b
  exact (Real.sqrt_le_left hb).1 (h r hr)

/-- The variances and drifts of `𝒴` and `C°` (and `𝒞`) at one time in the scale `h₀`. -/
lemma scaled_bounds {S Q₀ : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hSn : ‖cplx S‖ ≤ 1) (hQ0 : ∀ x y, 0 ≤ Q₀ x y) (hQrow : ∀ x, ∑ y, Q₀ x y = 1) (hQn : ‖cplx Q₀‖ ≤ 1)
    (hQt : (cplx Q₀)ᵀ = cplx Q₀) {t s' η ε c R υ υs h h₀ CN CR CT CD : ℝ} (ht : 0 ≤ t) (hts : t ≤ s')
    (hs1 : s' ≤ 1) (hη : 0 ≤ η) (hpos : 0 < 1 - t + η) (hδH : (s' - t) * (1 - t + η)⁻¹ ≤ 3 / 4)
    (hh : h ^ 2 = (1 - t + η)⁻¹) (hh0 : 0 < h) (h₀0 : 0 < h₀) (h2 : h ≤ 2 * h₀) (hR : 1 ≤ R)
    (hυ : 0 < υ) (hυs : υ ≤ υs) (hυ1 : υs ≤ 1) (hCN : 0 < CN) (hCR : 0 < CR) (hCT : 0 < CT) (hCD : 0 < CD)
    (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) (hc : 0 < c) (hεc : ε ≤ c)
    {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : Matrix Λ Λ ℂ} (hK : ‖K‖ ≤ (1 - t + η)⁻¹)
    (hX : ‖twoRes G₁ G₂ - K‖ ≤ ε * (1 - t + η)⁻¹)
    (hN : ∀ D : Finset (CubeDirection Λ M), ∀ f : Λ → ℂ,
      ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S t G₁ G₂ ι *ᵥ f) + M3.euclidNormSq ((pairNoise S t G₁ G₂ ι)ᵀ *ᵥ f)) ≤
        CN * R ^ 12 * υ * h ^ 6 * M3.euclidNormSq f)
    (hres : ∀ 𝒮 : Finset (Root Λ), ‖M3.residualDrift S t G₁ G₂ 𝒮‖ ≤ CR * R ^ 1000 * υ * h ^ 4)
    (htr₁ : ∀ 𝒮 : Finset (Root Λ), ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₁ (direction S ι)) ι x‖ ^ 2 ≤
      (CT * R ^ 30 * υ * h) ^ 2)
    (htr₂ : ∀ 𝒮 : Finset (Root Λ), ∀ x, ∑ ι, ‖onRoots 𝒮 (fun ι => traceCoeff S t G₂ (direction S ι)) ι x‖ ^ 2 ≤
      (CT * R ^ 30 * υ * h) ^ 2)
    (hd₁ : ∀ 𝒮 : Finset (Root Λ), ∀ x, ‖M3.traceDriftOn S t G₁ 𝒮 x‖ ≤ CD * R ^ 140 * υ * h ^ 2)
    (hd₂ : ∀ 𝒮 : Finset (Root Λ), ∀ x, ‖M3.traceDriftOn S t G₂ 𝒮 x‖ ≤ CD * R ^ 140 * υ * h ^ 2)
    (𝒮 : Finset (Root Λ)) :
    (IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)) ∧
        IsUnit (1 - ((s' - t : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂))) ∧
      (familyVariance (onRoots 𝒮 (fun ι => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s' G₁ G₂ ι)) ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2 ∧
        ‖(((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • ∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2) ∧
      ∀ Δ vStar : ℂ, 0 ≤ Δ.re → c ≤ vStar.re → ‖vStar‖ ≤ 1 →
        ‖Matrix.diagonal (fun x => traceGap (siteTraces G₁) (siteTraces G₂) x - vStar) * cplx Q₀‖ ≤ ε →
      (familyVariance (onRoots 𝒮 (M7.centredCircNoise S (cplx Q₀) Δ vStar t s' G₁ G₂)) ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2 ∧
        ‖∑ b ∈ 𝒮, M7.centredCircRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b‖ ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2) ∧
      (η = 0 → s' < 1 → ‖K - walkKernel S t 1 1‖ = 0 → ‖walkKernel S t 1 1‖ ≤ (1 - t)⁻¹ →
        IsUnit (facM S (1 - s') (M7.contPoint S t s' G₁ G₂)) ∧
        familyVariance (onRoots 𝒮 (M7.comparisonNoise S (cplx Q₀) Δ vStar t s' G₁ G₂)) ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2 ∧
        ‖∑ b ∈ 𝒮, M7.comparisonRootDrift S (cplx Q₀) Δ vStar t s' G₁ G₂ b‖ ≤
          sizeC CN CR CT CD c * R ^ 2000 * υs * h₀ ^ 2) := by
  obtain ⟨hK0, hKY, hKYd, hKC, hKR, hKCd, hKRd⟩ := sizeC_facts hCN hCR hCD hc
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hυ1' : υ ≤ 1 := hυs.trans hυ1
  have hτ0 : 0 ≤ 1 - s' := sub_nonneg.2 hs1
  have hδ0 : 0 ≤ s' - t := sub_nonneg.2 hts
  have hH0 : (0 : ℝ) ≤ (1 - t + η)⁻¹ := inv_nonneg.2 hpos.le
  have hτH : (1 - s') * (1 - t + η)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hpos]
    linarith
  have hτh : (1 - s') * h ^ 2 ≤ 1 := by rw [hh]; exact hτH
  have hδh : (s' - t) * h ^ 2 ≤ 1 := by
    rw [hh]
    exact hδH.trans (by norm_num)
  have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hsυ : υ ≤ √υ := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsq : √υ ^ 2 = υ := Real.sq_sqrt hυ.le
  set aN := √(CN * R ^ 12 * υ * h ^ 6) with haNdef
  have haNsq : aN ^ 2 = CN * R ^ 12 * υ * h ^ 6 := Real.sq_sqrt (by positivity)
  have haNe : aN = √CN * R ^ 6 * √υ * h ^ 3 := by
    rw [haNdef]
    have e : CN * R ^ 12 * υ * h ^ 6 = (√CN * R ^ 6 * √υ * h ^ 3) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCN.le, hsq]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  have haN0 : 0 ≤ aN := Real.sqrt_nonneg _
  have hNc : cnorm (onRoots 𝒮 (pairNoise S t G₁ G₂)) ≤ aN :=
    cnorm_onRoots_of_forms (by positivity) hN
  set r := CR * R ^ 1000 * υ * h ^ 4 with hrdef
  set Qb := CT * R ^ 30 * υ * h with hQbdef
  set dr := CD * R ^ 140 * υ * h ^ 2 with hdrdef
  set σ := noiseC CN CT c * R ^ 30 * √υ * h with hσdef
  set δ := driftC CN CR CD c * R ^ 1000 * υ * h ^ 2 with hδdef
  have hQb : 0 ≤ Qb := by positivity
  have hdr : 0 ≤ dr := by positivity
  have hR30 : R ^ 6 ≤ R ^ 30 := pow_le_pow_right₀ hR (by norm_num)
  have hR140 : R ^ 140 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
  have hR12 : R ^ 12 ≤ R ^ 1000 := pow_le_pow_right₀ hR (by norm_num)
  have hσ1 : c⁻¹ * Qb ≤ σ := by
    have h3 : CT * R ^ 30 * υ * h ≤ CT * R ^ 30 * √υ * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsυ (by positivity)) hh0.le
    have h4 : 0 ≤ 64 * √CN * R ^ 30 * √υ * h := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 hc1
    rw [hσdef, hQbdef]
    unfold noiseC
    linear_combination h5 + h4
  have hσ2 : (1 - s') * (64 * aN) ≤ σ := by
    have e : (1 - s') * (64 * aN) = 64 * √CN * R ^ 6 * √υ * h * ((1 - s') * h ^ 2) := by
      rw [haNe]
      ring
    have h3 : 64 * √CN * R ^ 6 * √υ * h * ((1 - s') * h ^ 2) ≤ 64 * √CN * R ^ 30 * √υ * h :=
      (mul_le_of_le_one_right (by positivity) hτh).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR30 (by positivity)) (Real.sqrt_nonneg _)) hh0.le)
    have h4 : 0 ≤ c⁻¹ * CT * R ^ 30 * √υ * h := by positivity
    rw [e, hσdef]
    unfold noiseC
    linear_combination h3 + h4
  have hδ1 : c⁻¹ * dr ≤ δ := by
    have h3 : CD * R ^ 140 * υ * h ^ 2 ≤ CD * R ^ 1000 * υ * h ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR140 hCD.le) hυ.le)
        (sq_nonneg _)
    have h4 : 0 ≤ 64 * (CR + 8 * CN) * R ^ 1000 * υ * h ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 hc1
    rw [hδdef, hdrdef]
    unfold driftC
    linear_combination h5 + h4
  -- the drift of `𝒴`
  have hdY : r + (s' - t) * (8 * aN ^ 2) ≤ (CR + 8 * CN) * R ^ 1000 * υ * h ^ 4 := by
    have e : (s' - t) * (8 * aN ^ 2) = 8 * CN * R ^ 12 * υ * h ^ 4 * ((s' - t) * h ^ 2) := by
      rw [haNsq]
      ring
    have h3 : 8 * CN * R ^ 12 * υ * h ^ 4 * ((s' - t) * h ^ 2) ≤ 8 * CN * R ^ 1000 * υ * h ^ 4 :=
      (mul_le_of_le_one_right (by positivity) hδh).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR12 (by positivity)) hυ.le) (by positivity))
    rw [e, hrdef]
    linear_combination h3
  have hδ2 : (1 - s') * (64 * (r + (s' - t) * (8 * aN ^ 2))) ≤ δ := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdY (by norm_num : (0 : ℝ) ≤ 64)) hτ0
    have e : (1 - s') * (64 * ((CR + 8 * CN) * R ^ 1000 * υ * h ^ 4)) =
        64 * (CR + 8 * CN) * R ^ 1000 * υ * h ^ 2 * ((1 - s') * h ^ 2) := by ring
    have h4 : 64 * (CR + 8 * CN) * R ^ 1000 * υ * h ^ 2 * ((1 - s') * h ^ 2) ≤
        64 * (CR + 8 * CN) * R ^ 1000 * υ * h ^ 2 := mul_le_of_le_one_right (by positivity) hτh
    have h5 : 0 ≤ c⁻¹ * CD * R ^ 1000 * υ * h ^ 2 := by positivity
    rw [hδdef]
    unfold driftC
    linear_combination h3 + e.le + h4 + h5
  have hβ : (300 : ℝ) ≤ betaC c := by unfold betaC; linarith
  have hβα : 1 + c⁻¹ ≤ betaC c := by unfold betaC; linarith
  have hβ0 : 0 ≤ betaC c := le_trans (by norm_num) hβ
  obtain ⟨hu1, hu2, hf1, hf2, hYc⟩ := continuation_facts (ε := ε) hSn hδ0 hH0 hδH hK hX (hε.trans (by norm_num))
  have hY1 := cnorm_contNoise_le (t := t) (𝒮 := 𝒮) hf1 hf2 hNc
  have hY2 := norm_contDrift_le hS0 hsymm hSn hts hf1 hf2 hNc (hres 𝒮)
  have hσsq : σ ^ 2 = noiseC CN CT c ^ 2 * R ^ 60 * υ * h ^ 2 := by
    rw [hσdef, mul_pow, mul_pow, mul_pow, hsq]
    ring
  have hnoise0 : 0 ≤ noiseC CN CT c ^ 2 := sq_nonneg _
  have hdrift0 : 0 ≤ driftC CN CR CD c := by
    unfold driftC
    positivity
  have hh₀2 : (h₀ ^ 2)⁻¹ * h₀ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ h₀0.ne')
  have h6 : h ^ 6 ≤ 64 * h₀ ^ 6 := by
    have := pow_le_pow_left₀ hh0.le h2 6
    linear_combination this
  have h4 : h ^ 4 ≤ 16 * h₀ ^ 4 := by
    have := pow_le_pow_left₀ hh0.le h2 4
    linear_combination this
  have hυs0 : 0 ≤ υs := hυ.le.trans hυs
  have hpow : ∀ p : ℕ, p ≤ 2000 → R ^ p * υ ≤ R ^ 2000 * υs := fun p hp =>
    mul_le_mul (pow_le_pow_right₀ hR hp) hυs hυ.le (pow_nonneg hR0 _)
  have hinv0 : 0 ≤ (h₀ ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hz : ‖(((h₀ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (h₀ ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0]
  refine ⟨⟨hu1, hu2⟩, ⟨?_, ?_⟩, fun Δ vStar hΔ hv hv1 hdist => ?_⟩
  · have e : onRoots 𝒮 (fun ι => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s' G₁ G₂ ι) =
        fun ι => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • onRoots 𝒮 (M7.contNoise S t s' G₁ G₂) ι := by
      funext ι
      unfold onRoots
      split_ifs
      · rfl
      · rw [smul_zero]
    have h3 : cnorm (onRoots 𝒮 (fun ι => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s' G₁ G₂ ι)) ≤
        (h₀ ^ 2)⁻¹ * (64 * aN) := by
      rw [e, cnorm_smul, hz]
      exact mul_le_mul_of_nonneg_left hY1 hinv0
    refine (familyVariance_le_of_cnorm h3).trans ?_
    have h5 : ((h₀ ^ 2)⁻¹ * (64 * aN)) ^ 2 ≤ 4096 * 64 * CN * (R ^ 12 * υ) * h₀ ^ 2 := by
      have e1 : ((h₀ ^ 2)⁻¹ * (64 * aN)) ^ 2 = ((h₀ ^ 2)⁻¹) ^ 2 * (4096 * CN * (R ^ 12 * υ) * h ^ 6) := by
        rw [mul_pow, mul_pow, haNsq]
        ring
      have e2 : ((h₀ ^ 2)⁻¹) ^ 2 * (4096 * CN * (R ^ 12 * υ) * (64 * h₀ ^ 6)) =
          4096 * 64 * CN * (R ^ 12 * υ) * h₀ ^ 2 * ((h₀ ^ 2)⁻¹ * h₀ ^ 2) ^ 2 := by ring
      rw [hh₀2, one_pow, mul_one] at e2
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by positivity)) (sq_nonneg _)
    refine h5.trans ?_
    have h7 := mul_le_mul hKY (hpow 12 (by norm_num)) (by positivity) hK0.le
    refine (mul_le_mul_of_nonneg_right h7 (sq_nonneg h₀)).trans (le_of_eq ?_)
    ring
  · rw [norm_smul, hz]
    have h3 : ‖∑ b ∈ 𝒮, M7.contRootDrift S t s' G₁ G₂ b‖ ≤ 64 * ((CR + 8 * CN) * R ^ 1000 * υ * (16 * h₀ ^ 4)) :=
      hY2.trans (mul_le_mul_of_nonneg_left (hdY.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (by norm_num))
    have e2 : (h₀ ^ 2)⁻¹ * (64 * ((CR + 8 * CN) * R ^ 1000 * υ * (16 * h₀ ^ 4))) =
        1024 * (CR + 8 * CN) * (R ^ 1000 * υ) * h₀ ^ 2 * ((h₀ ^ 2)⁻¹ * h₀ ^ 2) := by ring
    rw [hh₀2, mul_one] at e2
    refine (mul_le_mul_of_nonneg_left h3 hinv0).trans (e2.le.trans ?_)
    have h7 := mul_le_mul hKYd (hpow 1000 (by norm_num)) (by positivity) hK0.le
    refine (mul_le_mul_of_nonneg_right h7 (sq_nonneg h₀)).trans (le_of_eq ?_)
    ring
  obtain ⟨-, -, hC1, hC2⟩ := time_bounds hS0 hsymm hSn hQ0 hQrow hQn hQt hts hs1 hH0 hδH hτH hε hc hεc
    hΔ hv hv1 hK hX hdist hβ hβα hNc (hres 𝒮) hQb (htr₁ 𝒮) (htr₂ 𝒮) hdr (hd₁ 𝒮) (hd₂ 𝒮) hσ1 hσ2 hδ1 hδ2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (familyVariance_le_of_cnorm hC1).trans ?_
    refine le_size (a := 16 * betaC c ^ 4 * noiseC CN CT c ^ 2) (p := 60) (le_of_eq ?_) (by positivity) hKC hR
      (by norm_num) hυ.le hυs hh0.le h2
    rw [mul_pow, hσsq]
    ring
  · refine le_size (a := 4 * betaC c ^ 2 * driftC CN CR CD c + 3 * betaC c * noiseC CN CT c ^ 2) (p := 1000)
      (hC2.trans ?_) (by positivity) hKCd hR (by norm_num) hυ.le hυs hh0.le h2
    have h3 : noiseC CN CT c ^ 2 * R ^ 60 * υ * h ^ 2 ≤ noiseC CN CT c ^ 2 * R ^ 1000 * υ * h ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (by norm_num)) hnoise0) hυ.le) (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hβ0)
    rw [hσsq, hδdef]
    linear_combination h5
  · intro hη0 hs2 hKK hKw
    have eK : K = walkKernel S t 1 1 := sub_eq_zero.1 (norm_eq_zero.1 hKK)
    have h1t : 1 - t + η = 1 - t := by rw [hη0, add_zero]
    have hτY : ‖continuation S (s' - t) (twoRes G₁ G₂)‖ * (1 - s') ≤ 9 := by
      refine (mul_le_mul_of_nonneg_right hYc hτ0).trans ?_
      linear_combination 9 * hτH
    obtain ⟨hM, hR1, hR2⟩ := time_bounds_real (ε := ε) hSn hQ0 hQrow hQn hQt ht hts hs2 (h1t ▸ hδH) hε hε0 hc hεc hΔ
      hv hv1 hKw (by rw [← eK, ← h1t]; exact hX) hdist hβ hY1 hY2 hτY hQb (htr₁ 𝒮) (htr₂ 𝒮) hdr (hd₁ 𝒮) (hd₂ 𝒮)
      hσ1 hσ2 hδ1 hδ2
    refine ⟨hM, ?_, ?_⟩
    · refine (familyVariance_le_of_cnorm hR1).trans ?_
      refine le_size (a := 9 * betaC c ^ 8 * noiseC CN CT c ^ 2) (p := 60) (le_of_eq ?_) (by positivity) hKR hR
        (by norm_num) hυ.le hυs hh0.le h2
      rw [mul_pow, hσsq]
      ring
    · refine le_size (a := 3 * betaC c ^ 4 * driftC CN CR CD c + 4 * betaC c ^ 5 * noiseC CN CT c ^ 2) (p := 1000)
        (hR2.trans ?_) (by positivity) hKRd hR (by norm_num) hυ.le hυs hh0.le h2
      have h3 : noiseC CN CT c ^ 2 * R ^ 60 * υ * h ^ 2 ≤ noiseC CN CT c ^ 2 * R ^ 1000 * υ * h ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hR (by norm_num)) hnoise0) hυ.le) (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hβ0 5))
      rw [hσsq, hδdef]
      linear_combination h5

end QD.Increments
