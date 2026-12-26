module

public import QD.Statements.M5.M5Minors
public import QD.Statements.M5.M5Block
public import QD.Statements.M5.M5Groups
public import QD.Statements.M5.M5Polynomial
public import QD.Statements.M5.Multiaffine
public import QD.Statements.M5.Products
public import QD.Statements.M5.M5ChoicesClaim
public import QD.Statements.M5.M5GaussianClaim
public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Statements.M5.M5MatchingClaim
public import QD.Statements.M5.M5SumClaim
public import QD.Proofs.M5Minors.Noise
public import QD.Proofs.M5Minors.Ratio
public import QD.Lib.MinorTools

/-!
# Proof of Proposition 9.1 (Gaussian minors)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5Minors

open QD.Lib.VarsigmaCont QD.Lib.GaussMatrix QD.Lib.MinorTools

/-- `x ≤ 2 + x^8 + p^{-8}`-type bound used for the ratio. -/
lemma ratio_pow_le (R v p : ℝ≥0∞) (h : R ≤ (v / p) ^ (2 : ℝ)) {w : ℝ≥0∞} (hv : v ^ (1 / 8 : ℝ) ≤ w) :
    R ^ (1 / 64 : ℝ) ≤ 3 + w + p ^ (-(1 / 4) : ℝ) := by
  have mono : ∀ t : ℝ≥0∞, t ^ (1 / 16 : ℝ) ≤ 1 + t ^ (1 / 8 : ℝ) := by
    intro t
    rcases le_total t 1 with ht | ht
    · exact (ENNReal.rpow_le_one ht (by norm_num)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le ht (by norm_num)).trans le_add_self
  have am : ∀ x y : ℝ≥0∞, x * y ≤ x ^ (2 : ℝ) + y ^ (2 : ℝ) := by
    intro x y
    rw [ENNReal.rpow_two, ENNReal.rpow_two, pow_two, pow_two]
    rcases le_total x y with hxy | hxy
    · exact (mul_le_mul' hxy le_rfl).trans le_add_self
    · exact (mul_le_mul' le_rfl hxy).trans le_self_add
  have h1 : R ^ (1 / 64 : ℝ) ≤ v ^ (1 / 32 : ℝ) * p⁻¹ ^ (1 / 32 : ℝ) := by
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    norm_num
  have h2 : (v ^ (1 / 32 : ℝ)) ^ (2 : ℝ) = v ^ (1 / 16 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h3 : (p⁻¹ ^ (1 / 32 : ℝ)) ^ (2 : ℝ) = p⁻¹ ^ (1 / 16 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have h4 : p⁻¹ ^ (1 / 8 : ℝ) ≤ 1 + p ^ (-(1 / 4) : ℝ) := by
    have h5 : p⁻¹ ^ (1 / 8 : ℝ) = (p ^ (-(1 / 4) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      norm_num
    rw [h5]
    rcases le_total (p ^ (-(1 / 4) : ℝ)) 1 with ht | ht
    · exact (ENNReal.rpow_le_one ht (by norm_num)).trans le_self_add
    · refine (ENNReal.rpow_le_rpow_of_exponent_le ht (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      rw [ENNReal.rpow_one]
      exact le_add_self
  refine h1.trans ((am _ _).trans ?_)
  rw [h2, h3]
  refine (add_le_add ((mono v).trans (add_le_add le_rfl hv)) (mono p⁻¹)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl h4)).trans (le_of_eq ?_)
  ring

/-- Positivity and the bound of one quotient of principal minors of `Im Y`, for one Hermitian realization. -/
lemma minor_data (hImag : QD.M5ImaginaryClaim.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (S : Finset ι) :
    (compressionGamma H z S)⁻¹.PosDef ∧ IsUnit (compressionInverse H z S).det ∧
    ∃ t : ℝ, 0 < t ∧ ∀ (I : Finset S) (q : ℕ) (c : Fin q ≃ (Iᶜ : Finset S)),
      (principalMinor (matImPart (compressedResolvent H z S)) I).re =
        t * (((compressionInverse H z S).submatrix id (fun j => (c j : S)))ᴴ * (compressionGamma H z S)⁻¹ *
          (compressionInverse H z S).submatrix id (fun j => (c j : S))).det.re := by
  obtain ⟨_, _, h3, _, h5, _, h7, _⟩ := hImag.1 ι H hH z hz S
  obtain ⟨Y, hY⟩ : ∃ Y, Y = compressedResolvent H z S := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = compressionGamma H z S := ⟨_, rfl⟩
  have hK : compressionInverse H z S = Y⁻¹ := by rw [hY, compressionInverse]
  rw [← hY] at h3 h7
  rw [← hΓ] at h5 h7
  have hΓd : Γ.PosDef := by
    have h1 : ((z.im : ℂ) • (1 : Matrix S S ℂ)).PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.2 hz)
    have h2 := h1.add_posSemidef h5
    rwa [add_sub_cancel] at h2
  have hYu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).1 h3
  have hKu : IsUnit (Y⁻¹).det := Y.isUnit_nonsing_inv_det hYu
  rw [← hΓ, ← hY, hK]
  refine ⟨hΓd.inv, hKu, ?_⟩
  have hNd : (matImPart Y).PosDef := by
    rw [h7]
    refine hΓd.mul_mul_conjTranspose_same ?_
    exact Matrix.vecMul_injective_of_isUnit h3
  have hNdet := hNd.det_pos
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 hNdet
  refine ⟨_, hre, fun I q c => ?_⟩
  have hNP : matImPart Y * ((Y⁻¹)ᴴ * Γ⁻¹ * Y⁻¹) = 1 := by
    have hΓu : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det _).1 hΓd.isUnit
    have h1 : Yᴴ * (Y⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hYu, Matrix.conjTranspose_one]
    rw [h7]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yᴴ, h1, Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hΓu,
      Matrix.mul_nonsing_inv _ hYu]
  have hj := jacobi hNP I
  have hc : (compress ((Y⁻¹)ᴴ * Γ⁻¹ * Y⁻¹) Iᶜ).det =
      (((Y⁻¹).submatrix id (fun j => (c j : S)))ᴴ * Γ⁻¹ * (Y⁻¹).submatrix id (fun j => (c j : S))).det := by
    rw [← Matrix.det_submatrix_equiv_self c]
    congr 1
  rw [principalMinor, hj, hc, Complex.mul_re, ← him, zero_mul, sub_zero]

theorem proof : QD.M5Block.Stmt → QD.M5Groups.Stmt → QD.M5Polynomial.Stmt → QD.Multiaffine.Stmt → QD.Products.Stmt →
    QD.M5ChoicesClaim.Stmt → QD.M5GaussianClaim.Stmt → QD.M5ImaginaryClaim.Stmt → QD.M5MatchingClaim.Stmt →
    QD.M5SumClaim.Stmt → QD.M5Minors.Stmt := by
  intro hBlock hGroups hPoly hMulti _ hChoice hGauss hImag hMatch hSum cg Cg Cz hcg hC Δ
  obtain ⟨CY, hCY, MY, hY⟩ := y_moment hBlock hGroups hImag hMulti cg Cg hcg hC
  obtain ⟨CK, hCK, MK, hKm⟩ := k_moment hBlock hGroups hImag hMulti hGauss hSum cg Cg Cz hcg hC Δ
  obtain ⟨CP, hCP, MP, hP⟩ := hPoly cg Cg 1 hcg hC zero_le_one Δ
  refine ⟨CY + CK + CP + 4, by positivity, max MY (max MK MP), ?_⟩
  intro M hM σ _ _ G _ hΔ μ hlaw z hz hzC Ω
  have hMY : MY ≤ M := (le_max_left _ _).trans hM
  have hMK : MK ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMP : MP ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hlaw0 := hlaw
  obtain ⟨v, hv, hvd, hva, hv0, hμ⟩ := hlaw
  obtain ⟨sd, hsdd⟩ : ∃ sd : σ × Fin M → σ × Fin M → ℝ, sd = fun a b => √(v a.1 b.1) := ⟨_, rfl⟩
  rw [← hsdd] at hμ
  have hsd : ∀ a b, sd a b = sd b a := fun a b => by rw [hsdd]; simp only [hv a.1 b.1]
  have hlaw' : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd) := hμ ▸ hlaw0
  obtain ⟨Φ, hΦm, hΦle, hΦint⟩ := hY M hMY σ G sd hlaw' hsd z hz Ω
  obtain ⟨Ψ, hΨm, hΨle, hΨint⟩ := hKm M hMK σ G hΔ v hv hvd hva hv0 z hz hzC Ω
  rw [← hsdd] at hΨle
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M * Ω.card := ⟨_, rfl⟩
  have hnr : (M : ℝ) * Ω.card = n := by rw [hn, Nat.cast_mul]
  rw [hnr] at hΦint hΨint ⊢
  have hmap : ∀ f : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℝ≥0∞,
      ∫⁻ H, f H ∂μ ≤ ∫⁻ g, f (gaussMatOfNoise sd g) ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) := by
    intro f
    rw [hμ]
    exact lintegral_map_le f (continuous_gauss sd).measurable.aemeasurable
  refine ⟨?_, ?_⟩
  · refine (hmap _).trans ?_
    have h1 : ∫⁻ g, ENNReal.ofReal
          (varsigma (compressedResolvent (gaussMatOfNoise sd g) z (orbitalsOf M Ω)) ^ (1 / 8 : ℝ) +
            varsigma (compressionInverse (gaussMatOfNoise sd g) z (orbitalsOf M Ω)) ^ (1 / 8 : ℝ))
          ∂stdGaussianVec _ ≤ ∫⁻ g, (Φ g + Ψ g) ∂stdGaussianVec _ := by
      refine lintegral_mono fun g => ?_
      rw [ENNReal.ofReal_add (Real.rpow_nonneg (vs_nonneg _) _) (Real.rpow_nonneg (vs_nonneg _) _)]
      exact add_le_add (hΦle g) (hΨle g)
    refine h1.trans ?_
    rw [lintegral_add_left hΦm]
    refine (add_le_add hΦint hΨint).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
    refine ENNReal.ofReal_le_ofReal (add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)) <;>
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  intro k hk hkn hpaths I I' hI hI'
  have hherm : ∀ᵐ H ∂μ, H.IsHermitian := by
    rw [hμ]
    refine (ae_map_iff (continuous_gauss sd).measurable.aemeasurable ?_).2
      (ae_of_all _ fun g => gauss_isHermitian hsd g)
    exact (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine ⟨?_, ?_⟩
  · filter_upwards [hherm] with H hH
    obtain ⟨hW, hKu, t, ht, hd⟩ := minor_data hImag hH hz (orbitalsOf M Ω)
    obtain ⟨c⟩ : Nonempty (Fin (Iᶜ : Finset (orbitalsOf M Ω)).card ≃ (Iᶜ : Finset (orbitalsOf M Ω))) :=
      ⟨(Iᶜ : Finset (orbitalsOf M Ω)).equivFin.symm⟩
    rw [hd I _ c]
    refine mul_pos ht (Complex.pos_iff.1 (Matrix.PosDef.det_pos (hW.conjTranspose_mul_mul_same ?_))).1
    intro x y h
    have h1 := (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hKu))
    have hcol : Function.Injective (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)) :=
      Subtype.val_injective.comp c.injective
    have e : (compressionInverse H z (orbitalsOf M Ω)).submatrix id
          (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)) =
        compressionInverse H z (orbitalsOf M Ω) * (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ).submatrix id
          (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)) := by
      conv_lhs => rw [← Matrix.mul_one (compressionInverse H z (orbitalsOf M Ω))]
      rfl
    rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have h2 := congrArg (((1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ).submatrix id
      (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)))ᴴ.mulVec) (h1 h)
    have hPP : ((1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ).submatrix id
          (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)))ᴴ *
        (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ).submatrix id
          (fun j => ((c j : (Iᶜ : Finset (orbitalsOf M Ω))) : orbitalsOf M Ω)) = 1 := by
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, ← Matrix.submatrix_mul _ _ _ id _
        Function.bijective_id, Matrix.mul_one, Matrix.submatrix_one _ hcol]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  -- the ratio
  have hcard : Fintype.card (orbitalsOf M Ω) = n := by rw [card_orbitals, hn]
  obtain ⟨q, hq⟩ : ∃ q, q = n - k := ⟨_, rfl⟩
  have hkn' : k ≤ n := hn ▸ hkn
  have hn1 : 1 ≤ n := hk.trans hkn'
  have hcompl : ∀ J : Finset (orbitalsOf M Ω), J.card = k → (Jᶜ : Finset (orbitalsOf M Ω)).card = q := by
    intro J hJ
    rw [Finset.card_compl, hcard, hJ, hq]
  have hqc : q ≤ (orbitalsOf M Ω).card := by
    have h1 : (orbitalsOf M Ω).card = n := by rw [← Fintype.card_coe, hcard]
    omega
  have hqF : q ≤ Fintype.card (orbitalsOf M Ω) := by rwa [Fintype.card_coe]
  obtain ⟨Uf, hUm, hUf⟩ := (hChoice.1 σ M Ω z hz q hqc).2
  obtain ⟨c⟩ : Nonempty (Fin q ≃ (Iᶜ : Finset (orbitalsOf M Ω))) := ⟨((Iᶜ).equivFinOfCardEq (hcompl I hI)).symm⟩
  obtain ⟨c'⟩ : Nonempty (Fin q ≃ (I'ᶜ : Finset (orbitalsOf M Ω))) :=
    ⟨((I'ᶜ).equivFinOfCardEq (hcompl I' hI')).symm⟩
  obtain ⟨col, hcol⟩ : ∃ col : Fin q ↪ orbitalsOf M Ω, ∀ j, col j = (c j : orbitalsOf M Ω) :=
    ⟨c.toEmbedding.trans (Function.Embedding.subtype _), fun j => rfl⟩
  have hcolf : (fun j => (c j : orbitalsOf M Ω)) = col := funext fun j => (hcol j).symm
  set U : ((σ × Fin M) × (σ × Fin M) → ℝ) → Matrix (orbitalsOf M Ω) (Fin q) ℂ :=
    fun g => Uf (exteriorEntries (orbitalsOf M Ω) (gaussMatOfNoise sd g)) with hU
  set p : ((σ × Fin M) × (σ × Fin M) → ℝ) → ℂ := fun g =>
    ((U g)ᴴ * (Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g).submatrix id col).det with hp
  have hUent : ∀ a j, Measurable fun g => U g a j := by
    intro a j
    have h1 : Measurable fun g => exteriorEntries (orbitalsOf M Ω) (gaussMatOfNoise sd g) :=
      Measurable.of_eval fun _ => measurable_gauss sd _ _
    exact (measurable_pi_apply j).comp ((measurable_pi_apply a).comp (hUm.comp h1))
  have hXm : ∀ a b, Measurable fun g => (Aof sd (orbitalsOf M Ω) g + Fof sd z (orbitalsOf M Ω) g).submatrix id col a b :=
    fun a b => (measurable_Aof sd _ _ _).add (measurable_Fof sd z _ _ _)
  have hpm : Measurable p := by
    refine measurable_entries_det fun i j => ?_
    exact measurable_entries_mul (A := fun g => (U g)ᴴ)
      (fun i a => continuous_star.measurable.comp (hUent a i)) hXm i j
  refine (hmap _).trans ?_
  have hpt : ∀ g, (ENNReal.ofReal (principalMinor (matImPart (compressedResolvent (gaussMatOfNoise sd g) z
          (orbitalsOf M Ω))) I').re / ENNReal.ofReal (principalMinor (matImPart (compressedResolvent
          (gaussMatOfNoise sd g) z (orbitalsOf M Ω))) I).re) ^ (1 / 64 : ℝ) ≤
        3 + Ψ g + ‖p g‖ₑ ^ (-(1 / 4) : ℝ) := by
    intro g
    have hH := gauss_isHermitian hsd g
    obtain ⟨hW, hKu, t, ht, hd⟩ := minor_data hImag hH hz (orbitalsOf M Ω)
    have hUg : IsLeadingEigenframe (compressionGamma (gaussMatOfNoise sd g) z (orbitalsOf M Ω))⁻¹ (U g) := hUf _ hH
    obtain ⟨_, hKe, _⟩ := imag_facts hImag hsd hz (orbitalsOf M Ω) g
    have hΨg := hΨle g
    rw [hd I' q c', hd I q c, hcolf]
    set K := compressionInverse (gaussMatOfNoise sd g) z (orbitalsOf M Ω) with hKd
    set W := (compressionGamma (gaussMatOfNoise sd g) z (orbitalsOf M Ω))⁻¹ with hWd
    have hpg : p g = ((U g)ᴴ * K.submatrix id col).det := by rw [hKe]
    have h1 := frame_upper hSum hKu hW hqF (fun j => (c' j : orbitalsOf M Ω))
      (Subtype.val_injective.comp c'.injective)
    have h2 := frame_lower hW hqF (U g) hUg (K.submatrix id col)
    rw [← hpg] at h2
    set Λ : ℝ := ∏ j : Fin q, eigDesc W (j.1 + 1) with hΛ
    have hΛ0 : 0 < Λ := Finset.prod_pos fun j _ => eigDesc_pos hW (lt_of_lt_of_le j.2 hqF)
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul ht.le,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
    refine ratio_pow_le _ (ENNReal.ofReal (varsigma K)) _ ?_ ?_
    · have h3 : (ENNReal.ofReal (varsigma K) / ‖p g‖ₑ) ^ (2 : ℝ) =
          ENNReal.ofReal (varsigma K ^ 2 * Λ) / ENNReal.ofReal (Λ * ‖p g‖ ^ 2) := by
        rw [mul_comm Λ, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.2 hΛ0).ne' ENNReal.ofReal_ne_top,
          ENNReal.ofReal_pow (vs_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two,
          div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
      rw [h3]
      exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    · rwa [ENNReal.ofReal_rpow_of_nonneg (vs_nonneg _) (by norm_num)]
  refine (lintegral_mono hpt).trans ?_
  have hpint : ∫⁻ g, ‖p g‖ₑ ^ (-(1 / 4) : ℝ) ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) ≤
      ENNReal.ofReal (Real.exp (CP * n)) := by
    rw [lintegral_resample (inner2 (orbitalsOf M Ω)) (hpm.enorm.pow_const _)]
    refine (lintegral_mono fun g => ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one] :
        ∫⁻ _ : (σ × Fin M) × (σ × Fin M) → ℝ, ENNReal.ofReal (Real.exp (CP * n))
          ∂stdGaussianVec ((σ × Fin M) × (σ × Fin M)) = ENNReal.ofReal (Real.exp (CP * n)))
    have hUg : IsLeadingEigenframe (compressionGamma (gaussMatOfNoise sd g) z (orbitalsOf M Ω))⁻¹ (U g) :=
      hUf _ (gauss_isHermitian hsd g)
    obtain ⟨J₀, hJ₀, e, hJdet⟩ := hChoice.2 (orbitalsOf M Ω) q (U g) hUg.1 hqF
    have hJc : (J₀ᶜ : Finset (orbitalsOf M Ω)).card = k := by
      rw [Finset.card_compl, hcard, hJ₀]
      omega
    obtain ⟨_, β'⟩ := (hMatch σ G Ω M I J₀ᶜ (by rw [hI, hJc]) (hpaths I J₀ᶜ hI hJc)).2
    obtain ⟨β, hβ⟩ : ∃ β : (Iᶜ : Finset (orbitalsOf M Ω)) ≃ J₀,
        IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β := by
      obtain ⟨β1, hβ1⟩ := (hMatch σ G Ω M I J₀ᶜ (by rw [hI, hJc]) (hpaths I J₀ᶜ hI hJc)).2
      exact ⟨β1.trans (Equiv.subtypeEquivRight fun a => by rw [compl_compl]), hβ1⟩
    obtain ⟨N, r, c2, w, hPP⟩ := poly_exists (U g) col
    obtain ⟨hPeval, hPcoeff⟩ := hPP
    obtain ⟨g0, hg0⟩ : ∃ g0 : Fin q → orbitalsOf M Ω, g0 = fun j => (β (c j) : orbitalsOf M Ω) := ⟨_, rfl⟩
    have hg0i : Function.Injective g0 := by
      rw [hg0]
      exact Subtype.val_injective.comp (β.injective.comp c.injective)
    have hmono : (∑ j : (Iᶜ : Finset (orbitalsOf M Ω)),
          Finsupp.single ((β j : orbitalsOf M Ω), (j : orbitalsOf M Ω)) 1) =
        ∑ i, Finsupp.single (g0 i, col i) (1 : ℕ) := by
      rw [← Equiv.sum_comp c]
      exact Finset.sum_congr rfl fun i _ => by rw [hg0, hcol]
    have hnorm : ‖((U g).submatrix g0 id).det‖ = ‖((U g).submatrix (fun j => (e j : orbitalsOf M Ω)) id).det‖ := by
      set τ : Fin q ≃ Fin q := (c.trans β).trans e.symm with hτ
      have h1 : (U g).submatrix g0 id = ((U g).submatrix (fun j => (e j : orbitalsOf M Ω)) id).submatrix τ id := by
        rw [Matrix.submatrix_submatrix]
        congr 1
        funext j
        simp [hτ, hg0]
      rw [h1, Matrix.det_permute, norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have hlow : Real.exp (-(1 * (M * Ω.card))) ≤ ‖((U g).submatrix g0 id).det‖ := by
      rw [hnorm, one_mul, hnr]
      refine le_trans ?_ hJdet
      rw [hcard]
      have h1 : ((n.choose q : ℕ) : ℝ) ≤ Real.exp n := by
        have h2 : ((n.choose q : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n q
        refine h2.trans ?_
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ zero_le_two (by have := Real.add_one_le_exp 1; linarith) _
      have h3 : (0 : ℝ) < (n.choose q : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [Real.rpow_def_of_pos h3, Real.exp_le_exp]
      have h4 : Real.log (n.choose q : ℕ) ≤ n := (Real.log_le_iff_le_exp h3).2 h1
      have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hb := (hP M hMP σ G hΔ μ hlaw0 Ω q N r c2 w ⟨J₀, Iᶜ, β, hβ, by
      rw [hmono, hPcoeff g0 hg0i]
      exact hlow⟩ (Fof sd z (orbitalsOf M Ω) g)).2
    rw [hnr] at hb
    refine le_trans (le_of_eq ?_) hb
    have hev : ∀ H : Matrix (σ × Fin M) (σ × Fin M) ℂ,
        MvPolynomial.eval (fun ab => (compress H (orbitalsOf M Ω) + Fof sd z (orbitalsOf M Ω) g) ab.1 ab.2)
          (∑ t, MvPolynomial.C (w t) *
            ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)).submatrix
              (r t) (c2 t)).det) =
          ((U g)ᴴ * (compress H (orbitalsOf M Ω) + Fof sd z (orbitalsOf M Ω) g).submatrix id col).det :=
      fun H => hPeval _
    have hm : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ =>
        ‖((U g)ᴴ * (compress H (orbitalsOf M Ω) + Fof sd z (orbitalsOf M Ω) g).submatrix id col).det‖ₑ ^
          (-(1 / 4) : ℝ) := by
      refine (Measurable.enorm ?_).pow_const _
      refine measurable_entries_det fun i j => ?_
      refine measurable_entries_mul (A := fun _ : Matrix (σ × Fin M) (σ × Fin M) ℂ => (U g)ᴴ)
        (B := fun H => (compress H (orbitalsOf M Ω) + Fof sd z (orbitalsOf M Ω) g).submatrix id col)
        (fun _ _ => measurable_const) (fun a b => ?_) i j
      have h1 : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => H a.1 (col b).1 :=
        (measurable_pi_apply _).comp (measurable_pi_apply _)
      exact h1.add_const _
    simp only [hev]
    rw [hμ, gaussMatLaw, lintegral_map hm (continuous_gauss sd).measurable]
    refine lintegral_congr fun h => ?_
    have h1 : U ((inner2 (orbitalsOf M Ω)).piecewise h g) = U g := by
      simp only [hU, ext_piecewise]
    simp only [hp, h1, Aof_piecewise, Fof_piecewise]
    rfl
  have h2 : Measurable fun g => 3 + Ψ g := hΨm.const_add _
  rw [lintegral_add_left h2, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add (add_le_add le_rfl hΨint) hpint).trans ?_
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_add zero_le_three (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h5 : Real.exp (CK * n) ≤ Real.exp ((CY + CK + CP) * n) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h6 : Real.exp (CP * n) ≤ Real.exp ((CY + CK + CP) * n) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h7 : 1 ≤ Real.exp ((CY + CK + CP) * n) := Real.one_le_exp (by positivity)
  have h8 : (5 : ℝ) ≤ Real.exp (4 * n) := by
    have := Real.add_one_le_exp (4 * (n : ℝ))
    linarith
  have h9 : Real.exp ((CY + CK + CP + 4) * n) = Real.exp (4 * n) * Real.exp ((CY + CK + CP) * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos ((CY + CK + CP) * n)).le
  linarith

end QD.M5Minors
