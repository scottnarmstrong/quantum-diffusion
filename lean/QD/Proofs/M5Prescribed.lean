module

public import QD.Statements.M5.M5Prescribed
public import QD.Statements.M5.M5Polynomial
public import QD.Statements.M5.M5ChoicesClaim
public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Statements.M5.M5MatchingClaim
public import QD.Proofs.M5Prescribed.Algebra
public import QD.Lib.DetBounds
public import QD.Lib.GaussMatrix
public import QD.Lib.PosProducts
public import QD.Lib.VarsigmaCont
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Proof of Proposition 9.9 (Minors on a prescribed set)

The set `J` of ends of the paths; the choice of columns (`exists_columns`); the
polynomial `p` as a combination of minors of `𝒦 = H'_{ΩΩ} + F` (`exists_poly`), Lemma 9.7 and Markov's inequality;
for the second estimate `Γ ⪰ λ_q(Γ) Υ Υ^*`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

open QD.Lib.MinorTools

namespace QD.M5Prescribed

/-- Markov's inequality for a negative quarter moment. -/
lemma measure_norm_lt {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (f : Ξ → ℂ) (hf : Measurable f) {ε B : ℝ}
    (hε : 0 < ε) (h : ∫⁻ x, ‖f x‖ₑ ^ (-(1 / 4 : ℝ)) ∂μ ≤ ENNReal.ofReal B) :
    μ {x | ‖f x‖ < ε} ≤ ENNReal.ofReal (B * ε ^ (1 / 4 : ℝ)) := by
  set t : ℝ≥0∞ := ENNReal.ofReal ε ^ (-(1 / 4 : ℝ)) with ht
  have ht' : t = ENNReal.ofReal (ε ^ (1 / 4 : ℝ))⁻¹ := by
    rw [ht, ENNReal.ofReal_rpow_of_pos hε, Real.rpow_neg hε.le]
  have hε4 : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hsub : {x | ‖f x‖ < ε} ⊆ {x | t ≤ ‖f x‖ₑ ^ (-(1 / 4 : ℝ))} := by
    intro x hx
    have h1 : ‖f x‖ₑ ≤ ENNReal.ofReal ε := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
    change t ≤ _
    rw [ht, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  have h2 := (mul_le_mul' le_rfl (measure_mono hsub)).trans
    ((mul_meas_ge_le_lintegral₀ (hf.enorm.pow_const _).aemeasurable t).trans h)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by rw [ht']; simpa using hε4))
    (Or.inl (by rw [ht']; exact ENNReal.ofReal_ne_top))] at h2
  refine h2.trans_eq ?_
  rw [ht', ← ENNReal.ofReal_div_of_pos (inv_pos.2 hε4), div_inv_eq_mul]

/-- The second estimate of (9.27), from `Γ ⪰ λ Υ Υ^*`. -/
lemma minor_lower {α : Type} [Fintype α] [DecidableEq α] {Γ Y K : Matrix α α ℂ} (hN : matImPart Y = Yᴴ * Γ * Y)
    (I : Finset α) (U : Matrix α I ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : (Γ - ((t : ℝ) : ℂ) • (U * Uᴴ)).PosSemidef) :
    t ^ I.card * ‖prescribedPoly K Y I U‖ ^ 2 / varsigma K ^ 2 ≤ (principalMinor (matImPart Y) I).re := by
  set Z : Matrix α I ℂ := Y.submatrix id (Subtype.val : I → α) with hZ
  set W : Matrix I I ℂ := Uᴴ * Z with hW
  have hX : compress (matImPart Y) I = Zᴴ * Γ * Z := by
    rw [hN]
    ext i j
    simp only [compress, rectBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hZ, id]
  have hL : ((t : ℂ) • (Wᴴ * W)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self W).smul (Complex.zero_le_real.2 ht)
  have hD : (Zᴴ * Γ * Z - (t : ℂ) • (Wᴴ * W)).PosSemidef := by
    have e : Zᴴ * Γ * Z - (t : ℂ) • (Wᴴ * W) = Zᴴ * (Γ - (t : ℂ) • (U * Uᴴ)) * Z := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hW, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h.conjTranspose_mul_mul_same Z
  have h1 := det_mono hL hD
  have h2 : ((t : ℂ) • (Wᴴ * W)).det = ((t ^ I.card * ‖W.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
      Fintype.card_coe]
    push_cast
    rfl
  rw [h2, Complex.ofReal_re, ← hX] at h1
  refine le_trans ?_ h1
  have hv : 0 < varsigma K := lt_of_lt_of_le one_pos (QD.Lib.VarsigmaCont.one_le_vs K)
  rw [div_le_iff₀ (pow_pos hv 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
  change ‖K.det * W.det‖ ^ 2 ≤ ‖W.det‖ ^ 2 * varsigma K ^ 2
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.DetBounds.norm_det_le_vs K) 2) (sq_nonneg _)

theorem proof : QD.M5Polynomial.Stmt → QD.M5ChoicesClaim.Stmt → QD.M5ImaginaryClaim.Stmt → QD.M5MatchingClaim.Stmt →
    QD.CauchyBinet.Stmt → QD.M5Prescribed.Stmt := by
  intro hPoly _ hImag hMatch hCB cg Cg Cz hcg hC Δ
  obtain ⟨CP, hCP, MP, hP⟩ := hPoly cg Cg 1 hcg hC zero_le_one Δ
  refine ⟨CP, hCP, MP, ?_⟩
  intro M hM σ _ _ G _ hΔ μ hlaw z hz _ Ω H₀ hH₀ mix k q hk hkq hqn I hI Υ₀ hΥ J₀ e hdet hpaths
  have hn : Fintype.card (orbitalsOf M Ω) = M * Ω.card := by
    rw [Fintype.card_coe]
    simp [orbitalsOf, mul_comm]
  have hnr : (M : ℝ) * Ω.card = Fintype.card (orbitalsOf M Ω) := by rw [hn, Nat.cast_mul]
  -- the ends of the paths
  obtain ⟨t, p, hfam⟩ := hpaths
  have htinj : Function.Injective fun i : I => t i := by
    intro a b hab
    refine Subtype.ext (by_contra fun hne => ?_)
    have h1 := (p a.1).end_mem_support
    have h2 := (p b.1).end_mem_support
    have h3 : t a.1 = t b.1 := hab
    exact hfam.2 a.1 a.2 b.1 b.2 hne h1 (by rw [h3]; exact h2)
  set g : I ↪ orbitalsOf M Ω := ⟨_, htinj⟩ with hg
  set J : Finset (orbitalsOf M Ω) := Finset.univ.map g with hJ
  have hgJ₀ : ∀ i, g i ∈ J₀ := fun i => (hfam.1 i.1 i.2).1
  have hIJ : I.card = J.card := by rw [hJ, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hIJp : HasDisjointPaths (orbitalGraph G Ω M) I J := by
    refine ⟨t, p, fun a ha => ⟨?_, (hfam.1 a ha).2⟩, hfam.2⟩
    exact Finset.mem_map_of_mem g (Finset.mem_univ (⟨a, ha⟩ : I))
  obtain ⟨β, hβ⟩ := (hMatch σ G Ω M I J hIJ hIJp).1
  -- the choice of columns
  have hqc : q ≤ Fintype.card (orbitalsOf M Ω) := by rwa [hn]
  obtain ⟨f, hf⟩ := exists_columns hCB Υ₀ hΥ.1 hqc J₀ e (by rwa [hn]) g hgJ₀
  set U : Matrix (orbitalsOf M Ω) I ℂ := Υ₀.submatrix id f with hU
  refine ⟨f, fun ε hε => ?_, fun H' hH' hext => ?_⟩
  · obtain ⟨m, N, r, c, w, hpoly⟩ := exists_poly hCB I U
    obtain ⟨hev, hcoeff⟩ := hpoly
    set F : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ := -(z • 1) -
      rectBlock H₀ (orbitalsOf M Ω) (orbitalsOf M Ω)ᶜ * deletedResolvent H₀ z (orbitalsOf M Ω) *
        rectBlock H₀ (orbitalsOf M Ω)ᶜ (orbitalsOf M Ω) with hF
    have hlow : Real.exp (-(1 * (M * Ω.card))) ≤ ‖(U.submatrix g id).det‖ := by
      rw [one_mul, hnr]
      exact hf
    have hb := (hP M hM σ G hΔ μ hlaw Ω m N r c w
      ⟨Iᶜ, Jᶜ, β, hβ, hlow.trans_eq (hcoeff g J rfl β).symm⟩ F).2
    set P : MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ := ∑ t, MvPolynomial.C (w t) *
      ((Matrix.of fun a b => (MvPolynomial.X (a, b) :
        MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)).submatrix (r t) (c t)).det with hPd
    set Φ : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℂ := fun H =>
      MvPolynomial.eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P with hΦ
    have hΦm : Measurable Φ := by
      have h1 : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ =>
          fun ab : orbitalsOf M Ω × orbitalsOf M Ω => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2 := by
        refine continuous_pi fun ab => ?_
        have h2 : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => H ab.1.1 ab.2.1 :=
          (continuous_apply ab.2.1).comp (continuous_apply ab.1.1)
        exact h2.add continuous_const
      exact ((MvPolynomial.continuous_eval P).comp h1).measurable
    have hherm : ∀ᵐ H ∂μ, H.IsHermitian := by
      obtain ⟨v, hv, _, _, _, hμ⟩ := hlaw
      have hsd : ∀ a b : σ × Fin M, √(v a.1 b.1) = √(v b.1 a.1) := fun a b => by rw [hv]
      have hm := (QD.Lib.GaussMatrix.continuous_gauss fun a b : σ × Fin M => √(v a.1 b.1)).measurable
      have hs : MeasurableSet {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | H.IsHermitian} :=
        (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
      rw [hμ]
      exact (ae_map_iff hm.aemeasurable hs).2
        (ae_of_all _ fun x => QD.Lib.GaussMatrix.gauss_isHermitian hsd x)
    refine le_trans (measure_mono_ae ?_) (measure_norm_lt μ Φ hΦm hε (B := Real.exp (CP * (M * Ω.card))) hb)
    filter_upwards [hherm] with H hH hlt
    have hmix : (mix H).IsHermitian := by
      refine Matrix.IsHermitian.ext fun a b => ?_
      change star (if b ∈ orbitalsOf M Ω ∧ a ∈ orbitalsOf M Ω then H b a else H₀ b a) =
        if a ∈ orbitalsOf M Ω ∧ b ∈ orbitalsOf M Ω then H a b else H₀ a b
      by_cases h : a ∈ orbitalsOf M Ω ∧ b ∈ orbitalsOf M Ω
      · rw [ite_eq_left h, ite_eq_left h.symm, hH.apply]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), hH₀.apply]
    obtain ⟨_, _, hY, hschur, _⟩ := hImag.1 _ (mix H) hmix z hz (orbitalsOf M Ω)
    have hc : compress (mix H) (orbitalsOf M Ω) = compress H (orbitalsOf M Ω) := by
      ext a b
      exact ite_eq_left ⟨a.2, b.2⟩
    have hc' : compress (mix H) (orbitalsOf M Ω)ᶜ = compress H₀ (orbitalsOf M Ω)ᶜ := by
      ext a b
      exact ite_eq_right fun h => Finset.mem_compl.1 a.2 h.1
    have h1 : rectBlock (mix H) (orbitalsOf M Ω) (orbitalsOf M Ω)ᶜ =
        rectBlock H₀ (orbitalsOf M Ω) (orbitalsOf M Ω)ᶜ := by
      ext a b
      exact ite_eq_right fun h => Finset.mem_compl.1 b.2 h.2
    have h2 : rectBlock (mix H) (orbitalsOf M Ω)ᶜ (orbitalsOf M Ω) =
        rectBlock H₀ (orbitalsOf M Ω)ᶜ (orbitalsOf M Ω) := by
      ext a b
      exact ite_eq_right fun h => Finset.mem_compl.1 a.2 h.1
    have hK : compressionInverse (mix H) z (orbitalsOf M Ω) = compress H (orbitalsOf M Ω) + F := by
      rw [hschur, deletedResolvent, hc, hc', h1, h2, hF, deletedResolvent]
      abel
    have hYd := (Matrix.isUnit_iff_isUnit_det _).1 hY
    have hKd : IsUnit (compressionInverse (mix H) z (orbitalsOf M Ω)).det :=
      (compressedResolvent (mix H) z (orbitalsOf M Ω)).isUnit_nonsing_inv_det hYd
    have hinv : (compressionInverse (mix H) z (orbitalsOf M Ω))⁻¹ =
        compressedResolvent (mix H) z (orbitalsOf M Ω) := Matrix.nonsing_inv_nonsing_inv _ hYd
    have h3 := hev _ hKd
    rw [hinv] at h3
    have h4 : Φ H = prescribedPoly (compressionInverse (mix H) z (orbitalsOf M Ω))
        (compressedResolvent (mix H) z (orbitalsOf M Ω)) I U := by
      rw [← h3, hK]
    change ‖Φ H‖ < ε
    rw [h4]
    exact hlt
  · obtain ⟨_, _, _, _, hpsd, hN, _, hΓ⟩ := hImag.1 _ H' hH' z hz (orbitalsOf M Ω)
    have hΓeq := hΓ H₀ hH₀ hext
    rw [hΓeq] at hpsd hN
    set Γ := compressionGamma H₀ z (orbitalsOf M Ω) with hΓd
    have hΓp : Γ.PosSemidef := by
      have h1 : ((z.im : ℂ) • (1 : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hz.le)
      have h2 := hpsd.add h1
      rwa [sub_add_cancel] at h2
    set d : I → ℝ := fun i => eigDesc Γ ((f i).1 + 1) with hd
    have hUU : Uᴴ * U = 1 := by
      have h1 : Uᴴ * U = (Υ₀ᴴ * Υ₀).submatrix f f := rfl
      rw [h1, hΥ.1, Matrix.submatrix_one _ f.injective]
    have hΓU : Γ * U = U * Matrix.diagonal fun i => (d i : ℂ) := by
      have h1 : Γ * U = (Γ * Υ₀).submatrix id f := rfl
      rw [h1, hΥ.2]
      ext a i
      rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
      rfl
    have hq1 : 1 ≤ q := hk.trans hkq
    have hmono : ∀ i, eigDesc Γ q ≤ d i := fun i =>
      (QD.Lib.PosProducts.eigDesc_nonneg_antitone hΓp (Nat.le_add_left 1 _) (f i).2 hqc).2
    have hq0 : 0 ≤ eigDesc Γ q := (QD.Lib.PosProducts.eigDesc_nonneg_antitone hΓp hq1 le_rfl hqc).1
    have hsub : (Γ - ((eigDesc Γ q : ℝ) : ℂ) • (U * Uᴴ)).PosSemidef := by
      have h1 := posSemidef_sub_frame hΓp U d hUU hΓU
      have h2 : (U * Matrix.diagonal (fun i => ((d i - eigDesc Γ q : ℝ) : ℂ)) * Uᴴ).PosSemidef := by
        refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
        exact Complex.zero_le_real.2 (sub_nonneg.2 (hmono i))
      have h3 : (Matrix.diagonal fun i => ((d i - eigDesc Γ q : ℝ) : ℂ)) =
          (Matrix.diagonal fun i => (d i : ℂ)) - ((eigDesc Γ q : ℝ) : ℂ) • 1 := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
        simp only [Complex.ofReal_sub]
      have e : Γ - ((eigDesc Γ q : ℝ) : ℂ) • (U * Uᴴ) =
          (Γ - U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) +
            U * Matrix.diagonal (fun i => ((d i - eigDesc Γ q : ℝ) : ℂ)) * Uᴴ := by
        rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        abel
      rw [e]
      exact h1.add h2
    have h := minor_lower (K := compressionInverse H' z (orbitalsOf M Ω)) hN I U hq0 hsub
    rwa [hI] at h

end QD.M5Prescribed
