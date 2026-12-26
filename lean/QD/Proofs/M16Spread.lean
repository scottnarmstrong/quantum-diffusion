module

public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.M16.M16Spread
public import QD.Lib.BoundaryPositive
public import QD.Proofs.M16Spread.Profiles
public import QD.Proofs.M16Spread.Gauss

/-!
# Lemma 22.4 (The time spread)

With `Y₀ = BᴴB` (positive by `QD.Lib.BoundaryPositive`) and `u_k = B w_k`, the
numbers `⟨p, Y₀p⟩` and `⟨(χp)^∧, Y₀(χp)^∧⟩` are the squared norms of `g = ∑ χ_k u_k` and of `ĝ`. Parseval gives the mass,
(22.2) and the decay of `χ̂_k` the moments, and one standard Gaussian vector the comparison law and its coupling.
The inputs Proposition 16.1 and Proposition 17.2 are not used: the statement takes any `0 ⪯ D ⪯ Dmax`.
-/

@[expose] public section

open MeasureTheory Matrix WithLp
open scoped ContDiff ComplexOrder MatrixOrder

namespace QD.M16Spread

/-- The law with density `‖ĝ‖² / (2π‖g‖²)` for `g = ∑ χ_k u_k`: mass one and moments bounded independently of the
vectors `u_k` (proof of Lemma 22.4). -/
lemma transformLaw_facts {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {n : ℕ} {c : ℝ} (hc0 : 0 < c)
    {ι : Type} [Fintype ι] (u : Fin n → EuclideanSpace ℂ ι) (g : SchwartzMap ℝ (EuclideanSpace ℂ ι))
    (hg : ∀ θ, g θ = ∑ k : Fin n, profile hχ hc k θ • u k)
    (hgram : c * ∑ k, ‖u k‖ ^ 2 ≤ ∫ θ, ‖g θ‖ ^ 2) (hI : 0 < ∫ θ, ‖g θ‖ ^ 2) {Γ : Measure ℝ}
    (hΓ : Γ = volume.withDensity fun w => ENNReal.ofReal
      (‖fourierR (g : ℝ → EuclideanSpace ℂ ι) w‖ ^ 2 / (2 * Real.pi * ∫ θ, ‖g θ‖ ^ 2))) :
    IsProbabilityMeasure Γ ∧ ∀ q : ℝ, 0 ≤ q → Integrable (fun w : ℝ => |w| ^ q) Γ ∧
      ∫ w, |w| ^ q ∂Γ ≤ (∑ k : Fin n, ∫ w, |w| ^ q * ‖fourierR (profile hχ hc k : ℝ → ℂ) w‖ ^ 2) /
        (2 * Real.pi * c) := by
  set I : ℝ := ∫ θ, ‖g θ‖ ^ 2 with hIdef
  set T : ℝ → EuclideanSpace ℂ ι := fourierR (g : ℝ → EuclideanSpace ℂ ι) with hT
  have h2πI : 0 < 2 * Real.pi * I := mul_pos Real.two_pi_pos hI
  have hTc : Continuous T := by
    have h : T = fun w => FourierTransform.fourier g (w / (2 * Real.pi)) := funext (fourierR_eq_fourier g)
    rw [h]
    fun_prop
  have hd0 : ∀ w, 0 ≤ ‖T w‖ ^ 2 / (2 * Real.pi * I) := fun w => div_nonneg (sq_nonneg _) h2πI.le
  have hdm : Measurable fun w => ENNReal.ofReal (‖T w‖ ^ 2 / (2 * Real.pi * I)) := by fun_prop
  have hT2 : Integrable fun w => ‖T w‖ ^ 2 := by
    simpa using integrable_rpow_mul_normSq_fourierR g (le_refl (0 : ℝ))
  have hprob : IsProbabilityMeasure Γ := by
    refine ⟨?_⟩
    rw [hΓ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hT2.div_const _) (ae_of_all _ hd0), integral_div, hT,
      integral_normSq_fourierR, ← hIdef, div_self h2πI.ne', ENNReal.ofReal_one]
  refine ⟨hprob, fun q hq => ?_⟩
  set h : Fin n → ℝ → ℂ := fun k => fourierR (profile hχ hc k : ℝ → ℂ) with hh
  have hi : ∀ k, Integrable fun w => |w| ^ q * ‖h k w‖ ^ 2 := fun k =>
    integrable_rpow_mul_normSq_fourierR (profile hχ hc k) hq
  have hsum : ∀ w, T w = ∑ k, h k w • u k := by
    intro w
    have hint : ∀ k : Fin n, Integrable fun θ : ℝ =>
        (Complex.exp (-(Complex.I * (w : ℂ) * (θ : ℂ))) • profile hχ hc k θ) • u k := by
      intro k
      refine Integrable.smul_const ?_ _
      refine (profile hχ hc k).integrable.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun θ => ?_)
      rw [Complex.norm_exp]
      simp
    simp only [hT, hh, fourierR, hg, Finset.smul_sum, ← smul_assoc]
    rw [integral_finsetSum _ fun k _ => hint k]
    exact Finset.sum_congr rfl fun k _ => integral_smul_const _ _
  have hcs : ∀ w, ‖T w‖ ^ 2 ≤ (∑ k, ‖h k w‖ ^ 2) * ∑ k, ‖u k‖ ^ 2 := by
    intro w
    have h1 : ‖T w‖ ≤ ∑ k, ‖h k w‖ * ‖u k‖ := by
      rw [hsum]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_smul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  set S : ℝ := ∑ k, ‖u k‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hmaj : Integrable fun w => (∑ k, |w| ^ q * ‖h k w‖ ^ 2) * S :=
    (integrable_finsetSum _ fun k _ => hi k).mul_const S
  have hle : ∀ w, |w| ^ q * ‖T w‖ ^ 2 ≤ (∑ k, |w| ^ q * ‖h k w‖ ^ 2) * S := by
    intro w
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcs w) (Real.rpow_nonneg (abs_nonneg _) _)
  have hiT : Integrable fun w => |w| ^ q * ‖T w‖ ^ 2 := integrable_rpow_mul_normSq_fourierR g hq
  have heq : ∀ w, (ENNReal.ofReal (‖T w‖ ^ 2 / (2 * Real.pi * I))).toReal • |w| ^ q =
      |w| ^ q * ‖T w‖ ^ 2 / (2 * Real.pi * I) := by
    intro w
    rw [ENNReal.toReal_ofReal (hd0 w), smul_eq_mul]
    ring
  have hlt : ∀ᵐ w : ℝ, ENNReal.ofReal (‖T w‖ ^ 2 / (2 * Real.pi * I)) < ⊤ :=
    ae_of_all _ fun w => ENNReal.ofReal_lt_top
  constructor
  · rw [hΓ, integrable_withDensity_iff_integrable_smul' hdm hlt]
    simp only [heq]
    exact hiT.div_const _
  · rw [hΓ, integral_withDensity_eq_integral_toReal_smul hdm hlt]
    simp only [heq]
    rw [integral_div]
    have h1 := integral_mono hiT hmaj hle
    rw [integral_mul_const, integral_finsetSum _ fun k _ => hi k] at h1
    set K : ℝ := ∑ k, ∫ w, |w| ^ q * ‖h k w‖ ^ 2 with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ => integral_nonneg fun w =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    rw [div_le_div_iff₀ h2πI (mul_pos Real.two_pi_pos hc0)]
    have h2 := mul_le_mul_of_nonneg_left hgram (mul_nonneg Real.two_pi_pos.le hK0)
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos Real.two_pi_pos hc0).le
    linear_combination h3 + h2

/-- `⟨v, BᴴB v⟩ = ‖Bv‖²`. -/
lemma re_quad_conjTranspose_mul_self {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ ((star B * B) *ᵥ v)).re = ‖toLp 2 (B *ᵥ v)‖ ^ 2 := by
  have h : star v ⬝ᵥ ((star B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [h, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A symmetric `D` with `0 ⪯ D` is positive semidefinite. -/
lemma posSemidef_of_loewner {D : Matrix (Fin 3) (Fin 3) ℝ} {Dmax : ℝ} (hD : D.IsSymm)
    (h : IsLoewnerBetween 0 Dmax D) : D.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hD
  · simpa using (h v).1

theorem proof : QD.PHomog.Stmt → QD.PLimit.Stmt → QD.M16Spread.Stmt := by
  intro _ _ χ hχ hsupp h0 l p Dmax hp
  have hc : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans Set.Ioo_subset_Icc_self)
  obtain ⟨c, hc0, hgram⟩ := exists_gram hχ hc h0 (l + 2)
  set K : ℝ → ℝ := fun q => (∑ k : Fin (l + 2), ∫ w, |w| ^ q * ‖fourierR (profile hχ hc k : ℝ → ℂ) w‖ ^ 2) /
    (2 * Real.pi * c) with hK
  refine ⟨max (K p) (mixConst p Dmax (K (p / 2))), ?_⟩
  intro M H Φ _ hΦ x₀ E δ ψ _ hδ _ Y₀ hY₀ _ D hDs hDL h𝒵 Γ
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (QD.Lib.BoundaryPositive.posSemidef_of_isImBoundaryMatrix hΦ hY₀).nonneg
  set u : Fin (l + 2) → EuclideanSpace ℂ (shellBall x₀ (l + 1) × Fin M) :=
    fun k => toLp 2 (B *ᵥ spreadCoeff H x₀ l E δ ψ k) with hu
  set g : SchwartzMap ℝ (EuclideanSpace ℂ (shellBall x₀ (l + 1) × Fin M)) := ∑ k : Fin (l + 2),
    SchwartzMap.postcompCLM (𝕜 := ℂ) (ContinuousLinearMap.toSpanSingleton ℂ (u k)) (profile hχ hc k) with hgdef
  have hg : ∀ θ, g θ = ∑ k : Fin (l + 2), profile hχ hc k θ • u k := by
    intro θ
    rw [hgdef, _root_.sum_apply]
    rfl
  -- `toLp (B (∑ a_k w_k)) = ∑ a_k u_k`
  have hlin : ∀ a : ℕ → ℂ, toLp 2 (B *ᵥ ∑ k ∈ Finset.range (l + 2), a k • spreadCoeff H x₀ l E δ ψ k) =
      ∑ k : Fin (l + 2), a k • u k := by
    intro a
    rw [← Fin.sum_univ_eq_sum_range (fun k => a k • spreadCoeff H x₀ l E δ ψ k), mulVec_sum, WithLp.toLp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, WithLp.toLp_smul]
  have hmass : ∀ θ, χ θ ^ 2 * (star (spreadPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y₀ *ᵥ spreadPoly H x₀ l E δ ψ θ)).re =
      ‖g θ‖ ^ 2 := by
    intro θ
    have h1 : g θ = (χ θ : ℂ) • toLp 2 (B *ᵥ spreadPoly H x₀ l E δ ψ θ) := by
      rw [hg, spreadPoly, hlin fun k => (θ : ℂ) ^ k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [profile_apply, smul_smul]
      congr 1
      push_cast
      ring
    rw [hB, re_quad_conjTranspose_mul_self, h1, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdens : ∀ w, (star (spreadTransform H x₀ l E δ ψ χ w) ⬝ᵥ (Y₀ *ᵥ spreadTransform H x₀ l E δ ψ χ w)).re =
      ‖fourierR (g : ℝ → EuclideanSpace ℂ (shellBall x₀ (l + 1) × Fin M)) w‖ ^ 2 := by
    intro w
    have h1 : fourierR (g : ℝ → EuclideanSpace ℂ (shellBall x₀ (l + 1) × Fin M)) w =
        toLp 2 (B *ᵥ spreadTransform H x₀ l E δ ψ χ w) := by
      have hint : ∀ k : Fin (l + 2), Integrable fun θ : ℝ =>
          (Complex.exp (-(Complex.I * (w : ℂ) * (θ : ℂ))) • profile hχ hc k θ) • u k := by
        intro k
        refine Integrable.smul_const ?_ _
        refine (profile hχ hc k).integrable.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun θ => ?_)
        rw [Complex.norm_exp]
        simp
      rw [spreadTransform, hlin fun k => fourierR (fun θ => (monomialProfile k χ θ : ℂ)) w]
      simp only [fourierR, hg, Finset.smul_sum, ← smul_assoc]
      rw [integral_finsetSum _ fun k _ => hint k]
      exact Finset.sum_congr rfl fun k _ => integral_smul_const _ _
    rw [hB, re_quad_conjTranspose_mul_self, h1]
  set I : ℝ := ∫ θ, ‖g θ‖ ^ 2 with hIdef
  have h𝒵eq : spreadMass H x₀ l E δ ψ χ Y₀ = δ / Real.pi * I := by
    simp only [spreadMass, hmass, hIdef]
  have hI : 0 < I := pos_of_mul_pos_right (h𝒵eq ▸ h𝒵) (div_nonneg hδ.le Real.pi_pos.le)
  have hΓ : Γ = volume.withDensity fun w => ENNReal.ofReal
      (‖fourierR (g : ℝ → EuclideanSpace ℂ (shellBall x₀ (l + 1) × Fin M)) w‖ ^ 2 / (2 * Real.pi * I)) := by
    change spreadLaw H x₀ l E δ ψ χ Y₀ = _
    unfold spreadLaw
    congr 1
    funext w
    rw [hdens, h𝒵eq]
    congr 1
    have := Real.pi_ne_zero
    have := hδ.ne'
    have := hI.ne'
    field_simp
  obtain ⟨hprob, hmom⟩ := transformLaw_facts hχ hc hc0 u g hg
    ((hgram _ u).trans_eq (by simp only [hg])) hI hΓ
  have hD := posSemidef_of_loewner hDs hDL
  have hmax : ∀ ξ : Fin 3 → ℝ, ξ ⬝ᵥ (D *ᵥ ξ) ≤ Dmax * (ξ ⬝ᵥ ξ) := fun ξ => (hDL ξ).2
  refine ⟨hprob, (hmom p hp).1, (hmom p hp).2.trans (le_max_left _ _), fun r t hr hp0 => ?_⟩
  intro ρ
  have hβ : 0 < r ^ 2 * δ := mul_pos (pow_pos hr 2) hδ
  have hhalf := hmom (p / 2) (div_nonneg hp zero_le_two)
  obtain ⟨h1, h2, h3⟩ := mixture_moment hD hmax hp0 hhalf.1 hhalf.2 (r⁻¹ • Site.toE x₀) t hβ
  obtain ⟨π, h4, h5, h6, h7⟩ := mixture_coupling hD hmax hp0 hhalf.1 hhalf.2 (r⁻¹ • Site.toE x₀) t hβ
  refine ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_), π, h4, h5, h6,
    h7.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hβ.le _))⟩
  exact add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (Real.rpow_nonneg hβ.le _)

end QD.M16Spread
