module

public import QD.Defs.M16.Spread
public import QD.Lib.FourierParseval

/-!
# Library: the quadratic form of the spread transform, Parseval, and integrals against the spread law

Definition 22.1 and the proof of Proposition 22.2 (the main term of Proposition 22.2, Step 3): for
`T(ω) = ∑_k \widehat{θ^kχ}(ω) w_k` and `p(θ) = ∑_k θ^k w_k`,
* `⟨T(ω), Y T(ω)⟩ = ∑_{k,k'} \overline{\widehat{θ^kχ}(ω)} \widehat{θ^{k'}χ}(ω) ⟨w_k, Y w_{k'}⟩`, so that weighted integrals of the
  form split into the integrals `∫ \overline{\hat F_k} \hat F_{k'} h`;
* Parseval: `∫ ⟨T, Y T⟩ dω = 2π ∫ χ² ⟨p, Y p⟩ dθ`, whence `(δ/2π²) ∫ Re⟨T, Y T⟩ = 𝒵`;
* `𝒵 ∫ h dΓ = (δ/2π²) ∫ Re⟨T, YT⟩ h` for a bounded measurable `h` and `Y ⪰ 0`.
-/

@[expose] public section

open MeasureTheory Real
open scoped Matrix ComplexConjugate ContDiff ComplexOrder

namespace QD.Lib.SpreadPlancherel

open QD.Lib.FourierProfile

variable {V : Type*} [Fintype V]

/-- The transform `T(ω) = ∑_{k < n} \widehat{θ^kχ}(ω) w_k`. -/
noncomputable def transformVec (n : ℕ) (χ : ℝ → ℝ) (w : ℕ → V → ℂ) (s : ℝ) : V → ℂ :=
  ∑ k ∈ Finset.range n, fourierR (fun θ => (monomialProfile k χ θ : ℂ)) s • w k

/-- The polynomial `p(θ) = ∑_{k < n} θ^k w_k`. -/
noncomputable def polyVec (n : ℕ) (w : ℕ → V → ℂ) (θ : ℝ) : V → ℂ :=
  ∑ k ∈ Finset.range n, ((θ : ℂ) ^ k) • w k

lemma spreadTransform_eq {M : ℕ} (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ) :
    spreadTransform H x₀ l E δ ψ χ = transformVec (l + 2) χ (spreadCoeff H x₀ l E δ ψ) :=
  rfl

lemma spreadPoly_eq {M : ℕ} (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) :
    spreadPoly H x₀ l E δ ψ = polyVec (l + 2) (spreadCoeff H x₀ l E δ ψ) :=
  rfl

/-- The sesquilinear expansion of `⟨∑ a_k w_k, Y ∑ a_k w_k⟩`. -/
lemma quad_sum (n : ℕ) (a : ℕ → ℂ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ) :
    star (∑ k ∈ Finset.range n, a k • w k) ⬝ᵥ (Y *ᵥ ∑ k ∈ Finset.range n, a k • w k) =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, conj (a k) * a k' * (star (w k) ⬝ᵥ (Y *ᵥ w k')) := by
  simp only [star_sum, star_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

variable {χ : ℝ → ℝ}

lemma contDiff_monomial (hχ : ContDiff ℝ ∞ χ) (k : ℕ) : ContDiff ℝ ∞ (monomialProfile k χ) := by
  unfold monomialProfile
  exact (contDiff_id.pow k).mul hχ

lemma hasCompactSupport_monomial (hc : HasCompactSupport χ) (k : ℕ) : HasCompactSupport (monomialProfile k χ) := by
  unfold monomialProfile
  exact hc.mul_left

lemma fourierR_eq_fhat (k : ℕ) : fourierR (fun θ => (monomialProfile k χ θ : ℂ)) = fhat (monomialProfile k χ) :=
  rfl

lemma exists_bound_fhat (k : ℕ) : ∃ C : ℝ, ∀ s, ‖fhat (monomialProfile k χ) s‖ ≤ C :=
  ⟨_, norm_fhat_le⟩

/-- The integrand `\overline{\hat F_k} \hat F_{k'} h` is integrable for bounded measurable `h`. -/
lemma integrable_conj_mul (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (k k' : ℕ) {h : ℝ → ℂ}
    (hh : AEStronglyMeasurable h volume) {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C) :
    Integrable fun s => conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s * h s := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_fhat (χ := χ) k
  have h1 : Integrable fun s => conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s := by
    refine (integrable_fhat (contDiff_monomial hχ k') (hasCompactSupport_monomial hc k')).bdd_mul
      (Complex.continuous_conj.comp (continuous_fhat (contDiff_monomial hχ k) (hasCompactSupport_monomial hc k))).aestronglyMeasurable
      (c := C₁) (Filter.Eventually.of_forall fun s => ?_)
    rw [Complex.norm_conj]
    exact hC₁ s
  exact h1.mul_bdd hh (Filter.Eventually.of_forall hC)

/-- **Weighted integrals of the form split into the integrals of the profile pairs.** -/
theorem integral_quad_mul (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ)
    (Y : Matrix V V ℂ) {h : ℝ → ℂ} (hh : AEStronglyMeasurable h volume) {C : ℝ} (hC : ∀ s, ‖h s‖ ≤ C) :
    ∫ s, star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s) * h s =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, (star (w k) ⬝ᵥ (Y *ᵥ w k')) *
        ∫ s, conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s * h s := by
  have he : ∀ s, star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s) * h s =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, (star (w k) ⬝ᵥ (Y *ᵥ w k')) *
        (conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s * h s) := by
    intro s
    rw [transformVec, quad_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [fourierR_eq_fhat, fourierR_eq_fhat]
    ring
  simp only [he]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
    (integrable_conj_mul hχ hc k k' hh hC).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ => (integrable_conj_mul hχ hc k k' hh hC).const_mul _]
  refine Finset.sum_congr rfl fun k' _ => ?_
  exact integral_const_mul _ _

lemma integrable_monomial_mul (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (k k' : ℕ) :
    Integrable fun θ : ℝ => ((monomialProfile k χ θ * monomialProfile k' χ θ : ℝ) : ℂ) :=
  Integrable.ofReal (((contDiff_monomial hχ k).continuous.mul (contDiff_monomial hχ k').continuous).integrable_of_hasCompactSupport
    ((hasCompactSupport_monomial hc k).mul_right))

lemma poly_expand (n : ℕ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ) (θ : ℝ) :
    ((χ θ ^ 2 : ℝ) : ℂ) * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)) =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, (star (w k) ⬝ᵥ (Y *ᵥ w k')) *
        ((monomialProfile k χ θ * monomialProfile k' χ θ : ℝ) : ℂ) := by
  rw [polyVec, quad_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [monomialProfile, Complex.conj_ofReal, map_pow]
  push_cast
  ring

lemma integrable_poly (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ) :
    Integrable fun θ => ((χ θ ^ 2 : ℝ) : ℂ) * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)) := by
  simp only [poly_expand]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
    (integrable_monomial_mul hχ hc k k').const_mul _

/-- **Parseval**: `∫ ⟨T, Y T⟩ = 2π ∫ χ² ⟨p, Y p⟩`. -/
theorem integral_quad (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ) :
    ∫ s, star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s) =
      2 * π * ∫ θ, (χ θ ^ 2 : ℝ) * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)) := by
  have h1 := integral_quad_mul hχ hc n w Y (h := fun _ => 1) aestronglyMeasurable_const (C := 1) (fun _ => by simp)
  simp only [mul_one] at h1
  rw [h1]
  have hint := integrable_monomial_mul hχ hc
  simp only [poly_expand]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => (hint k k').const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ => (hint k k').const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have hP : ∫ s, conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s =
      ((2 * π * ∫ θ, monomialProfile k χ θ * monomialProfile k' χ θ : ℝ) : ℂ) :=
    QD.Lib.FourierParseval.integral_conj_fhat_mul (contDiff_monomial hχ k) (hasCompactSupport_monomial hc k)
      (contDiff_monomial hχ k') (hasCompactSupport_monomial hc k')
  rw [integral_const_mul, hP, integral_complex_ofReal]
  push_cast
  ring

/-- `(δ/2π²) ∫ Re⟨T, Y T⟩ = (δ/π) ∫ χ² Re⟨p, Y p⟩`, the mass `𝒵` of Definition 22.1. -/
theorem integral_re_quad (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ)
    (δ : ℝ) :
    δ / (2 * π ^ 2) * ∫ s, (star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s)).re =
      δ / π * ∫ θ, χ θ ^ 2 * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)).re := by
  have hi : Integrable fun s => star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s) := by
    have he : (fun s => star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s)) = fun s =>
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, (star (w k) ⬝ᵥ (Y *ᵥ w k')) *
          (conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s * 1) := by
      funext s
      rw [transformVec, quad_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [fourierR_eq_fhat, fourierR_eq_fhat]
      ring
    rw [he]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
      (integrable_conj_mul hχ hc k k' aestronglyMeasurable_const (C := 1) (fun _ => by simp)).const_mul _
  have h1 := congrArg Complex.re (integral_quad hχ hc n w Y)
  have hr := integral_re hi
  simp only [RCLike.re_to_complex] at hr
  rw [← hr] at h1
  have hre : ∀ θ, (((χ θ ^ 2 : ℝ) : ℂ) * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ))).re =
      χ θ ^ 2 * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)).re := fun θ => Complex.re_ofReal_mul _ _
  have h2 : (2 * π * ∫ θ, ((χ θ ^ 2 : ℝ) : ℂ) * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ))).re =
      2 * π * ∫ θ, χ θ ^ 2 * (star (polyVec n w θ) ⬝ᵥ (Y *ᵥ polyVec n w θ)).re := by
    have hc2 : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [hc2, Complex.re_ofReal_mul]
    have hr2 := integral_re (integrable_poly hχ hc n w Y)
    simp only [RCLike.re_to_complex, hre] at hr2
    rw [← hr2]
  rw [h1, h2]
  field_simp

omit [Fintype V] in
lemma continuous_transformVec (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) :
    Continuous (transformVec n χ w) := by
  unfold transformVec
  refine continuous_finsetSum _ fun k _ => ?_
  rw [fourierR_eq_fhat]
  exact (continuous_fhat (contDiff_monomial hχ k) (hasCompactSupport_monomial hc k)).smul continuous_const

lemma continuous_quad (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) (Y : Matrix V V ℂ) :
    Continuous fun s => star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s) :=
  (continuous_transformVec hχ hc n w).star.dotProduct (continuous_const.matrix_mulVec (continuous_transformVec hχ hc n w))

lemma quad_eq_re {Y : Matrix V V ℂ} (hY : Y.PosSemidef) (v : V → ℂ) :
    star v ⬝ᵥ (Y *ᵥ v) = ((star v ⬝ᵥ (Y *ᵥ v)).re : ℂ) := by
  have h := hY.dotProduct_mulVec_nonneg v
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; exact (Complex.nonneg_iff.1 h).2.symm)

lemma re_quad_nonneg {Y : Matrix V V ℂ} (hY : Y.PosSemidef) (v : V → ℂ) : 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re :=
  (Complex.nonneg_iff.1 (hY.dotProduct_mulVec_nonneg v)).1

/-- **The main term**: `∑_{k,k'} ⟨w_k, Y w_{k'}⟩ ∫ \overline{\hat F_k} \hat F_{k'} h = ∫ ⟨T, Y T⟩ h` (real for `Y ⪰ 0`). -/
theorem sum_leading (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (n : ℕ) (w : ℕ → V → ℂ) {Y : Matrix V V ℂ}
    (hY : Y.PosSemidef) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h volume) {C : ℝ} (hC : ∀ s, |h s| ≤ C) :
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, (star (w k) ⬝ᵥ (Y *ᵥ w k')) *
        ∫ s, conj (fhat (monomialProfile k χ) s) * fhat (monomialProfile k' χ) s * (h s : ℂ) =
      ((∫ s, (star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s)).re * h s : ℝ) : ℂ) := by
  rw [← integral_quad_mul hχ hc n w Y (h := fun s => (h s : ℂ)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hh)
    (C := C) (fun s => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC s), ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change _ = (((star (transformVec n χ w s) ⬝ᵥ (Y *ᵥ transformVec n χ w s)).re * h s : ℝ) : ℂ)
  rw [Complex.ofReal_mul, ← quad_eq_re hY]

/-- **Integrals against the spread law**: `∫ h dΓ = (δ/(2π²𝒵)) ∫ Re⟨T, Y₀T⟩ h`. -/
theorem integral_spreadLaw {M : ℕ} (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) {Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY : Y₀.PosSemidef) (hδ : 0 ≤ δ) (hZ : 0 ≤ spreadMass H x₀ l E δ ψ χ Y₀) (h : ℝ → ℝ) :
    ∫ u, h u ∂spreadLaw H x₀ l E δ ψ χ Y₀ =
      δ / (2 * π ^ 2 * spreadMass H x₀ l E δ ψ χ Y₀) *
        ∫ u, (star (spreadTransform H x₀ l E δ ψ χ u) ⬝ᵥ (Y₀ *ᵥ spreadTransform H x₀ l E δ ψ χ u)).re * h u := by
  have hq := continuous_quad hχ hc (l + 2) (spreadCoeff H x₀ l E δ ψ) Y₀
  rw [spreadLaw, integral_withDensity_eq_integral_toReal_smul (by
      rw [spreadTransform_eq]
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Complex.measurable_re.comp hq.measurable)))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hc0 : 0 ≤ δ / (2 * π ^ 2 * spreadMass H x₀ l E δ ψ χ Y₀) := div_nonneg hδ (by positivity)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hc0 (re_quad_nonneg hY _)), smul_eq_mul]
  ring

end QD.Lib.SpreadPlancherel
