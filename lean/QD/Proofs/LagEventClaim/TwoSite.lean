module

public import QD.Defs.Setting.Boundary
public import QD.Lib.DiagonalResolvent
public import QD.Lib.CauchyKernel
public import QD.Lib.FormImPart
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Claim `LagEventClaim`: positivity on two sites (§18.5)

The imaginary part of the resolvent is positive on the span of the orbitals of two sites; this passes to the boundary blocks and
bounds the off-diagonal block of `[Im G](E+i0)` by an upper bound of the two diagonal blocks.
-/

public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ComplexOrder

namespace QD.LagEventClaim

open QD.Lib.DiagonalResolvent

variable {M : ℕ}

/-- The form of a block between the orbitals of two sites. -/
lemma inner_vecAt_apply_vecAt (T : Hil M →L[ℂ] Hil M) (x y : Site) (u v : Fin M → ℂ) :
    ⟪vecAt x u, T (vecAt y v)⟫_ℂ = star u ⬝ᵥ (siteBlock M T x y *ᵥ v) := by
  rw [inner_vecAt_left]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : (siteBlock M T x y *ᵥ v) o = ⟪basisVec x o, T (vecAt y v)⟫_ℂ := by
    change ∑ o', siteBlock M T x y o o' * v o' = _
    conv_rhs => rw [vecAt, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  rw [h]
  rfl

/-- The diagonal matrix elements of the resolvent are the Stieltjes transforms of one finite measure. -/
lemma exists_stieltjes {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) (ψ : Hil M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z : ℂ, z.im ≠ 0 → ⟪ψ, Φ (fun s => ((s : ℂ) - z)⁻¹) ψ⟫_ℂ = ∫ s, ((s : ℂ) - z)⁻¹ ∂μ := by
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  refine ⟨μ, hμ.1, fun z hz => hint _ ((Complex.measurable_ofReal.sub_const _).inv) ⟨|z.im|⁻¹, fun s => ?_⟩⟩
  have him : ((s : ℂ) - z).im = -z.im := by simp
  refine (QD.Lib.CauchyKernel.norm_inv_le_inv_abs_im (him ▸ neg_ne_zero.2 hz)).trans_eq ?_
  rw [him, abs_neg]

/-- **Positivity on two sites** at positive height. -/
lemma two_site_im_nonneg {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {z : ℂ}
    (hz : 0 < z.im) (x y : Site) (u v : Fin M → ℂ) :
    0 ≤ (star u ⬝ᵥ (latticeResolventBlock Φ z x x *ᵥ u) + star u ⬝ᵥ (latticeResolventBlock Φ z x y *ᵥ v) +
      (star v ⬝ᵥ (latticeResolventBlock Φ z y x *ᵥ u) + star v ⬝ᵥ (latticeResolventBlock Φ z y y *ᵥ v))).im := by
  obtain ⟨μ, hμ, h⟩ := exists_stieltjes hΦ (vecAt x u + vecAt y v)
  unfold latticeResolventBlock
  simp only [← inner_vecAt_apply_vecAt]
  rw [← inner_add_right, ← inner_add_right, ← inner_add_left, ← map_add, h z hz.ne']
  have him : ∀ s : ℝ, ((s : ℂ) - z).im = -z.im := fun s => by simp
  have hint : Integrable (fun s : ℝ => ((s : ℂ) - z)⁻¹) μ :=
    Integrable.of_bound (Complex.measurable_ofReal.sub_const _).inv.aestronglyMeasurable |z.im|⁻¹
      (Eventually.of_forall fun s => (QD.Lib.CauchyKernel.norm_inv_le_inv_abs_im
        (him s ▸ neg_ne_zero.2 hz.ne')).trans_eq (by rw [him, abs_neg]))
  change 0 ≤ RCLike.im (∫ s, ((s : ℂ) - z)⁻¹ ∂μ)
  rw [← integral_im hint]
  refine integral_nonneg fun s => ?_
  change 0 ≤ (((s : ℂ) - z)⁻¹).im
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

/-- The matrix elements of the resolvent are continuous on the upper half-plane. -/
lemma continuousOn_resolvent_form {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ)
    (a b : Hil M) : ContinuousOn (fun z : ℂ => ⟪a, Φ (fun s => ((s : ℂ) - z)⁻¹) b⟫_ℂ) {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiag : ∀ ψ : Hil M,
      ContinuousOn (fun z : ℂ => ⟪Φ (fun s => ((s : ℂ) - z)⁻¹) ψ, ψ⟫_ℂ) {z : ℂ | 0 < z.im} := by
    intro ψ
    obtain ⟨μ, hμ, h⟩ := exists_stieltjes hΦ ψ
    have hc : ContinuousOn (fun z : ℂ => ∫ s, ((s : ℂ) - z)⁻¹ ∂μ) {z : ℂ | 0 < z.im} := by
      intro z hz
      change 0 < z.im at hz
      refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated (bound := fun _ => (z.im / 2)⁻¹)
        (Eventually.of_forall fun w => (Complex.measurable_ofReal.sub_const _).inv.aestronglyMeasurable) ?_
        (integrable_const _) (Eventually.of_forall fun s => ?_))
      · have hw : ∀ᶠ w in nhds z, z.im / 2 < w.im :=
          (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_lt_self hz)
        filter_upwards [hw] with w hw
        refine Eventually.of_forall fun s => ?_
        have hw0 : 0 < w.im := (half_pos hz).trans hw
        have him : ((s : ℂ) - w).im = -w.im := by simp
        refine (QD.Lib.CauchyKernel.norm_inv_le_inv_abs_im (him ▸ neg_ne_zero.2 hw0.ne')).trans ?_
        rw [him, abs_neg, abs_of_pos hw0]
        exact inv_anti₀ (half_pos hz) hw.le
      · refine (continuousAt_const.sub continuousAt_id).inv₀ fun h0 => hz.ne' ?_
        have := congrArg Complex.im h0
        simpa using this
    refine (Complex.continuous_conj.comp_continuousOn hc).congr fun z hz => ?_
    change 0 < z.im at hz
    change _ = conj (∫ s, ((s : ℂ) - z)⁻¹ ∂μ)
    rw [← h z hz.ne', inner_conj_symm]
  have hpol : ContinuousOn (fun z : ℂ => ⟪Φ (fun s => ((s : ℂ) - z)⁻¹) b, a⟫_ℂ) {z : ℂ | 0 < z.im} := by
    have e : ∀ T : Hil M →L[ℂ] Hil M, ⟪T b, a⟫_ℂ = (⟪T (b + a), b + a⟫_ℂ - ⟪T (b - a), b - a⟫_ℂ -
        Complex.I * ⟪T (b + Complex.I • a), b + Complex.I • a⟫_ℂ +
        Complex.I * ⟪T (b - Complex.I • a), b - Complex.I • a⟫_ℂ) / 4 := fun T =>
      inner_map_polarization' (T : Hil M →ₗ[ℂ] Hil M) b a
    simp only [e]
    exact ((((hdiag _).sub (hdiag _)).sub (continuousOn_const.mul (hdiag _))).add
      (continuousOn_const.mul (hdiag _))).div_const _
  refine (Complex.continuous_conj.comp_continuousOn hpol).congr fun z _ => ?_
  exact (inner_conj_symm _ _).symm

/-- Positivity on two sites passes to the boundary blocks. -/
lemma two_site_boundary {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ) {E : ℝ}
    {x y : Site}
    {Bxx Bxy Byx Byy : Matrix (Fin M) (Fin M) ℂ} (hxx : IsBoundaryBlock Φ E x x Bxx)
    (hxy : IsBoundaryBlock Φ E x y Bxy) (hyx : IsBoundaryBlock Φ E y x Byx) (hyy : IsBoundaryBlock Φ E y y Byy)
    (u v : Fin M → ℂ) :
    0 ≤ (star u ⬝ᵥ (Bxx *ᵥ u) + star u ⬝ᵥ (Bxy *ᵥ v) + (star v ⬝ᵥ (Byx *ᵥ u) + star v ⬝ᵥ (Byy *ᵥ v))).im := by
  have hc : ∀ a b : Fin M → ℂ, Continuous fun B : Matrix (Fin M) (Fin M) ℂ => star a ⬝ᵥ (B *ᵥ b) := fun a b =>
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have ht : ∀ (s t : Site) (B : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M → ℂ), IsBoundaryBlock Φ E s t B →
      Tendsto (fun η : ℝ => star a ⬝ᵥ (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) s t *ᵥ b)) (𝓝[>] 0)
        (𝓝 (star a ⬝ᵥ (B *ᵥ b))) := fun s t B a b h => ((hc a b).tendsto B).comp h
  refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp
    (((ht x x Bxx u u hxx).add (ht x y Bxy u v hxy)).add ((ht y x Byx v u hyx).add (ht y y Byy v v hyy)))) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact two_site_im_nonneg hΦ (by simpa using hη) x y u v

/-- **The off-diagonal block** of the imaginary part is bounded by an upper bound of the diagonal blocks, under positivity of the
two-site form. -/
lemma offdiag_norm_le {Bxx Bxy Byx Byy : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} (hc : 0 < c)
    (hx : (((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef)
    (hy : (((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Byy).PosSemidef)
    (hpos : ∀ u v : Fin M → ℂ,
      0 ≤ (star u ⬝ᵥ (Bxx *ᵥ u) + star u ⬝ᵥ (Bxy *ᵥ v) + (star v ⬝ᵥ (Byx *ᵥ u) + star v ⬝ᵥ (Byy *ᵥ v))).im) :
    matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ c := by
  have hsq : ∀ u : Fin M → ℂ, star u ⬝ᵥ u = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have hdiag : ∀ B : Matrix (Fin M) (Fin M) ℂ, (((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart B).PosSemidef →
      ∀ u : Fin M → ℂ, (star u ⬝ᵥ (B *ᵥ u)).im ≤ c * ‖WithLp.toLp 2 u‖ ^ 2 := by
    intro B hB u
    have h := (RCLike.le_iff_re_im.1 (hB.dotProduct_mulVec_nonneg u)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hsq, smul_eq_mul,
      ← Complex.ofReal_mul] at h
    change (0 : ℂ).re ≤ _ at h
    change (0 : ℂ).re ≤ ((((c * ‖WithLp.toLp 2 u‖ ^ 2 : ℝ)) : ℂ) - star u ⬝ᵥ (matImPart B *ᵥ u)).re at h
    rw [Complex.sub_re, Complex.ofReal_re, QD.Lib.FormImPart.re_form_matImPart, Complex.zero_re] at h
    linarith only [h]
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun V => ?_
  set v : Fin M → ℂ := WithLp.ofLp V with hv
  set w : Fin M → ℂ := ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) *ᵥ v with hw
  have hTV : Matrix.toEuclideanCLM (𝕜 := ℂ) ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) V = WithLp.toLp 2 w := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM]
  have hV : WithLp.toLp 2 v = V := WithLp.toLp_ofLp 2 V
  rw [hTV]
  set u : Fin M → ℂ := ((-c⁻¹ : ℝ) : ℂ) • w with hu
  have hBu : ∀ (B : Matrix (Fin M) (Fin M) ℂ) (b : Fin M → ℂ),
      star u ⬝ᵥ (B *ᵥ b) = ((-c⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (B *ᵥ b)) := by
    intro B b
    rw [hu, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have hAu : (star u ⬝ᵥ (Bxx *ᵥ u)).im = c⁻¹ ^ 2 * (star w ⬝ᵥ (Bxx *ᵥ w)).im := by
    rw [hBu, hu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul]
    ring
  have hcross : (star u ⬝ᵥ (Bxy *ᵥ v)).im + (star v ⬝ᵥ (Byx *ᵥ u)).im = -(2 * c⁻¹ * ‖WithLp.toLp 2 w‖ ^ 2) := by
    have hstar : star u ⬝ᵥ (Byxᴴ *ᵥ v) = conj (star v ⬝ᵥ (Byx *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      exact Matrix.star_dotProduct _ _
    have h1 : star u ⬝ᵥ w = (((-c⁻¹) * ‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hu, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hsq, ← Complex.ofReal_mul]
    have h2 : star u ⬝ᵥ w = (2 * Complex.I)⁻¹ * (star u ⬝ᵥ (Bxy *ᵥ v) - conj (star v ⬝ᵥ (Byx *ᵥ u))) := by
      rw [← hstar]
      conv_lhs => rw [hw]
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, smul_eq_mul]
    have h3 := congrArg Complex.re (h1.symm.trans h2)
    have h4 : ∀ q : ℂ, ((2 * Complex.I)⁻¹ * q).re = q.im / 2 := by
      intro q
      have e : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
        rw [mul_inv, Complex.inv_I]
        ring
      rw [e]
      simp [Complex.mul_re]
      ring
    rw [Complex.ofReal_re, h4, Complex.sub_im, Complex.conj_im] at h3
    linarith only [h3]
  have key := hpos u v
  rw [Complex.add_im, Complex.add_im, Complex.add_im] at key
  have h1 := mul_le_mul_of_nonneg_left (hdiag Bxx hx w) (sq_nonneg c⁻¹)
  have h2 := hdiag Byy hy v
  rw [hV] at h2
  have e1 : c⁻¹ ^ 2 * (c * ‖WithLp.toLp 2 w‖ ^ 2) = c⁻¹ * ‖WithLp.toLp 2 w‖ ^ 2 := by
    field_simp
  have h5 : c⁻¹ * ‖WithLp.toLp 2 w‖ ^ 2 ≤ c * ‖V‖ ^ 2 := by
    linarith only [key, hAu, hcross, h1, h2, e1]
  have h6 : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (c * ‖V‖) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h5 hc.le
    rw [mul_inv_cancel_left₀ hc.ne'] at h
    exact h.trans_eq (by ring)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc.le (norm_nonneg _)) h6

end QD.LagEventClaim
