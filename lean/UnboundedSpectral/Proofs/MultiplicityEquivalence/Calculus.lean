module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Density
public import UnboundedSpectral.Proofs.StoneFormula.Polarization
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Matrix elements of `Φ (1_I g)` through densities

`⟪W u, W v⟫ = ⟪u, 1_I(A) v⟫` for a map with `‖W v‖ = ‖1_I(A) v‖`. If `ψ` has a density `h` on `I` (`⟪ψ, 1_B(A) ψ⟫ = ∫_B h`
for Borel `B ⊆ I`), its spectral measure restricted to `I` is `h · Leb`, so `⟪ψ, Φ (1_I g) ψ⟫ = ∫_I g h`; polarization gives
the same for a pair `u, v` with cross densities.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace UnboundedSpectral.MultiplicityEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Maps with the same norms have the same inner products. -/
theorem inner_map_eq_of_norm {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (S : E →L[ℂ] F) (T : E →L[ℂ] G) (h : ∀ x, ‖S x‖ = ‖T x‖) (u v : E) :
    ⟪S u, S v⟫_ℂ = ⟪T u, T v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (S u), inner_eq_sum_norm_sq_div_four (T u)]
  simp only [← map_add, ← map_sub, ← map_smul, h]

/-- **Polarized partial isometry.** -/
theorem inner_map_eq_inner_proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {W : E →L[ℂ] F}
    {P : E →L[ℂ] E} (hP : IsStarProjection P) (h : ∀ x, ‖W x‖ = ‖P x‖) (u v : E) :
    ⟪W u, W v⟫_ℂ = ⟪u, P v⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hPP : P (P v) = P v := congrArg (fun T : E →L[ℂ] E => T v) hP.isIdempotentElem.eq
  rw [inner_map_eq_of_norm W P h, ← ContinuousLinearMap.adjoint_inner_right, hadj, hPP]

variable {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} {I : Set ℝ}

theorem bounded_indicator_of {g : ℝ → ℂ} (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖I.indicator g s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hgb
  exact ⟨C, fun s => (norm_indicator_le_norm_self g s).trans (hC s)⟩

/-- **Diagonal matrix elements through a density.** -/
theorem inner_indicator_self (hΦ : IsBorelCalculus A Φ)
    (hcalc : ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → IsSpectralMeasureOfCalculus Φ ψ μ)
    (hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1))) (hI : MeasurableSet I) {ψ : E} {h : ℝ → ℂ}
    (hm : Measurable h) (hi : IntegrableOn h I)
    (hden : ∀ B, B ⊆ I → MeasurableSet B → ⟪ψ, Φ (B.indicator 1) ψ⟫_ℂ = ∫ s in B, h s) {g : ℝ → ℂ}
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ⟪ψ, Φ (I.indicator g) ψ⟫_ℂ = ∫ s in I, g s * h s := by
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 ψ
  have hpos : ∀ᵐ s ∂(volume.restrict I), 0 ≤ h s :=
    ae_nonneg_of_setIntegral hI hi fun B hBI hB => (hden B hBI hB) ▸ inner_starProjection_nonneg (hP B hB) ψ
  have hμI : μ.restrict I = (volume.restrict I).withDensity (fun s => ENNReal.ofReal (h s).re) := by
    ext B hB
    have hBI : MeasurableSet (B ∩ I) := hB.inter hI
    rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB, hcalc ψ μ hμ (B ∩ I) hBI]
    have hint' : Integrable (fun s => (h s).re) (volume.restrict (B ∩ I)) :=
      Complex.reCLM.integrable_comp (hi.mono_set Set.inter_subset_right)
    have hnn : 0 ≤ᵐ[volume.restrict (B ∩ I)] fun s => (h s).re := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hpos] with s hs
      exact (Complex.nonneg_iff.1 hs).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint' hnn]
    congr 1
    have h1 := hden (B ∩ I) Set.inter_subset_right hBI
    rw [inner_starProjection (hP _ hBI), inner_self_eq_norm_sq_to_K] at h1
    have h2 := congrArg Complex.re h1
    have h3 := Complex.reCLM.integral_comp_comm (hi.mono_set (Set.inter_subset_right (s := B)))
    simp only [Complex.reCLM_apply] at h3
    rw [h3, ← h2]
    norm_cast
  rw [hint _ (hg.indicator hI) (bounded_indicator_of hgb), integral_indicator hI, hμI,
    integral_withDensity_eq_integral_toReal_smul (f := fun s => ENNReal.ofReal (h s).re)
      (ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp hm))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hpos] with s hs
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hs
  rw [ENNReal.toReal_ofReal hre, Complex.real_smul, mul_comm]
  congr 1
  exact Complex.ext rfl (by simpa using him)

theorem integral_four {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℂ} (i₁ : Integrable f₁ μ) (i₂ : Integrable f₂ μ)
    (i₃ : Integrable f₃ μ) (i₄ : Integrable f₄ μ) (a b c : ℂ) :
    ∫ s, (f₁ s + a * f₂ s + b * f₃ s + c * f₄ s) ∂μ =
      (∫ s, f₁ s ∂μ) + a * (∫ s, f₂ s ∂μ) + b * (∫ s, f₃ s ∂μ) + c * (∫ s, f₄ s ∂μ) := by
  rw [integral_add (f := fun s => f₁ s + a * f₂ s + b * f₃ s) (g := fun s => c * f₄ s)
      ((i₁.add (i₂.const_mul a)).add (i₃.const_mul b)) (i₄.const_mul c),
    integral_add (f := fun s => f₁ s + a * f₂ s) (g := fun s => b * f₃ s) (i₁.add (i₂.const_mul a)) (i₃.const_mul b),
    integral_add (f := f₁) (g := fun s => a * f₂ s) i₁ (i₂.const_mul a), integral_const_mul, integral_const_mul,
    integral_const_mul]

omit [CompleteSpace E] in
/-- The density of `u + c • v` from the four cross densities. -/
theorem inner_add_smul_eq_integral (P : E →L[ℂ] E) {u v : E} {huu huv hvu hvv : ℝ → ℂ} {B : Set ℝ}
    (iuu : IntegrableOn huu B) (iuv : IntegrableOn huv B) (ivu : IntegrableOn hvu B) (ivv : IntegrableOn hvv B)
    (duu : ⟪u, P u⟫_ℂ = ∫ s in B, huu s) (duv : ⟪u, P v⟫_ℂ = ∫ s in B, huv s)
    (dvu : ⟪v, P u⟫_ℂ = ∫ s in B, hvu s) (dvv : ⟪v, P v⟫_ℂ = ∫ s in B, hvv s) (c : ℂ) :
    ⟪u + c • v, P (u + c • v)⟫_ℂ = ∫ s in B, (huu s + c * huv s + conj c * hvu s + conj c * c * hvv s) := by
  rw [integral_four iuu iuv ivu ivv, ← duu, ← duv, ← dvu, ← dvv]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  ring

/-- **Off-diagonal matrix elements through cross densities** (polarization). -/
theorem inner_indicator_pair (hΦ : IsBorelCalculus A Φ)
    (hcalc : ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → IsSpectralMeasureOfCalculus Φ ψ μ)
    (hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1))) (hI : MeasurableSet I) {u v : E}
    {huu huv hvu hvv : ℝ → ℂ} (muu : Measurable huu) (muv : Measurable huv) (mvu : Measurable hvu)
    (mvv : Measurable hvv) (iuu : IntegrableOn huu I) (iuv : IntegrableOn huv I) (ivu : IntegrableOn hvu I)
    (ivv : IntegrableOn hvv I)
    (duu : ∀ B, B ⊆ I → MeasurableSet B → ⟪u, Φ (B.indicator 1) u⟫_ℂ = ∫ s in B, huu s)
    (duv : ∀ B, B ⊆ I → MeasurableSet B → ⟪u, Φ (B.indicator 1) v⟫_ℂ = ∫ s in B, huv s)
    (dvu : ∀ B, B ⊆ I → MeasurableSet B → ⟪v, Φ (B.indicator 1) u⟫_ℂ = ∫ s in B, hvu s)
    (dvv : ∀ B, B ⊆ I → MeasurableSet B → ⟪v, Φ (B.indicator 1) v⟫_ℂ = ∫ s in B, hvv s) {g : ℝ → ℂ}
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) :
    ⟪u, Φ (I.indicator g) v⟫_ℂ = ∫ s in I, g s * huv s := by
  obtain ⟨C, hC⟩ := hgb
  have hgi : ∀ {h : ℝ → ℂ}, IntegrableOn h I → IntegrableOn (fun s => g s * h s) I :=
    fun hh => hh.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hC)
  have diag : ∀ c : ℂ, ⟪u + c • v, Φ (I.indicator g) (u + c • v)⟫_ℂ = (∫ s in I, g s * huu s) +
      c * (∫ s in I, g s * huv s) + conj c * (∫ s in I, g s * hvu s) + conj c * c * (∫ s in I, g s * hvv s) := by
    intro c
    rw [inner_indicator_self hΦ hcalc hP hI
      (h := fun s => huu s + c * huv s + conj c * hvu s + conj c * c * hvv s)
      (((muu.add (measurable_const.mul muv)).add (measurable_const.mul mvu)).add (measurable_const.mul mvv))
      (((iuu.add (iuv.const_mul c)).add (ivu.const_mul _)).add (ivv.const_mul _))
      (fun B hBI hB => inner_add_smul_eq_integral _ (iuu.mono_set hBI) (iuv.mono_set hBI) (ivu.mono_set hBI)
        (ivv.mono_set hBI) (duu B hBI hB) (duv B hBI hB) (dvu B hBI hB) (dvv B hBI hB) c) hg ⟨C, hC⟩]
    have hfun : (fun s => g s * (huu s + c * huv s + conj c * hvu s + conj c * c * hvv s)) = fun s =>
        g s * huu s + c * (g s * huv s) + conj c * (g s * hvu s) + conj c * c * (g s * hvv s) := by
      funext s
      ring
    rw [hfun, integral_four (hgi iuu) (hgi iuv) (hgi ivu) (hgi ivv)]
  have e1 : u + v = u + (1 : ℂ) • v := by rw [one_smul]
  have e2 : u - v = u + (-1 : ℂ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  have e4 : u - Complex.I • v = u + (-Complex.I) • v := by rw [neg_smul, sub_eq_add_neg]
  rw [StoneFormula.inner_apply_right_polarization, e1, e2, e4, diag, diag, diag, diag]
  simp only [map_one, map_neg, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

end UnboundedSpectral.MultiplicityEquivalence
