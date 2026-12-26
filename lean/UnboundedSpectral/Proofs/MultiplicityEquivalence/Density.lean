module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Complex.Basic

/-!
# Densities of spectral measures on `I`

Set-integral facts on `volume.restrict I`, measurable versions of a matrix of spectral densities, and positivity: for a
countable family `b : ℕ → E`, almost every finite leading block of a density matrix is positive semidefinite, because
`∫_B Σ c̄_i ρ_ij c_j = ‖1_B(A) Σ c_j b_j‖² ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix

namespace UnboundedSpectral.MultiplicityEquivalence

theorem setIntegral_restrict {I B : Set ℝ} (hB : MeasurableSet B) (h : ℝ → ℂ) :
    ∫ s in B, h s ∂(volume.restrict I) = ∫ s in B ∩ I, h s := by
  rw [Measure.restrict_restrict hB]

/-- A complex function whose integral over every Borel subset of `I` is `≥ 0` is `≥ 0` a.e. on `I`. -/
theorem ae_nonneg_of_setIntegral {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℂ} (hh : IntegrableOn h I)
    (hpos : ∀ B, B ⊆ I → MeasurableSet B → 0 ≤ ∫ s in B, h s) : ∀ᵐ s ∂(volume.restrict I), 0 ≤ h s := by
  have hre : 0 ≤ᵐ[volume.restrict I] fun s => (h s).re := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (Complex.reCLM.integrable_comp hh) fun B hB _ => ?_
    have h1 := Complex.reCLM.integral_comp_comm (hh.integrableOn (s := B))
    simp only [Complex.reCLM_apply] at h1
    rw [h1, setIntegral_restrict hB]
    exact (Complex.nonneg_iff.1 (hpos _ Set.inter_subset_right (hB.inter hI))).1
  have him : (fun s => (h s).im) =ᵐ[volume.restrict I] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun B _ _ => (Complex.imCLM.integrable_comp hh).integrableOn) fun B hB _ => ?_
    have h1 := Complex.imCLM.integral_comp_comm (hh.integrableOn (s := B))
    simp only [Complex.imCLM_apply] at h1
    rw [h1, setIntegral_restrict hB]
    exact (Complex.nonneg_iff.1 (hpos _ Set.inter_subset_right (hB.inter hI))).2.symm
  filter_upwards [hre, him] with s hs1 hs2
  exact Complex.nonneg_iff.2 ⟨hs1, hs2.symm⟩

/-- Two functions integrable on `I` with the same integrals over the Borel subsets of `I` agree a.e. on `I`. -/
theorem ae_eq_of_setIntegral {I : Set ℝ} (hI : MeasurableSet I) {f g : ℝ → ℂ} (hf : IntegrableOn f I)
    (hg : IntegrableOn g I) (hfg : ∀ B, B ⊆ I → MeasurableSet B → ∫ s in B, f s = ∫ s in B, g s) :
    f =ᵐ[volume.restrict I] g := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun B _ _ => hf.integrableOn) (fun B _ _ => hg.integrableOn)
    fun B hB _ => ?_
  rw [setIntegral_restrict hB, setIntegral_restrict hB]
  exact hfg _ Set.inter_subset_right (hB.inter hI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inner_starProjection {P : E →L[ℂ] E} (hP : IsStarProjection P) (ψ : E) :
    ⟪ψ, P ψ⟫_ℂ = ⟪P ψ, P ψ⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hPP : P (P ψ) = P ψ := congrArg (fun T : E →L[ℂ] E => T ψ) hP.isIdempotentElem.eq
  calc ⟪ψ, P ψ⟫_ℂ = ⟪ψ, P (P ψ)⟫_ℂ := by rw [hPP]
    _ = ⟪ContinuousLinearMap.adjoint P ψ, P ψ⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪P ψ, P ψ⟫_ℂ := by rw [hadj]

theorem inner_starProjection_nonneg {P : E →L[ℂ] E} (hP : IsStarProjection P) (ψ : E) : 0 ≤ ⟪ψ, P ψ⟫_ℂ := by
  rw [inner_starProjection hP, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact Complex.zero_le_real.2 (sq_nonneg _)

theorem inner_starProjection_comm {P : E →L[ℂ] E} (hP : IsStarProjection P) (u v : E) :
    ⟪v, P u⟫_ℂ = conj ⟪u, P v⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hadj]

variable {Φ : (ℝ → ℂ) → E →L[ℂ] E} {I : Set ℝ}

omit [CompleteSpace E] in
/-- A density matrix has a measurable version. -/
theorem exists_measurable_density {ι : Type*} {b : ι → E} {ρ : ι → ι → ℝ → ℂ} (hρ : IsSpectralDensityOn Φ b I ρ) :
    ∃ ρ' : ι → ι → ℝ → ℂ, (∀ i j, Measurable (ρ' i j)) ∧ IsSpectralDensityOn Φ b I ρ' := by
  refine ⟨fun i j => (hρ i j).1.aestronglyMeasurable.mk (ρ i j), fun i j =>
    (hρ i j).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun i j => ⟨?_, fun B hBI hB => ?_⟩⟩
  · exact (hρ i j).1.congr (hρ i j).1.aestronglyMeasurable.ae_eq_mk
  · rw [(hρ i j).2 B hBI hB]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hBI (hρ i j).1.aestronglyMeasurable.ae_eq_mk)

variable {b : ℕ → E} {ρ : ℕ → ℕ → ℝ → ℂ}

omit [CompleteSpace E] in
theorem inner_sum_proj (P : E →L[ℂ] E) {N : ℕ} (c : Fin N → ℂ) :
    ⟪∑ i : Fin N, c i • b i, P (∑ j : Fin N, c j • b j)⟫_ℂ = ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ⟪b i, P (b j)⟫_ℂ * c j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, map_sum, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- The quadratic form of a density matrix is a.e. nonnegative, one coefficient vector at a time. -/
theorem ae_quadratic_nonneg (hI : MeasurableSet I) (hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1)))
    (hρ : IsSpectralDensityOn Φ b I ρ) {N : ℕ} (c : Fin N → ℂ) :
    ∀ᵐ s ∂(volume.restrict I), 0 ≤ ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j := by
  have hint : IntegrableOn (fun s => ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j) I :=
    integrable_finsetSum _ fun (i : Fin N) _ => (integrable_finsetSum _ fun (j : Fin N) _ => ((hρ i j).1.mul_const (c j))).const_mul _
  refine ae_nonneg_of_setIntegral hI hint fun B hBI hB => ?_
  have heq : ∫ s in B, ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j =
      ⟪∑ i : Fin N, c i • b i, Φ (B.indicator 1) (∑ j : Fin N, c j • b j)⟫_ℂ := by
    rw [inner_sum_proj, integral_finsetSum _ fun (i : Fin N) _ =>
      ((integrable_finsetSum _ fun (j : Fin N) _ => (((hρ i j).1.mono_set hBI).mul_const (c j))).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun (j : Fin N) _ => (((hρ i j).1.mono_set hBI).mul_const (c j))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, (hρ i j).2 B hBI hB]
  rw [heq]
  exact inner_starProjection_nonneg (hP B hB) _

/-- A density matrix is a.e. hermitian. -/
theorem ae_hermitian (hI : MeasurableSet I) (hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1)))
    (hρ : IsSpectralDensityOn Φ b I ρ) : ∀ᵐ s ∂(volume.restrict I), ∀ i j, ρ j i s = conj (ρ i j s) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  refine ae_eq_of_setIntegral hI (hρ j i).1
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hρ i j).1) fun B hBI hB => ?_
  have h1 : ∫ s in B, conj (ρ i j s) = conj (∫ s in B, ρ i j s) := integral_conj
  rw [← (hρ j i).2 B hBI hB, h1, ← (hρ i j).2 B hBI hB, inner_starProjection_comm (hP B hB)]

/-- **Almost every finite leading block of a density matrix is positive semidefinite.** -/
theorem ae_posSemidef (hI : MeasurableSet I) (hP : ∀ B, MeasurableSet B → IsStarProjection (Φ (B.indicator 1)))
    (hρ : IsSpectralDensityOn Φ b I ρ) :
    ∀ᵐ s ∂(volume.restrict I), ∀ N, (Matrix.of fun i j : Fin N => ρ i j s).PosSemidef := by
  have hq : ∀ N, ∀ᵐ s ∂(volume.restrict I), ∀ c : Fin N → ℂ, 0 ≤ ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j := by
    intro N
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin N → ℂ)
    have : Countable D := hDc.to_subtype
    have hD : ∀ᵐ s ∂(volume.restrict I), ∀ c : D, 0 ≤ ∑ i : Fin N, conj ((c : Fin N → ℂ) i) * ∑ j : Fin N, ρ i j s * (c : Fin N → ℂ) j :=
      ae_all_iff.2 fun c => ae_quadratic_nonneg (b := b) hI hP hρ (c : Fin N → ℂ)
    filter_upwards [hD] with s hs c
    have hcl : IsClosed {c : Fin N → ℂ | 0 ≤ ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_conj.comp (continuous_apply i)).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))
    have hsub : D ⊆ {c : Fin N → ℂ | 0 ≤ ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j} := fun c hc => hs ⟨c, hc⟩
    have := hcl.closure_subset_iff.2 hsub
    rw [hDd.closure_eq] at this
    exact this (Set.mem_univ c)
  filter_upwards [ae_all_iff.2 hq, ae_hermitian hI hP hρ] with s hs hh N
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, hh (i : ℕ) j, Complex.star_def, Complex.conj_conj]
  · have heq : star c ⬝ᵥ ((Matrix.of fun i j : Fin N => ρ i j s) *ᵥ c) =
        ∑ i : Fin N, conj (c i) * ∑ j : Fin N, ρ i j s * c j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def]
    rw [heq]
    exact hs N c

end UnboundedSpectral.MultiplicityEquivalence
