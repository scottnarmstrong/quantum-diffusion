module

public import UnboundedSpectral.Defs.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Examples for the definitions of `UnboundedSpectral.Defs`

Every definition is exhibited on the zero operator `zeroOp` on `ℂ` (domain all of `ℂ`): it is self-adjoint and essentially
self-adjoint, `(0 - z)⁻¹ = -z⁻¹` is its resolvent at `z ≠ 0`, `0` lies in its spectrum, `‖ψ‖² δ₀` is a spectral measure of `ψ`,
`f ↦ f 0 • id` is its Borel calculus, `e^{-it·0} = id`, `1_B(0) = 1_B(0) • id`, its spectrum is purely absolutely continuous in
`[1, 2]` (it has no spectrum there), the boundary value of `z ↦ z` at `E` is `E`. The rank form of infinite multiplicity needs
an infinite-dimensional space: it is exhibited on `ℓ²(ℕ)` for the map `f ↦ (∫_{[0,1]} f) • id` (the calculus of no operator, but
`HasInfiniteMultiplicityAE` reads only the map), whose spectral densities on `[0, 1]` over the standard basis form the identity
matrix.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace UnboundedSpectral.Examples

/-- The zero operator on `ℂ`, with domain all of `ℂ`. -/
noncomputable def zeroOp : ℂ →ₗ.[ℂ] ℂ :=
  (0 : ℂ →L[ℂ] ℂ).toPMap ⊤

theorem zeroOp_apply (x : zeroOp.domain) : zeroOp x = 0 := rfl

theorem zeroOp_isSelfAdjoint : IsSelfAdjoint zeroOp := by
  rw [LinearPMap.isSelfAdjoint_def, zeroOp,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ (by simp)]
  simp

theorem zeroOp_closure : zeroOp.closure = zeroOp := by
  have hc : zeroOp.IsClosed := zeroOp_isSelfAdjoint.isClosed
  rw [LinearPMap.closure_def hc.isClosable]
  refine (LinearPMap.eq_of_eq_graph ?_).symm
  rw [← hc.isClosable.choose_spec]
  exact (IsClosed.submodule_topologicalClosure_eq hc).symm

example : IsEssentiallySelfAdjoint zeroOp := by
  rw [IsEssentiallySelfAdjoint, zeroOp_closure]
  exact zeroOp_isSelfAdjoint

theorem zeroOp_isResolvent {z : ℂ} (hz : z ≠ 0) : IsResolvent zeroOp z (-(z⁻¹ • ContinuousLinearMap.id ℂ ℂ)) := by
  refine ⟨fun y => ⟨Submodule.mem_top, ?_⟩, fun x => ?_⟩
  · rw [zeroOp_apply]
    simp [hz]
  · rw [zeroOp_apply]
    simp [hz]

example : IsResolvent zeroOp 1 (-((1 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ)) := zeroOp_isResolvent one_ne_zero

example : (1 : ℂ) ∈ resolventSet zeroOp := ⟨_, zeroOp_isResolvent one_ne_zero⟩

example : (0 : ℂ) ∈ spectrum zeroOp := by
  rintro ⟨R, hR, -⟩
  obtain ⟨h, h1⟩ := hR 1
  rw [zeroOp_apply] at h1
  simp at h1

example : IsResolventFamily zeroOp (fun z => -(z⁻¹ • ContinuousLinearMap.id ℂ ℂ)) := by
  intro z hz
  exact zeroOp_isResolvent (fun h => hz (by simp [h]))

example : HasBoundaryValue (fun z : ℂ => z) 3 3 := by
  unfold HasBoundaryValue
  have : Tendsto (fun η : ℝ => ((3 : ℝ) : ℂ) + (η : ℂ) * Complex.I) (𝓝 0) (𝓝 ((3 : ℝ) : ℂ)) := by
    have hc : Continuous (fun η : ℝ => ((3 : ℝ) : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
    simpa using hc.tendsto 0
  exact this.mono_left nhdsWithin_le_nhds

/-- `‖ψ‖² δ₀` is the spectral measure of `ψ` for the zero operator. -/
theorem zeroOp_isSpectralMeasure (ψ : ℂ) :
    IsSpectralMeasure zeroOp ψ (ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac 0) := by
  refine ⟨⟨by simp⟩, fun z hz φ hφ => ?_⟩
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  rw [zeroOp_apply, zero_sub] at hφ
  have hφ' : (φ : ℂ) = -ψ / z := by
    field_simp
    rw [← hφ, smul_eq_mul]
    ring
  rw [integral_smul_measure, integral_dirac, hφ', ENNReal.toReal_ofReal (by positivity)]
  simp only [Complex.ofReal_zero, zero_sub, RCLike.inner_apply, Complex.real_smul]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  field_simp

/-- `f ↦ f 0 • id` is the Borel functional calculus of the zero operator. -/
noncomputable def zeroCalc (f : ℝ → ℂ) : ℂ →L[ℂ] ℂ :=
  f 0 • ContinuousLinearMap.id ℂ ℂ

theorem zeroCalc_inner (f : ℝ → ℂ) (ψ : ℂ) :
    ⟪ψ, zeroCalc f ψ⟫_ℂ = ∫ s, f s ∂(ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac (0 : ℝ)) := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), zeroCalc]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply,
    smul_eq_mul, Complex.real_smul]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  ring

example : IsBorelCalculus zeroOp zeroCalc :=
  ⟨zeroOp_isSelfAdjoint, fun ψ => ⟨_, zeroOp_isSpectralMeasure ψ, fun f _ _ => zeroCalc_inner f ψ⟩⟩

example (f : ℝ → ℂ) : IsFunctionOf zeroOp f (zeroCalc f) :=
  ⟨zeroOp_isSelfAdjoint, fun ψ => ⟨_, zeroOp_isSpectralMeasure ψ, zeroCalc_inner f ψ⟩⟩

example (B : Set ℝ) : IsSpectralProjection zeroOp B (zeroCalc (B.indicator 1)) :=
  ⟨zeroOp_isSelfAdjoint, fun ψ => ⟨_, zeroOp_isSpectralMeasure ψ, zeroCalc_inner _ ψ⟩⟩

example : IsUnitaryGroup zeroOp (fun _ => ContinuousLinearMap.id ℂ ℂ) := by
  refine ⟨zeroOp_isSelfAdjoint, fun ψ => ⟨_, zeroOp_isSpectralMeasure ψ, fun t => ?_⟩⟩
  have := zeroCalc_inner (fun s : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (s : ℂ)))) ψ
  simp only [zeroCalc, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at this
  exact this

example (ψ : ℂ) : IsSpectralMeasureOfCalculus zeroCalc ψ (ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac 0) := by
  intro B hB
  rw [Measure.smul_apply, Measure.dirac_apply' _ hB, zeroCalc]
  by_cases h : (0 : ℝ) ∈ B
  · simp [h]
  · simp [h]

example : IsPurelyACOn zeroCalc (Set.Icc 1 2) := by
  intro N hN _ _
  have h0 : (0 : ℝ) ∉ N := fun h => by
    have := (hN h).1
    norm_num at this
  simp [zeroCalc, h0]

/-- The map `f ↦ (∫_{[0,1]} f) • id` on `ℓ²(ℕ)`. -/
noncomputable def lebCalc (f : ℝ → ℂ) : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (∫ s in Set.Icc (0 : ℝ) 1, f s) • ContinuousLinearMap.id ℂ _

/-- The standard basis of `ℓ²(ℕ)`. -/
noncomputable def basisN (i : ℕ) : lp (fun _ : ℕ => ℂ) 2 :=
  lp.single 2 i (1 : ℂ)

/-- The identity matrix, as a family of constant densities. -/
def deltaDens (i j : ℕ) (_ : ℝ) : ℂ :=
  if i = j then 1 else 0

theorem lebCalc_inner {B : Set ℝ} (hB : B ⊆ Set.Icc 0 1) (hBm : MeasurableSet B) (i j : ℕ) :
    ⟪basisN i, lebCalc (B.indicator 1) (basisN j)⟫_ℂ = ∫ s in B, deltaDens i j s := by
  have h1 : ∫ s in Set.Icc (0 : ℝ) 1, B.indicator (1 : ℝ → ℂ) s = volume.real B • (1 : ℂ) := by
    rw [setIntegral_indicator hBm, Set.inter_eq_right.mpr hB]
    simp
  rw [lebCalc, h1, basisN, basisN]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    lp.inner_single_left, lp.single_apply, deltaDens, setIntegral_const]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem deltaDens_isSpectralDensityOn : IsSpectralDensityOn lebCalc basisN (Set.Icc 0 1) deltaDens :=
  fun i j => ⟨integrableOn_const (by simp), fun _ hB hBm => lebCalc_inner hB hBm i j⟩

example : HasInfiniteMultiplicityAE lebCalc basisN (Set.Icc 0 1) := by
  refine ⟨⟨_, deltaDens_isSpectralDensityOn⟩, fun ρ hρ => ?_⟩
  have hae : ∀ i j : ℕ, ρ i j =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] deltaDens i j := by
    intro i j
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => (hρ i j).1.integrableOn)
      (fun _ _ _ => (integrable_const _).integrableOn) (fun t ht _ => ?_)
    rw [Measure.restrict_restrict ht, ← (hρ i j).2 _ Set.inter_subset_right
      (ht.inter measurableSet_Icc), lebCalc_inner Set.inter_subset_right (ht.inter measurableSet_Icc)]
  have hall : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ i j : ℕ, ρ i j s = deltaDens i j s := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hae i
  filter_upwards [hall] with s hs k
  refine ⟨Finset.range k, le_of_eq ?_⟩
  have hm : (Matrix.of fun i j : (Finset.range k : Finset ℕ) => ρ i j s) = 1 := by
    ext i j
    simp only [Matrix.of_apply, hs, deltaDens, Matrix.one_apply, Subtype.ext_iff]
  rw [hm, Matrix.rank_one]
  simp

end UnboundedSpectral.Examples
