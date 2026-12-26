module

public import QD.Defs.M14.Shells
public import QD.Lib.ExtendCube
public import QD.Lib.ExtendCubeMem
public import QD.Lib.LatticeSelfAdjoint
public import QD.Lib.Walk
public import QD.Lib.WindowCalc
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Proposition 19.3: vectors on finite sets of sites, and the density of the shell bounds (ii)

proof of Proposition 19.3. The shell bounds (ii) give the spectral measures of vectors on `𝖢⁺` on indicators of Borel
subsets of `𝒥`; polarization gives every bounded Borel function vanishing off `𝒥`.
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Shells

open QD.Lib.WindowCalc

open QD.Lib.ExtendCube

variable {M : ℕ} {S : Finset Site}

lemma ext_add (u v : S × Fin M → ℂ) : extendCubeVec (u + v) = extendCubeVec u + extendCubeVec v :=
  map_add (Fintype.linearCombination ℂ fun p : S × Fin M => basisVec p.1.1 p.2) u v

lemma ext_smul (c : ℂ) (u : S × Fin M → ℂ) : extendCubeVec (c • u) = c • extendCubeVec u :=
  map_smul (Fintype.linearCombination ℂ fun p : S × Fin M => basisVec p.1.1 p.2) c u

lemma restrict_ext (u : S × Fin M → ℂ) : restrictToCube S (extendCubeVec u) = u := by
  funext p
  rw [restrictToCube, extendCubeVec_apply, dite_eq_left p.1.2]

lemma ext_restrict {φ : Hil M} (h : ∀ a : Site × Fin M, φ a ≠ 0 → a.1 ∈ S) :
    extendCubeVec (restrictToCube S φ) = φ := by
  refine lp.ext (funext fun a => ?_)
  rw [extendCubeVec_apply]
  split_ifs with ha
  · rfl
  · by_contra k
    exact ha (h a (Ne.symm k))

lemma inner_ext_left (u : S × Fin M → ℂ) (φ : Hil M) :
    ⟪extendCubeVec u, φ⟫_ℂ = star u ⬝ᵥ restrictToCube S φ := by
  rw [extendCubeVec, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_left, basisVec, lp.inner_single_left]
  simp [restrictToCube]

lemma norm_ext (u : S × Fin M → ℂ) : ‖extendCubeVec u‖ = vecNorm2 u := by
  have h : ((‖extendCubeVec u‖ ^ 2 : ℝ) : ℂ) = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_ext_left, restrict_ext]
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul (u p)
  rw [vecNorm2, ← Complex.ofReal_injective h, Real.sqrt_sq (norm_nonneg _)]

/-- A quadratic form over `ℂ` which vanishes identically has the zero matrix. -/
lemma matrix_eq_zero_of_form {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (h : ∀ v : ι → ℂ, star v ⬝ᵥ (X *ᵥ v) = 0) : X = 0 := by
  ext a b
  have hdiag : ∀ i, X i i = 0 := by
    intro i
    simpa [Pi.single_star] using h (Pi.single i 1)
  have key : ∀ c : ℂ, c * X a b + conj c * X b a = 0 := by
    intro c
    have k := h (Pi.single a 1 + Pi.single b c)
    simp [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single, hdiag] at k
    linear_combination k
  have h1 := key 1
  have h2 := key I
  rw [map_one] at h1
  rw [Complex.conj_I] at h2
  rw [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * h1 - (I / 2 : ℂ) * h2 + ((X a b - X b a) / 2) * Complex.I_sq

variable {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {K j₁ j₂ : ℝ}
  {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}

lemma integrableOn_weighted (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) {g : ℝ → ℂ} (hg : BddBorel g)
    (a b : shellBall x₀ (l + 1) × Fin M) : IntegrableOn (fun s => g s * Y s a b) (Set.Icc j₁ j₂) := by
  obtain ⟨C, hC⟩ := hg.2
  have hm : Measurable fun s => (Set.Icc j₁ j₂).indicator Y s a b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hY.2.1.1)
  have hae : (fun s => g s * (Set.Icc j₁ j₂).indicator Y s a b) =ᵐ[volume.restrict (Set.Icc j₁ j₂)]
      fun s => g s * Y s a b := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Set.indicator_of_mem hs]
  have hsm : AEStronglyMeasurable (fun s => g s * (Set.Icc j₁ j₂).indicator Y s a b)
      (volume.restrict (Set.Icc j₁ j₂)) := (hg.1.mul hm).aestronglyMeasurable
  refine Integrable.of_bound (hsm.congr hae) (C * K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  have h1 : ‖Y s a b‖ ≤ K := (QD.Lib.Walk.norm_entry_le_norm (Y s) a b).trans (hY.2.1.2.1 s hs).2
  exact mul_le_mul (hC s) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC s))

lemma form_expand (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) {g : ℝ → ℂ} (hg : BddBorel g)
    (v v' : shellBall x₀ (l + 1) × Fin M → ℂ) :
    (fun s => g s * (star v ⬝ᵥ (Y s *ᵥ v'))) =
        (fun s => ∑ a, ∑ b, (star v a * v' b) * (g s * Y s a b)) ∧
      IntegrableOn (fun s => g s * (star v ⬝ᵥ (Y s *ᵥ v'))) (Set.Icc j₁ j₂) ∧
      ∫ s in Set.Icc j₁ j₂, g s * (star v ⬝ᵥ (Y s *ᵥ v')) =
        ∑ a, ∑ b, (star v a * v' b) * ∫ s in Set.Icc j₁ j₂, g s * Y s a b := by
  have he : (fun s => g s * (star v ⬝ᵥ (Y s *ᵥ v'))) =
      fun s => ∑ a, ∑ b, (star v a * v' b) * (g s * Y s a b) := by
    funext s
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun s => (star v a * v' b) * (g s * Y s a b)) (volume.restrict (Set.Icc j₁ j₂)) :=
    fun a b => (integrableOn_weighted hY hg a b).const_mul _
  have hi' : ∀ a, Integrable (fun s => ∑ b, (star v a * v' b) * (g s * Y s a b)) (volume.restrict (Set.Icc j₁ j₂)) :=
    fun a => integrable_finsetSum _ fun b _ => hi a b
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun a _ => hi' a
  · rw [he, integral_finsetSum _ fun a _ => hi' a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

/-- The diagonal elements: the shell bounds (ii) identify the spectral measure of a vector on `𝖢⁺` on `𝒥`. -/
lemma inner_window_self (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) {h : ℝ → ℂ} (hh : Window j₁ j₂ h)
    (u : shellBall x₀ (l + 1) × Fin M → ℂ) :
    ⟪extendCubeVec u, Φ h (extendCubeVec u)⟫_ℂ =
      ((Real.pi : ℂ))⁻¹ * ∫ s in Set.Icc j₁ j₂, h s * (star u ⬝ᵥ (Y s *ᵥ u)) := by
  set q : ℝ → ℂ := fun s => star u ⬝ᵥ (Y s *ᵥ u) with hq
  obtain ⟨μ, hμ, hint⟩ := hΦ.2 (extendCubeVec u)
  have := hμ.1
  have hqi : IntegrableOn q (Set.Icc j₁ j₂) := by
    have h1 := (form_expand hY (g := fun _ => 1) ⟨measurable_const, 1, fun _ => norm_one.le⟩ u u).2.1
    simpa only [one_mul] using h1
  have hq0 : ∀ s ∈ Set.Icc j₁ j₂, 0 ≤ (q s).re ∧ q s = ((q s).re : ℂ) := by
    intro s hs
    have k := (hY.2.1.2.1 s hs).1.dotProduct_mulVec_nonneg u
    obtain ⟨k1, k2⟩ := Complex.nonneg_iff.1 k
    exact ⟨k1, Complex.ext rfl (by simpa using k2.symm)⟩
  set d : ℝ → ℝ := fun s => (q s).re / Real.pi with hd
  have hdi : IntegrableOn d (Set.Icc j₁ j₂) := hqi.re.div_const _
  have hmeas : μ.restrict (Set.Icc j₁ j₂) =
      (volume.restrict (Set.Icc j₁ j₂)).withDensity fun s => ENNReal.ofReal (d s) := by
    refine Measure.ext fun B hB => ?_
    have hBJ : MeasurableSet (B ∩ Set.Icc j₁ j₂) := hB.inter measurableSet_Icc
    have h1 := hY.2.1.2.2 u u _ hBJ Set.inter_subset_right
    have hind : BddBorel ((B ∩ Set.Icc j₁ j₂).indicator 1) := by
      refine ⟨measurable_one.indicator hBJ, 1, fun s => ?_⟩
      exact (norm_indicator_le_norm_self (1 : ℝ → ℂ) s).trans (by simp)
    rw [hint _ hind.1 hind.2, integral_indicator hBJ] at h1
    simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one] at h1
    have h2 : ∫ s in B ∩ Set.Icc j₁ j₂, q s = ((∫ s in B ∩ Set.Icc j₁ j₂, (q s).re : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun hBJ fun s hs => (hq0 s hs.2).2
    rw [h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h1
    have h3 : μ.real (B ∩ Set.Icc j₁ j₂) = ∫ s in B ∩ Set.Icc j₁ j₂, d s := by
      rw [Complex.ofReal_injective h1, hd]
      change _ = ∫ s in B ∩ Set.Icc j₁ j₂, (q s).re / Real.pi
      rw [integral_div, inv_mul_eq_div]
    rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB,
      ← ofReal_integral_eq_lintegral_ofReal (hdi.mono_set Set.inter_subset_right), ← h3, ofReal_measureReal]
    filter_upwards [ae_restrict_mem hBJ] with s hs
    exact div_nonneg (hq0 s hs.2).1 Real.pi_pos.le
  rw [hint _ hh.1.1 hh.1.2, ← setIntegral_eq_integral_of_forall_compl_eq_zero hh.2, hmeas,
    integral_withDensity_eq_integral_toReal_smul₀ hdi.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  change (ENNReal.ofReal (d s)).toReal • h s = (Real.pi : ℂ)⁻¹ * (h s * q s)
  have hds : 0 ≤ d s := div_nonneg (hq0 s hs).1 Real.pi_pos.le
  rw [ENNReal.toReal_ofReal hds, Complex.real_smul, (hq0 s hs).2, hd]
  push_cast
  ring

/-- **The density on `𝒥`** of the spectral measures of vectors on `𝖢⁺`, for windowed functions. -/
lemma inner_window (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) {h : ℝ → ℂ} (hh : Window j₁ j₂ h)
    (v v' : shellBall x₀ (l + 1) × Fin M → ℂ) :
    ⟪extendCubeVec v, Φ h (extendCubeVec v')⟫_ℂ =
      ((Real.pi : ℂ))⁻¹ * ∫ s in Set.Icc j₁ j₂, h s * (star v ⬝ᵥ (Y s *ᵥ v')) := by
  set e : shellBall x₀ (l + 1) × Fin M → Hil M := fun p => basisVec p.1.1 p.2 with he
  set X : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ := fun a b =>
    ⟪e a, Φ h (e b)⟫_ℂ - (Real.pi : ℂ)⁻¹ * ∫ s in Set.Icc j₁ j₂, h s * Y s a b with hX
  have key : ∀ w w' : shellBall x₀ (l + 1) × Fin M → ℂ,
      star w ⬝ᵥ (X *ᵥ w') = ⟪extendCubeVec w, Φ h (extendCubeVec w')⟫_ℂ -
        ((Real.pi : ℂ))⁻¹ * ∫ s in Set.Icc j₁ j₂, h s * (star w ⬝ᵥ (Y s *ᵥ w')) := by
    intro w w'
    have h1 : ⟪extendCubeVec w, Φ h (extendCubeVec w')⟫_ℂ = ∑ a, ∑ b, (star w a * w' b) * ⟪e a, Φ h (e b)⟫_ℂ := by
      rw [extendCubeVec, extendCubeVec, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, Pi.star_apply, ← mul_assoc]
      rfl
    rw [h1, (form_expand hY hh.1 w w').2.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hX]; ring
  have hX0 : X = 0 := matrix_eq_zero_of_form X fun w => by
    rw [key, inner_window_self hΦ hY hh, sub_self]
  have k := key v v'
  rw [hX0, Matrix.zero_mulVec, dotProduct_zero] at k
  exact sub_eq_zero.1 k.symm

end QD.Shells
