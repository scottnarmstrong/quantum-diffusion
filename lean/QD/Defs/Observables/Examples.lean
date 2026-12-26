module

public import QD.Defs.Observables.Position

/-!
# Examples for the definitions of `QD.Defs.Observables`

`N(a, 0) = δ_a`; the mixture of `N(0, 2 Id)` against Lebesgue measure on `[0, 1]` is `N(0, 2 Id)`; a constant family
converges weakly; `d_BL(ν, ν) = 0`; constant functions are Hölder; `1 ⪯ Id ⪯ 1`; for the calculus `Φ₀ f = f(0) • id` (that of
the zero operator) `e^{-it·0} = id`, the filter with `χ ≡ 1` keeps the state; `P_x e_{y,o} = 1_{x = y} e_{y,o}`, so the basis
vector `e_{y,o}` has position measure `δ_{y/r}`, squared displacement `|y - x₀|²` (finite), second-moment matrix
`(y - x₀)(y - x₀)ᵗ`, and (for `Φ₀`, `χ ≡ 1`, so `Z_H = 1`) position law `δ_{y/r}`; a basis vector is a local preparation of
radius `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix ProbabilityTheory

namespace QD.ObservablesExamples

/-- `N(a, 0) = δ_a` (paper, §1.1). -/
theorem gaussianLaw_zero (a : R3) : gaussianLaw a 0 = Measure.dirac a := by
  simp [gaussianLaw, multivariateGaussian, Measure.map_const]

/-- The mixture of `N(0, 2 Id)` against Lebesgue measure on `[0, 1]` is `N(0, 2 Id)`. -/
example : gaussianMixture volume (Set.Icc 0 1) (fun _ => 1) = gaussianLaw 0 ((2 : ℝ) • 1) := by
  ext s hs
  rw [gaussianMixture, Measure.bind_apply hs measurable_const.aemeasurable]
  simp [lintegral_const, Real.volume_Icc]

example {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ν : Measure X) :
    TendstoWeakly (fun _ : ℕ => ν) atTop ν :=
  fun _ _ _ => tendsto_const_nhds

example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) : dBL ν ν = 0 := by
  simp [dBL]

example (I : Set ℝ) : IsHolderRealOn (fun _ => 1) I :=
  ⟨0, 1, one_pos, le_rfl, fun _ _ _ _ => by simp⟩

example (I : Set ℝ) : IsHolderMatOn (fun _ => 1) I :=
  ⟨0, 1, one_pos, le_rfl, fun _ _ _ _ => by simp [matOpNorm]⟩

example : IsLoewnerBetween 1 1 1 := fun ξ => by
  simp

/-- The calculus of the zero operator on `𝓗`: `f ↦ f(0) • id`. -/
noncomputable def zeroCalc (M : ℕ) (f : ℝ → ℂ) : Hil M →L[ℂ] Hil M :=
  f 0 • ContinuousLinearMap.id ℂ (Hil M)

example (M : ℕ) (t : ℝ) : evol (zeroCalc M) t = ContinuousLinearMap.id ℂ (Hil M) := by
  simp [evol, zeroCalc]

example (M : ℕ) (E δ r t : ℝ) (ψ : Hil M) : filteredState (zeroCalc M) (fun _ => 1) E δ r t ψ = ψ := by
  simp [filteredState, evol, zeroCalc, filterFn]

example (M : ℕ) (E δ : ℝ) (ψ : Hil M) : filterMass (zeroCalc M) (fun _ => 1) E δ ψ = ‖ψ‖ ^ 2 := by
  simp [filterMass, zeroCalc, filterFn]

example (χ : ℝ → ℝ) (E δ : ℝ) : filterFn χ E δ E = (χ 0 : ℂ) := by
  simp [filterFn]

/-- `P_x e_{y,o} = e_{y,o}` if `x = y` and `0` otherwise. -/
theorem siteProjection_basisVec (M : ℕ) (x y : Site) (o : Fin M) :
    siteProjection M x (basisVec y o) = if x = y then basisVec y o else 0 := by
  split_ifs with h
  · subst h
    exact (Submodule.starProjection_eq_self_iff).2 (Submodule.subset_span ⟨o, rfl⟩)
  · refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    have hle : siteSubspace M x ≤ (ℂ ∙ basisVec y o)ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨o', rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      classical
      rw [basisVec, lp.inner_single_left, basisVec,
        lp.single_apply_ne (E := fun _ : Site × Fin M => ℂ) 2 (x, o') 1 (fun h' => h (Prod.ext_iff.1 h').1.symm)]
      simp
    exact (Submodule.isOrtho_iff_le.2 hle).symm.le (Submodule.mem_span_singleton_self _)

/-- `‖P_x e_{y,o}‖² = 1_{x = y}`. -/
theorem norm_siteProjection_basisVec (M : ℕ) (x y : Site) (o : Fin M) :
    ‖siteProjection M x (basisVec y o)‖ ^ 2 = if x = y then 1 else 0 := by
  rw [siteProjection_basisVec]
  split_ifs <;> simp [basisVec, lp.norm_single (show (0 : ENNReal) < 2 by norm_num)]

/-- The position measure of `e_{y,o}` is the Dirac mass at `y/r`. -/
theorem posMeasure_basisVec (M : ℕ) (y : Site) (o : Fin M) (r : ℝ) :
    posMeasure M (basisVec y o) r = Measure.dirac (r⁻¹ • Site.toE y) := by
  ext s hs
  rw [posMeasure, Measure.sum_apply _ hs]
  simp_rw [norm_siteProjection_basisVec]
  simp only [Measure.smul_apply, apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero, smul_eq_mul,
    ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq y _

/-- The squared displacement of `e_{y,o}` about `x₀` is `|y - x₀|²`. -/
example (M : ℕ) (y : Site) (o : Fin M) (x₀ : Site) :
    sqDisplacement M (basisVec y o) x₀ = Site.norm (y - x₀) ^ 2 := by
  simp [sqDisplacement, norm_siteProjection_basisVec]

example (M : ℕ) (y : Site) (o : Fin M) (x₀ : Site) : HasFiniteSqDisplacement M (basisVec y o) x₀ := by
  refine summable_of_ne_finset_zero (s := {y}) fun x hx => ?_
  simp [norm_siteProjection_basisVec, Finset.mem_singleton.not.1 hx]

/-- The second-moment matrix of `e_{y,o}` about `x₀` is `(y - x₀)(y - x₀)ᵗ`. -/
example (M : ℕ) (y : Site) (o : Fin M) (x₀ : Site) :
    secondMomentMatrix M (basisVec y o) x₀ = Matrix.of fun i j => ((y - x₀) i : ℝ) * ((y - x₀) j : ℝ) := by
  ext i j
  simp [secondMomentMatrix, norm_siteProjection_basisVec]

/-- For the calculus of the zero operator and `χ ≡ 1`, the position law of `e_{y,o}` is `δ_{y/r}`. -/
example (M : ℕ) (y : Site) (o : Fin M) (E δ r t : ℝ) :
    positionLaw (zeroCalc M) (fun _ => 1) E δ r t (basisVec y o) = Measure.dirac (r⁻¹ • Site.toE y) := by
  have hm : filterMass (zeroCalc M) (fun _ => 1) E δ (basisVec y o) = 1 := by
    simp [filterMass, zeroCalc, filterFn, basisVec, lp.norm_single (show (0 : ENNReal) < 2 by norm_num)]
  have hs : filteredState (zeroCalc M) (fun _ => 1) E δ r t (basisVec y o) = basisVec y o := by
    simp [filteredState, evol, zeroCalc, filterFn]
  rw [positionLaw, hm, hs, posMeasure_basisVec]
  simp

/-- A basis vector `e_{x₀, o}` is a local preparation of radius `0` about `x₀`. -/
example (x₀ : Site) : IsLocalPreparation 1 0 x₀ (basisVec x₀ 0) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [basisVec, lp.norm_single (by norm_num)]
    simp
  · have hxa : a = (x₀, 0) := by
      by_contra h
      exact ha (lp.single_apply_ne (E := fun _ : Site × Fin 1 => ℂ) 2 (x₀, 0) 1 h)
    subst hxa
    simp [Site.norm1]

end QD.ObservablesExamples
