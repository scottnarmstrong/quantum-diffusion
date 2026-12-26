module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.WienerBasic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic.Abel

/-!
# The Brownian bridge and the reconstruction of Brownian motion

On the path space `WienerPath ι = C([0,1], ℝ^ι)` write `γ` for a path. The **bridge** of `γ` is
`b_t = γ_t - t γ_1`, a path with `b_0 = γ_0` and `b_1 = 0`; the **reconstruction** from a bridge
and an endpoint is `(b, z) ↦ (t ↦ b_t + t z)`.

* `bridgeMap`, `reconstruct`: these two maps, with `reconstruct (bridgeMap γ, γ 1) = γ`
  (`reconstruct_bridgeMap`) and the joint measurability of `reconstruct`
  (`measurable_reconstruct`, `measurable_reconstruct_eval`).
* `bridgeLaw ι`: the law of the bridge `b = bridgeMap W` under the Wiener measure.
* `indepFun_bridgeMap_eval_one`: **the bridge is independent of the endpoint `W_1`.**
* `wienerMeasure_eq_map_reconstruct`: **Brownian motion is reconstructed from an independent
  bridge and an independent `N(0, I)` endpoint:** `wienerMeasure ι` is the image of
  `bridgeLaw ι ⊗ stdGaussian` under `reconstruct`.
* `withDensity_wienerMeasure_endpoint`: tilting the Wiener measure by a density of the endpoint,
  `f(W_1)`, keeps the same bridge and tilts the endpoint: the tilted law is the image of
  `bridgeLaw ι ⊗ (stdGaussian.withDensity f)` under `reconstruct`.
* `isGaussianProcess_bridgeLaw`, `covariance_eval_bridgeLaw`: the bridge is a centred Gaussian
  process with covariance `δ_{ij} (min(s, t) - s t)`.

**Credit.** The strategy (the bridge and the terminal value are jointly Gaussian and uncorrelated,
hence independent; the path is reconstructed from the bridge and the terminal value; a density
of the terminal value tilts only the terminal Gaussian) is that of the scalar finite-horizon
change of drift in the DOZZ repository (`DOZZ/Brownian/Barrier/GaussianTilting.lean`:
`brownianBridgePath`, `brownianBridgePath_indep_terminal`, `brownianBridgeReconstruct_original`,
`brownianFiniteTilt_bridge_terminal_map`, by Scott Armstrong and Amélie Loher). The statements and
proofs here are written afresh for the canonical `ℝ^ι`-valued Wiener measure on
`C([0,1], ℝ^ι)` at terminal time `1`, using Mathlib's criterion
`IsGaussianProcess.indepFun_of_covariance_eq_zero` and the covariance of the coordinate process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.FollmerDrift.Wiener

section Maps

variable {ι : Type*} [Fintype ι]

/-- The **bridge** of a path: `bridgeMap γ = (t ↦ γ t - t • γ 1)`. -/
noncomputable def bridgeMap (γ : WienerPath ι) : WienerPath ι where
  toFun t := γ t - (t : ℝ) • γ 1
  continuous_toFun := γ.continuous.sub (continuous_subtype_val.smul continuous_const)

/-- The **reconstruction** of a path from a bridge and an endpoint:
`reconstruct (b, z) = (t ↦ b t + t • z)`. -/
noncomputable def reconstruct (p : WienerPath ι × EuclideanSpace ℝ ι) : WienerPath ι where
  toFun t := p.1 t + (t : ℝ) • p.2
  continuous_toFun := p.1.continuous.add (continuous_subtype_val.smul continuous_const)

/-- The bridge `b_t = γ_t - t γ_1`. -/
@[simp] lemma bridgeMap_apply (γ : WienerPath ι) (t : unitInterval) :
    bridgeMap γ t = γ t - (t : ℝ) • γ 1 := rfl

/-- The reconstructed path `t ↦ b_t + t z`. -/
@[simp] lemma reconstruct_apply (p : WienerPath ι × EuclideanSpace ℝ ι) (t : unitInterval) :
    reconstruct p t = p.1 t + (t : ℝ) • p.2 := rfl

/-- **Reconstruction:** a path is recovered from its bridge and its endpoint. -/
@[simp] lemma reconstruct_bridgeMap (γ : WienerPath ι) :
    reconstruct (bridgeMap γ, γ 1) = γ := by
  ext t : 1
  simp

/-- A bridge ends at the origin. -/
lemma bridgeMap_one (γ : WienerPath ι) : bridgeMap γ 1 = 0 := by
  simp

/-- The bridge of a reconstructed path is the bridge of its first component. -/
lemma bridgeMap_reconstruct (b : WienerPath ι) (z : EuclideanSpace ℝ ι) :
    bridgeMap (reconstruct (b, z)) = bridgeMap b := by
  ext t : 1
  simp [smul_add, sub_add_eq_sub_sub]
  abel

/-- The endpoint of a reconstructed path is the endpoint of the bridge shifted by the new
endpoint. -/
lemma reconstruct_apply_one (b : WienerPath ι) (z : EuclideanSpace ℝ ι) :
    reconstruct (b, z) 1 = b 1 + z := by
  simp

/-- A path ending at the origin is its own bridge. -/
lemma bridgeMap_eq_self_of_apply_one {b : WienerPath ι} (hb : b 1 = 0) : bridgeMap b = b := by
  ext t : 1
  simp [hb]

/-- The bridge map is measurable. -/
lemma measurable_bridgeMap : Measurable (bridgeMap (ι := ι)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval_const t).measurable.sub
    ((continuous_eval_const (1 : unitInterval)).measurable.const_smul (t : ℝ))

/-- **Joint measurability of the reconstruction map** on `C([0,1], ℝ^ι) × ℝ^ι`. -/
lemma measurable_reconstruct : Measurable (reconstruct (ι := ι)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact ((continuous_eval_const t).measurable.comp measurable_fst).add
    (measurable_snd.const_smul (t : ℝ))

end Maps

variable (ι : Type*) [Fintype ι]

/-- **The law of the Brownian bridge** `b_t = W_t - t W_1` of the Wiener measure. -/
noncomputable def bridgeLaw : Measure (WienerPath ι) :=
  (wienerMeasure ι).map bridgeMap

/-- Bridges end at the origin almost surely (indeed everywhere). -/
lemma bridgeLaw_ae_apply_one : ∀ᵐ b ∂(bridgeLaw ι), b 1 = 0 := by
  unfold bridgeLaw
  have hm : MeasurableSet {b : WienerPath ι | b 1 = 0} :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
      (continuous_eval_const (1 : unitInterval)).measurable
  rw [ae_map_iff measurable_bridgeMap.aemeasurable hm]
  exact Filter.Eventually.of_forall fun γ => bridgeMap_one γ

/-- The endpoint `W_1` of the Wiener measure is a standard Gaussian vector. -/
lemma map_eval_one_wienerMeasure :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ 1) = stdGaussian (EuclideanSpace ℝ ι) := by
  rw [map_eval_wienerMeasure, ← gaussianVec_one]
  simp

section Independence

/-- **The bridge is independent of the endpoint `W_1`.** -/
theorem indepFun_bridgeMap_eval_one :
    IndepFun (bridgeMap (ι := ι)) (fun γ : WienerPath ι => γ 1) (wienerMeasure ι) := by
  classical
  have hGP := isGaussianProcess_wienerMeasure ι
  let X : ι × unitInterval → WienerPath ι → ℝ := fun p γ => γ p.2 p.1 - (p.2 : ℝ) * γ 1 p.1
  let Y : ι → WienerPath ι → ℝ := fun i γ => γ 1 i
  have hXY : IsGaussianProcess (Sum.elim X Y) (wienerMeasure ι) := by
    refine hGP.of_isGaussianProcess ?_
    rintro (p | i)
    · exact ⟨{(p.1, p.2), (p.1, 1)},
        { toFun x := x ⟨(p.1, p.2), by simp⟩ - (p.2 : ℝ) * x ⟨(p.1, 1), by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by simp [X]⟩
    · exact ⟨{(i, 1)},
        { toFun x := x ⟨(i, 1), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, by simp [Y]⟩
  have mX : ∀ p, AEMeasurable (X p) (wienerMeasure ι) := fun p =>
    ((measurable_eval_coord p.2 p.1).sub
      ((measurable_eval_coord (1 : unitInterval) p.1).const_mul (p.2 : ℝ))).aemeasurable
  have mY : ∀ i, AEMeasurable (Y i) (wienerMeasure ι) :=
    fun i => (measurable_eval_coord (1 : unitInterval) i).aemeasurable
  have h2 : ∀ (r : unitInterval) (j : ι),
      MemLp (fun γ : WienerPath ι => γ r j) 2 (wienerMeasure ι) :=
    fun r j => (hGP.hasGaussianLaw_eval (j, r)).memLp_two
  have e1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hcov : ∀ p i, covariance (X p) (Y i) (wienerMeasure ι) = 0 := by
    intro p i
    change covariance (fun γ : WienerPath ι => γ p.2 p.1 - (p.2 : ℝ) * γ 1 p.1)
      (fun γ : WienerPath ι => γ 1 i) (wienerMeasure ι) = 0
    rw [covariance_fun_sub_left (h2 _ _) ((h2 _ _).const_mul _) (h2 _ _),
      covariance_const_mul_left]
    simp only [covariance_eval_wienerMeasure, e1]
    split_ifs
    · have h1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      rw [min_eq_left h1, min_self]
      simp
    · simp
  have hind := hXY.indepFun_of_covariance_eq_zero mX mY hcov
  rw [IndepFun_iff_Indep] at hind
  rw [IndepFun_iff_Indep]
  have h1 : MeasurableSpace.comap (bridgeMap (ι := ι)) inferInstance ≤
      MeasurableSpace.comap (fun γ (p : ι × unitInterval) => X p γ) MeasurableSpace.pi := by
    refine (measurable_iff_comap_le).1 ?_
    let _ : MeasurableSpace (WienerPath ι) :=
      MeasurableSpace.comap (fun γ (p : ι × unitInterval) => X p γ) MeasurableSpace.pi
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have hX : ∀ p, Measurable (fun γ : WienerPath ι => X p γ) := fun p =>
      (measurable_pi_apply p).comp (comap_measurable (fun γ (p : ι × unitInterval) => X p γ))
    have hfun : (fun γ : WienerPath ι => bridgeMap γ t) =
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ (fun γ (i : ι) => X (i, t) γ) := by
      funext γ
      ext i
      simp [X]
    rw [hfun]
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => hX (i, t))
  have h2' : MeasurableSpace.comap (fun γ : WienerPath ι => γ 1) inferInstance ≤
      MeasurableSpace.comap (fun γ (i : ι) => Y i γ) MeasurableSpace.pi := by
    have hΨ : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
    have hfun : (fun γ : WienerPath ι => γ 1) =
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ (fun γ (i : ι) => Y i γ) := by
      funext γ
      ext i
      simp [Y]
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind h1) h2'

/-- The joint law of the bridge and the endpoint is the product of their laws. -/
theorem map_bridgeMap_eval_one :
    (wienerMeasure ι).map (fun γ : WienerPath ι => (bridgeMap γ, γ 1)) =
      (bridgeLaw ι).prod (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map measurable_bridgeMap.aemeasurable
    (continuous_eval_const (1 : unitInterval)).measurable.aemeasurable).1
    (indepFun_bridgeMap_eval_one ι), map_eval_one_wienerMeasure]
  rfl

/-- **Reconstruction of Brownian motion from an independent bridge and endpoint:** the Wiener
measure is the image of `bridgeLaw ι ⊗ N(0, I)` under the reconstruction map
`(b, z) ↦ (t ↦ b t + t z)`. -/
theorem wienerMeasure_eq_map_reconstruct :
    wienerMeasure ι =
      ((bridgeLaw ι).prod (stdGaussian (EuclideanSpace ℝ ι))).map reconstruct := by
  rw [← map_bridgeMap_eval_one, Measure.map_map measurable_reconstruct
    (measurable_bridgeMap.prodMk (continuous_eval_const (1 : unitInterval)).measurable)]
  have : (reconstruct ∘ fun γ : WienerPath ι => (bridgeMap γ, γ 1)) = id := by
    funext γ
    simp
  rw [this, Measure.map_id]

/-- **Tilting the endpoint.** Tilting the Wiener measure by a density `f` of the endpoint `W_1`
keeps the bridge and tilts the endpoint: the tilted measure is the image under `reconstruct` of
the product of the bridge law and the tilted endpoint law. -/
theorem withDensity_wienerMeasure_endpoint {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    (wienerMeasure ι).withDensity (fun γ => f (γ 1)) =
      ((bridgeLaw ι).prod ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f)).map
        reconstruct := by
  have hev : Measurable (fun γ : WienerPath ι => f (γ 1)) :=
    hf.comp (continuous_eval_const (1 : unitInterval)).measurable
  rw [prod_withDensity_right hf, wienerMeasure_eq_map_reconstruct ι]
  refine Measure.ext fun A hA => ?_
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_map (hev.indicator hA) measurable_reconstruct,
    Measure.map_apply measurable_reconstruct hA, withDensity_apply _ (measurable_reconstruct hA),
    ← lintegral_indicator (measurable_reconstruct hA)]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ p ∂((bridgeLaw ι).prod (stdGaussian (EuclideanSpace ℝ ι))), p.1 1 = 0 :=
    (Measure.quasiMeasurePreserving_fst.ae (bridgeLaw_ae_apply_one ι))
  filter_upwards [hae] with p hp
  by_cases hpA : reconstruct p ∈ A
  · rw [Set.indicator_of_mem hpA, Set.indicator_of_mem (show p ∈ reconstruct ⁻¹' A from hpA)]
    simp [hp]
  · rw [Set.indicator_of_notMem hpA,
      Set.indicator_of_notMem (show p ∉ reconstruct ⁻¹' A from hpA)]

end Independence

section GaussianBridge

/-- The coordinate process of the bridge is a Gaussian process. -/
theorem isGaussianProcess_bridgeLaw :
    IsGaussianProcess (fun (p : ι × unitInterval) (b : WienerPath ι) => b p.2 p.1)
      (bridgeLaw ι) := by
  classical
  have hGP := isGaussianProcess_wienerMeasure ι
  refine isGaussianProcess_map measurable_bridgeMap (fun p => measurable_eval_coord p.2 p.1) ?_
  refine hGP.of_isGaussianProcess fun p => ⟨{(p.1, p.2), (p.1, 1)},
    { toFun x := x ⟨(p.1, p.2), by simp⟩ - (p.2 : ℝ) * x ⟨(p.1, 1), by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }, by simp⟩

/-- The coordinates of the bridge are centred. -/
theorem integral_eval_bridgeLaw (i : ι) (t : unitInterval) :
    ∫ b, b t i ∂(bridgeLaw ι) = 0 := by
  unfold bridgeLaw
  rw [integral_map measurable_bridgeMap.aemeasurable
    (measurable_eval_coord t i).aestronglyMeasurable]
  have h2 : ∀ (r : unitInterval), Integrable (fun γ : WienerPath ι => γ r i) (wienerMeasure ι) :=
    fun r => ((isGaussianProcess_wienerMeasure ι).hasGaussianLaw_eval (i, r)).integrable
  have : (fun γ : WienerPath ι => bridgeMap γ t i) =
      fun γ => γ t i - (t : ℝ) * γ 1 i := by
    funext γ
    simp
  rw [this, integral_sub (h2 t) ((h2 1).const_mul _), integral_const_mul,
    integral_eval_wienerMeasure, integral_eval_wienerMeasure]
  simp

/-- **Covariance of the Brownian bridge:** `cov(b_s^i, b_t^j) = δ_{ij} (min(s, t) - s t)`. -/
theorem covariance_eval_bridgeLaw [DecidableEq ι] (i j : ι) (s t : unitInterval) :
    covariance (fun b : WienerPath ι => b s i) (fun b : WienerPath ι => b t j) (bridgeLaw ι) =
      if i = j then min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) else 0 := by
  have h2 : ∀ (r : unitInterval) (j : ι),
      MemLp (fun γ : WienerPath ι => γ r j) 2 (wienerMeasure ι) :=
    fun r j => ((isGaussianProcess_wienerMeasure ι).hasGaussianLaw_eval (j, r)).memLp_two
  unfold bridgeLaw
  rw [covariance_map (measurable_eval_coord s i).aestronglyMeasurable
    (measurable_eval_coord t j).aestronglyMeasurable measurable_bridgeMap.aemeasurable]
  have hs : ((fun b : WienerPath ι => b s i) ∘ bridgeMap) =
      fun γ : WienerPath ι => γ s i - (s : ℝ) * γ 1 i := by
    funext γ
    simp
  have ht : ((fun b : WienerPath ι => b t j) ∘ bridgeMap) =
      fun γ : WienerPath ι => γ t j - (t : ℝ) * γ 1 j := by
    funext γ
    simp
  rw [hs, ht, covariance_fun_sub_fun_sub (h2 _ _) ((h2 _ _).const_mul _) (h2 _ _)
    ((h2 _ _).const_mul _)]
  have e1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eval_wienerMeasure, e1]
  have h1s : (s : ℝ) ≤ 1 := s.2.2
  have h1t : (t : ℝ) ≤ 1 := t.2.2
  split_ifs
  · rw [min_eq_right h1t, min_self, min_eq_left h1s]
    ring
  · simp

end GaussianBridge

end QD.FollmerDrift.Wiener
