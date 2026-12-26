module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.WienerPath
public import QD.Proofs.FollmerDrift.WienerLevyGaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel

/-!
# The canonical Wiener measure on `C([0,1], ℝ^ι)`

This file builds the canonical Wiener measure `wienerMeasure ι` on the space
`WienerPath ι = C([0,1], EuclideanSpace ℝ ι)` of continuous paths (any finite index type `ι`;
`ι = Fin n` gives `ℝ^n`) and proves that it is *the* Wiener law.

**Construction.** Let `ξ_α`, `α ∈ Idx ι = ι × ℕ × HaarIdx`, be the coordinates of the infinite
product `⨂_α N(0,1)` (`levyMeasure ι`). The modified series `LevyCiesielski.levyCiesielski ξ`
gives a continuous path for every `ω` (it equals the Schauder series
on the almost sure event of uniform convergence and the linear part elsewhere). Restricted to
`[0,1]` it gives `levyPath : (Idx ι → ℝ) → WienerPath ι`, and `wienerMeasure ι` is the image of
`levyMeasure ι` under `levyPath`.

**Main results.**
* `isWienerLaw_wienerMeasure`: `wienerMeasure ι` is a Wiener law (`IsWienerLaw`): paths start at
  `0`, increments are `N(0, (t - s) I)`, and are independent of the past.
* `IsWienerLaw.eq_wienerMeasure`, `isWienerLaw_iff`, `existsUnique_isWienerLaw`: the Wiener law is
  unique (this uses `IsWienerLaw.eq` of `QD.FollmerDrift.Wiener.Path`).
* `isGaussianProcess_wienerMeasure`, `integral_eval_wienerMeasure`,
  `covariance_eval_wienerMeasure`: the coordinate process `(i, t) ↦ γ t i` is a centred Gaussian
  process with covariance `δ_{ij} min(s, t)`.
* `map_eval_wienerMeasure`: `γ t ~ N(0, t I)`.
* `iIndepFun_increments_wienerMeasure`: the increments over the consecutive intervals of a
  monotone family of times are independent.
* `measurable_eval_uncurry`: `(t, γ) ↦ γ t` is jointly measurable.

**Credit.** The Lévy–Ciesielski construction and the Gaussian structure of the series are ported
from the `elboim-sly` repository (`ElboimSly/Foundations/Brownian/`, Scott Armstrong and Ahmed
Bou-Rabee), see the module docstrings of `QD.FollmerDrift.Wiener.Schauder` and following; the path-space
law, its characterization and uniqueness are written for this project.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.FollmerDrift.Wiener

open LevyCiesielski

/-- The product Gaussian measure `⨂_{α ∈ Idx ι} N(0, 1)` on `Idx ι → ℝ`, the sample space of the
Lévy–Ciesielski construction. -/
noncomputable def levyMeasure (ι : Type*) : Measure (Idx ι → ℝ) :=
  Measure.infinitePi fun _ : Idx ι => gaussianReal 0 1

/-- The canonical coordinates `ξ_α(ω) = ω α` on `Idx ι → ℝ`. -/
def levyCoordinate (ι : Type*) : Idx ι → (Idx ι → ℝ) → ℝ := fun α ω => ω α

instance (ι : Type*) : IsProbabilityMeasure (levyMeasure ι) := by
  unfold levyMeasure
  infer_instance

variable (ι : Type*)

/-- The canonical coordinates are independent. -/
lemma iIndepFun_levyCoordinate : iIndepFun (levyCoordinate ι) (levyMeasure ι) :=
  iIndepFun_infinitePi (P := fun _ : Idx ι => gaussianReal 0 1) (X := fun _ x => x)
    fun _ => measurable_id

/-- Each canonical coordinate is standard Gaussian. -/
lemma hasLaw_levyCoordinate (α : Idx ι) :
    HasLaw (levyCoordinate ι α) (gaussianReal 0 1) (levyMeasure ι) :=
  ⟨(measurable_pi_apply α).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : Idx ι => gaussianReal 0 1) α⟩

/-- The canonical coordinates are measurable. -/
lemma measurable_levyCoordinate (α : Idx ι) : Measurable (levyCoordinate ι α) :=
  measurable_pi_apply α

variable {ι} [Fintype ι]

/-- The continuous path on `[0,1]` obtained from the modified Lévy–Ciesielski series for
the sample `ω : Idx ι → ℝ`. On the good event it is `t ↦ (∑_{α} ω_α a_α(t))`. -/
noncomputable def levyPath (ω : Idx ι → ℝ) : WienerPath ι where
  toFun t := WithLp.toLp 2 (levyCiesielski (levyCoordinate ι) (Real.toNNReal t) ω)
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      ((continuous_levyCiesielski (levyCoordinate ι) ω).comp
        (continuous_real_toNNReal.comp continuous_subtype_val))

/-- The coordinates of the Lévy–Ciesielski path. -/
@[simp] lemma levyPath_apply (ω : Idx ι → ℝ) (t : unitInterval) (i : ι) :
    levyPath ω t i = levyCiesielski (levyCoordinate ι) (Real.toNNReal t) ω i := rfl

/-- The Lévy–Ciesielski path map is measurable. -/
lemma measurable_levyPath : Measurable (levyPath (ι := ι)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
    (measurable_levyCiesielski (measurable_levyCoordinate ι) _)

variable (ι)

/-- **The canonical Wiener measure** on `C([0,1], ℝ^ι)`: the image of the product Gaussian measure
under the Lévy–Ciesielski path map. It is the law of a standard `ι`-dimensional Brownian motion
started at `0` (`isWienerLaw_wienerMeasure`) and the only such law (`IsWienerLaw.eq`). -/
noncomputable def wienerMeasure : Measure (WienerPath ι) :=
  (levyMeasure ι).map levyPath

instance : IsProbabilityMeasure (wienerMeasure ι) := by
  unfold wienerMeasure
  infer_instance

section GaussianProcess

/-- A Gaussian process pulled back along a measurable map of the sample space: if
`ω ↦ (X t (Φ ω))_t` is a Gaussian process under `P`, then `X` is one under `P.map Φ`. -/
lemma isGaussianProcess_map {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Φ : Ω → Ω'} (hΦ : Measurable Φ) {X : T → Ω' → ℝ}
    (hX : ∀ t, Measurable (X t)) (h : IsGaussianProcess (fun t ω => X t (Φ ω)) P) :
    IsGaussianProcess X (P.map Φ) where
  hasGaussianLaw I := by
    have hm : Measurable fun γ => I.restrict (X · γ) := measurable_pi_iff.2 fun t => hX t
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hΦ]
    exact (h.hasGaussianLaw I).isGaussian_map

/-- Each real coordinate `γ ↦ γ t i` of a path is a measurable function on path space. -/
lemma measurable_eval_coord {κ : Type*} [Fintype κ] (t : unitInterval) (i : κ) :
    Measurable fun γ : WienerPath κ => γ t i :=
  (by fun_prop : Continuous fun γ : WienerPath κ => γ t i).measurable

/-- **The coordinate process of the Wiener measure is a Gaussian process:** every finite family
of real coordinates `γ t i` is jointly Gaussian. -/
theorem isGaussianProcess_wienerMeasure :
    IsGaussianProcess (fun (p : ι × unitInterval) (γ : WienerPath ι) => γ p.2 p.1)
      (wienerMeasure ι) := by
  classical
  have hGP := isGaussianProcess_levyCiesielski (P := levyMeasure ι) (ξ := levyCoordinate ι)
    (measurable_levyCoordinate ι) (iIndepFun_levyCoordinate ι) (hasLaw_levyCoordinate ι)
  have h := hGP.comp_right (fun p : ι × unitInterval => ((p.1, Real.toNNReal p.2) : ι × ℝ≥0))
  exact isGaussianProcess_map measurable_levyPath (fun p => measurable_eval_coord p.2 p.1) h

/-- The coordinates of the Wiener measure are centred. -/
theorem integral_eval_wienerMeasure (i : ι) (t : unitInterval) :
    ∫ γ, γ t i ∂(wienerMeasure ι) = 0 := by
  classical
  unfold wienerMeasure
  rw [integral_map measurable_levyPath.aemeasurable
    (measurable_eval_coord t i).aestronglyMeasurable]
  exact integral_levyCiesielski (measurable_levyCoordinate ι) (iIndepFun_levyCoordinate ι)
    (hasLaw_levyCoordinate ι) (i, Real.toNNReal t)

/-- **Covariance of the Wiener measure:** `cov(γ_s^i, γ_t^j) = δ_{ij} min(s, t)`. -/
theorem covariance_eval_wienerMeasure [DecidableEq ι] (i j : ι) (s t : unitInterval) :
    covariance (fun γ : WienerPath ι => γ s i) (fun γ : WienerPath ι => γ t j) (wienerMeasure ι) =
      if i = j then min (s : ℝ) (t : ℝ) else 0 := by
  unfold wienerMeasure
  rw [covariance_map (measurable_eval_coord s i).aestronglyMeasurable
    (measurable_eval_coord t j).aestronglyMeasurable measurable_levyPath.aemeasurable]
  have h := covariance_levyCiesielski (P := levyMeasure ι) (ξ := levyCoordinate ι)
    (measurable_levyCoordinate ι) (iIndepFun_levyCoordinate ι) (hasLaw_levyCoordinate ι)
    (i, Real.toNNReal s) (j, Real.toNNReal t)
  refine h.trans ?_
  split_ifs
  · simp [Real.coe_toNNReal _ s.2.1, Real.coe_toNNReal _ t.2.1]
  · rfl

end GaussianProcess

section Increments

/-- A coordinate of the Lévy–Ciesielski increment over `[s, t]` is `N(0, t - s)`. -/
lemma hasLaw_levy_increment (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => levyCiesielski (levyCoordinate ι) t ω i -
        levyCiesielski (levyCoordinate ι) s ω i)
      (gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) (levyMeasure ι) := by
  classical
  have h := (hasLaw_linear_combination (P := levyMeasure ι) (ξ := levyCoordinate ι)
    (measurable_levyCoordinate ι) (iIndepFun_levyCoordinate ι) (hasLaw_levyCoordinate ι)
    (κ := Fin 2) ![(i, t), (i, s)] ![1, -1]).2
  have hst' : (s : ℝ) ≤ t := hst
  have e : (∑ j : Fin 2, ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) j * (![1, -1] : Fin 2 → ℝ) k *
      (if (![(i, t), (i, s)] j).1 = (![(i, t), (i, s)] k).1 then
        min (((![(i, t), (i, s)] j).2 : ℝ≥0) : ℝ) (((![(i, t), (i, s)] k).2 : ℝ≥0) : ℝ)
      else 0)) = (t : ℝ) - s := by
    simp [Fin.sum_univ_two, min_eq_right hst', min_eq_left hst']
    ring
  rw [e] at h
  convert h using 2
  simp [Fin.sum_univ_two]
  ring

/-- Under the Wiener measure, the `i`-th coordinate of the increment over `[s, t]` is
`N(0, t - s)`. -/
lemma map_increment_coord (i : ι) {s t : unitInterval} (hst : s ≤ t) :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ t i - γ s i) =
      gaussianReal 0 (Real.toNNReal ((t : ℝ) - s)) := by
  classical
  have hs : Real.toNNReal s ≤ Real.toNNReal t :=
    Real.toNNReal_le_toNNReal (Subtype.coe_le_coe.2 hst)
  have h := hasLaw_levy_increment (ι := ι) i hs
  have e : ((Real.toNNReal t : ℝ≥0) : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ) = (t : ℝ) - s := by
    rw [Real.coe_toNNReal _ t.2.1, Real.coe_toNNReal _ s.2.1]
  rw [e] at h
  have hm : Measurable (fun γ : WienerPath ι => γ t i - γ s i) :=
    (measurable_eval_coord t i).sub (measurable_eval_coord s i)
  unfold wienerMeasure
  rw [Measure.map_map hm measurable_levyPath]
  exact h.map_eq

/-- The coordinates of an increment are independent. -/
lemma iIndepFun_increment_coord (s t : unitInterval) :
    iIndepFun (fun (i : ι) (γ : WienerPath ι) => γ t i - γ s i) (wienerMeasure ι) := by
  classical
  have hGP := isGaussianProcess_wienerMeasure ι
  have hGPd : IsGaussianProcess
      (fun (p : (_ : ι) × Unit) (γ : WienerPath ι) => γ t p.1 - γ s p.1) (wienerMeasure ι) := by
    refine hGP.of_isGaussianProcess fun p => ⟨{(p.1, t), (p.1, s)},
      { toFun x := x ⟨(p.1, t), by simp⟩ - x ⟨(p.1, s), by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have h2 : ∀ (r : unitInterval) (j : ι),
      MemLp (fun γ : WienerPath ι => γ r j) 2 (wienerMeasure ι) :=
    fun r j => (hGP.hasGaussianLaw_eval (j, r)).memLp_two
  have hind := hGPd.iIndepFun_of_covariance_eq_zero
    (X := fun (i : ι) (_ : Unit) (γ : WienerPath ι) => γ t i - γ s i)
    (fun i _ => ((measurable_eval_coord t i).sub (measurable_eval_coord s i)).aemeasurable)
    (fun i j hij _ _ => by
      simp only
      rw [covariance_fun_sub_fun_sub (h2 _ _) (h2 _ _) (h2 _ _) (h2 _ _)]
      simp [covariance_eval_wienerMeasure, hij])
  exact hind.comp (fun _ (f : Unit → ℝ) => f ()) (fun _ => measurable_pi_apply ())

/-- **Increments of the Wiener measure are Gaussian:** for `s ≤ t`, `γ t - γ s` has the centred
Gaussian law with covariance `(t - s) I`. -/
theorem map_increment_wienerMeasure {s t : unitInterval} (hst : s ≤ t) :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ t - γ s) =
      gaussianVec ι (Real.toNNReal ((t : ℝ) - s)) := by
  classical
  have hmeas : ∀ i : ι, Measurable fun γ : WienerPath ι => γ t i - γ s i :=
    fun i => (measurable_eval_coord t i).sub (measurable_eval_coord s i)
  have hvec : (wienerMeasure ι).map (fun γ : WienerPath ι => γ t - γ s) =
      ((wienerMeasure ι).map (fun γ i => γ t i - γ s i)).map (WithLp.toLp 2) := by
    rw [Measure.map_map (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
      (measurable_pi_iff.2 hmeas)]
    rfl
  rw [hvec, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).1
    (iIndepFun_increment_coord ι s t)]
  unfold gaussianVec
  congr 2
  funext i
  exact map_increment_coord ι i hst

end Increments

section Law

/-- Paths of the Wiener measure start at the origin. -/
lemma start_wienerMeasure : ∀ᵐ γ ∂(wienerMeasure ι), γ 0 = 0 := by
  unfold wienerMeasure
  have hm : MeasurableSet {γ : WienerPath ι | γ 0 = 0} :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
      (continuous_eval_const (0 : unitInterval)).measurable
  rw [ae_map_iff measurable_levyPath.aemeasurable hm]
  refine Filter.Eventually.of_forall fun ω => ?_
  ext i
  have := congrFun (levyCiesielski_zero (levyCoordinate ι) ω) i
  simpa using this

/-- The increment over `[s, t]` is independent of the past up to time `s`. -/
lemma indep_past_wienerMeasure {s t : unitInterval} (hst : s ≤ t) :
    Indep (wienerFiltration ι s)
      (MeasurableSpace.comap (fun γ : WienerPath ι => γ t - γ s) inferInstance)
      (wienerMeasure ι) := by
  classical
  have hGP := isGaussianProcess_wienerMeasure ι
  let X : ι × Set.Iic s → WienerPath ι → ℝ := fun p γ => γ p.2.1 p.1
  let Y : ι → WienerPath ι → ℝ := fun i γ => γ t i - γ s i
  have hXY : IsGaussianProcess (Sum.elim X Y) (wienerMeasure ι) := by
    refine hGP.of_isGaussianProcess ?_
    rintro (p | i)
    · exact ⟨{(p.1, p.2.1)},
        { toFun x := x ⟨(p.1, p.2.1), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, by simp [X]⟩
    · exact ⟨{(i, t), (i, s)},
        { toFun x := x ⟨(i, t), by simp⟩ - x ⟨(i, s), by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp [mul_sub] }, by simp [Y]⟩
  have mX : ∀ p, AEMeasurable (X p) (wienerMeasure ι) :=
    fun p => (measurable_eval_coord _ _).aemeasurable
  have mY : ∀ i, AEMeasurable (Y i) (wienerMeasure ι) :=
    fun i => ((measurable_eval_coord t i).sub (measurable_eval_coord s i)).aemeasurable
  have h2 : ∀ (r : unitInterval) (j : ι),
      MemLp (fun γ : WienerPath ι => γ r j) 2 (wienerMeasure ι) :=
    fun r j => (hGP.hasGaussianLaw_eval (j, r)).memLp_two
  have hcov : ∀ p i, covariance (X p) (Y i) (wienerMeasure ι) = 0 := by
    intro p i
    have hps : p.2.1 ≤ s := p.2.2
    change covariance (fun γ : WienerPath ι => γ p.2.1 p.1) (fun γ : WienerPath ι => γ t i - γ s i)
      (wienerMeasure ι) = 0
    rw [covariance_fun_sub_right (h2 _ _) (h2 _ _) (h2 _ _)]
    simp only [covariance_eval_wienerMeasure]
    split_ifs
    · rw [min_eq_left (Subtype.coe_le_coe.2 (hps.trans hst)), min_eq_left (Subtype.coe_le_coe.2 hps)]
      ring
    · simp
  have hind := hXY.indepFun_of_covariance_eq_zero mX mY hcov
  rw [IndepFun_iff_Indep] at hind
  have h1 : wienerFiltration ι s ≤
      MeasurableSpace.comap (fun γ (p : ι × Set.Iic s) => X p γ) MeasurableSpace.pi := by
    have e : wienerFiltration ι s =
        MeasurableSpace.comap (fun γ : WienerPath ι => fun j : Set.Iic s => γ j.1) inferInstance :=
      Filtration.natural_eq_comap _ _ s
    rw [e]
    have hΨ : Measurable (fun (f : ι × Set.Iic s → ℝ) (j : Set.Iic s) =>
        (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) :=
      measurable_pi_iff.2 fun j =>
        (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
          (measurable_pi_iff.2 fun i => measurable_pi_apply (i, j))
    have hfun : (fun γ : WienerPath ι => fun j : Set.Iic s => γ j.1) =
        (fun (f : ι × Set.Iic s → ℝ) (j : Set.Iic s) =>
          (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) ∘
          (fun γ (p : ι × Set.Iic s) => X p γ) := by
      funext γ j
      ext i
      simp [X]
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le
  have h2' : MeasurableSpace.comap (fun γ : WienerPath ι => γ t - γ s) inferInstance ≤
      MeasurableSpace.comap (fun γ (i : ι) => Y i γ) MeasurableSpace.pi := by
    have hΨ : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
    have hfun : (fun γ : WienerPath ι => γ t - γ s) =
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ∘ (fun γ (i : ι) => Y i γ) := by
      funext γ
      ext i
      simp [Y]
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind h1) h2'

/-- **The canonical Wiener measure is a Wiener law:** paths start at `0`, the increment over
`[s, t]` is `N(0, (t - s) I)`, and it is independent of the past `σ(γ r : r ≤ s)`. -/
theorem isWienerLaw_wienerMeasure : IsWienerLaw (wienerMeasure ι) where
  isProbabilityMeasure := inferInstance
  start := start_wienerMeasure ι
  map_increment _ _ hst := map_increment_wienerMeasure ι hst
  indep_past _ _ hst := indep_past_wienerMeasure ι hst

/-- **Uniqueness of the Wiener law:** every Wiener law is the canonical Wiener measure. -/
theorem IsWienerLaw.eq_wienerMeasure {μ : Measure (WienerPath ι)} (hμ : IsWienerLaw μ) :
    μ = wienerMeasure ι :=
  hμ.eq (isWienerLaw_wienerMeasure ι)

end Law

section Coordinate

/-- Under the Wiener measure `γ t` has the centred Gaussian law with covariance `t • I`. -/
theorem map_eval_wienerMeasure (t : unitInterval) :
    (wienerMeasure ι).map (fun γ : WienerPath ι => γ t) =
      gaussianVec ι (Real.toNNReal (t : ℝ)) := by
  have h := map_increment_wienerMeasure ι (s := 0) (t := t) unitInterval.nonneg'
  have hae : (fun γ : WienerPath ι => γ t - γ 0) =ᵐ[wienerMeasure ι] fun γ => γ t := by
    filter_upwards [start_wienerMeasure ι] with γ hγ
    simp [hγ]
  rw [Measure.map_congr hae] at h
  simpa using h

/-- The coordinate process `t ↦ γ t` is adapted to the natural filtration. -/
theorem stronglyAdapted_eval :
    StronglyAdapted (wienerFiltration ι) (fun (t : unitInterval) (γ : WienerPath ι) => γ t) :=
  Filtration.stronglyAdapted_natural (β := fun _ => EuclideanSpace ℝ ι)
    (fun t => (continuous_eval_const t).stronglyMeasurable)

/-- The evaluation `(γ, t) ↦ γ t` is jointly measurable on `C([0,1], ℝ^ι) × [0,1]`. -/
theorem measurable_eval_uncurry :
    Measurable (fun p : WienerPath ι × unitInterval => p.1 p.2) :=
  continuous_eval.measurable

end Coordinate

section IndependentIncrements

end IndependentIncrements

end QD.FollmerDrift.Wiener
