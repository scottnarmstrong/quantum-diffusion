module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Basic

/-!
# Library: the law of a field and of standardized Brownian values and increments

For a Brownian family `W` (`QD.IsBrownianFamily`, independent increments after every time) and an `ℱ₀`-measurable random
variable `X` of law `μ` (the random field):

* `indepFun_incProc`: an `ℱ_t`-measurable variable is independent of every function of the increments after `t`;
* `hasLaw_std`: `W(s)/√s` and `(W(s₂) - W(s₁))/√(s₂ - s₁)` are families of independent standard Gaussians;
* `map_pair_std`: `(X, W(s)/√s)` has the law `μ ⊗ γ^⊗` (§16.2);
* `map_triple_std`: `(X, W(s₁)/√s₁, (W(s₂) - W(s₁))/√(s₂ - s₁))` has the law `μ ⊗ (γ^⊗ ⊗ γ^⊗)`
  (proof of Proposition 17.1, "Given the input at `s_J`, the later increments are fresh").

Written for Proposition 17.1; `map_pair_std` is the general form of the law used by Proposition 16.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.Lib.BrownianIncrementLaw

variable {ι Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}

/-- The standard Gaussian law of a family of real values. -/
noncomputable abbrev stdGauss (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

/-- The increment process after `t`: `u ↦ W_i(t + u) - W_i(t)`. -/
def incProc (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ι → ℝ≥0 → ℝ :=
  fun i u => W i (t + u) ω - W i t ω

lemma measurable_W (hW : IsBrownianFamily P ℱ W) (i : ι) (t : ℝ≥0) : Measurable (W i t) :=
  (hW.2.2.2.1 i t).mono (ℱ.le t) le_rfl

/-- An `ℱ_t`-measurable variable is independent of every measurable function of the increments after `t`. -/
lemma indepFun_incProc (hW : IsBrownianFamily P ℱ W) {t : ℝ≥0} {X : Ω → α} (hX : Measurable[ℱ t] X)
    {g : (ι → ℝ≥0 → ℝ) → β} (hg : Measurable g) : IndepFun X (fun ω => g (incProc W t ω)) P := by
  rw [IndepFun_iff_Indep]
  have hgm : Measurable[MeasurableSpace.comap (incProc W t) inferInstance] fun ω => g (incProc W t ω) :=
    hg.comp (comap_measurable _)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hW.2.2.2.2 t).symm hX.comap_le) hgm.comap_le

/-- A coordinatewise measurable function of the paths, Gaussian of variance `v` in each coordinate, divided by `√v`, is a
family of independent standard Gaussians. -/
lemma hasLaw_pi_div (hW : IsBrownianFamily P ℱ W) {v : ℝ≥0} (hv : v ≠ 0) {F : (ℝ≥0 → ℝ) → ℝ} (hF : Measurable F)
    (hlaw : ∀ i, HasLaw (fun ω => F fun t => W i t ω) (gaussianReal 0 v) P) :
    HasLaw (fun ω i => F (fun t => W i t ω) / √(v : ℝ)) (stdGauss ι) P := by
  have hone : ∀ i, HasLaw (fun ω => F (fun t => W i t ω) / √(v : ℝ)) (gaussianReal 0 1) P := fun i => by
    have h := gaussianReal_div_const (hlaw i) (√(v : ℝ))
    have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 fun h => hv (NNReal.coe_eq_zero.1 h.symm)
    have h1 : v / NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      ext
      rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt hv0.le, div_self hv0.ne', NNReal.coe_one]
    rwa [zero_div, h1] at h
  have hind : iIndepFun (fun i ω => F (fun t => W i t ω) / √(v : ℝ)) P :=
    hW.2.2.1.comp (fun _ path => F path / √(v : ℝ)) fun _ => hF.div_const _
  refine hind.hasLaw_infinitePi hone ?_
  exact (measurable_pi_iff.2 fun i => (hF.comp (measurable_pi_iff.2 fun t => measurable_W hW i t)).div_const _).aemeasurable

/-- The standardized values `W(s)/√s` are independent standard Gaussians. -/
lemma hasLaw_std_val (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≠ 0) :
    HasLaw (fun ω i => W i s ω / √(s : ℝ)) (stdGauss ι) P :=
  hasLaw_pi_div hW hs (F := fun path => path s) (measurable_pi_apply s) fun i =>
    (hW.2.1 i).toIsPreBrownianReal.hasLaw_eval s

lemma coe_nndist_of_lt {s₁ s₂ : ℝ≥0} (h : s₁ < s₂) : ((nndist (s₂ : ℝ) s₁ : ℝ≥0) : ℝ) = (s₂ : ℝ) - s₁ := by
  rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h.le))]

/-- The standardized increments `(W(s₂) - W(s₁))/√(s₂ - s₁)` are independent standard Gaussians. -/
lemma hasLaw_std_incr (hW : IsBrownianFamily P ℱ W) {s₁ s₂ : ℝ≥0} (h : s₁ < s₂) :
    HasLaw (fun ω i => (W i s₂ ω - W i s₁ ω) / √((s₂ : ℝ) - s₁)) (stdGauss ι) P := by
  have hv : nndist (s₂ : ℝ) s₁ ≠ 0 := by
    rw [ne_eq, nndist_eq_zero]
    exact fun h' => h.ne' (NNReal.coe_injective h')
  have := hasLaw_pi_div hW hv (F := fun path => path s₂ - path s₁)
    ((measurable_pi_apply s₂).sub (measurable_pi_apply s₁)) fun i =>
      (hW.2.1 i).toIsPreBrownianReal.hasLaw_sub s₂ s₁
  rwa [coe_nndist_of_lt h] at this

/-- The standardized values at `s` are almost surely a function of the increments after `0`. -/
lemma std_val_ae_eq [Countable ι] (hW : IsBrownianFamily P ℱ W) (s : ℝ≥0) :
    (fun ω i => W i s ω / √(s : ℝ)) =ᵐ[P] fun ω => (fun path i => path i s / √(s : ℝ)) (incProc W 0 ω) := by
  have h0 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with ω hω
  funext i
  simp only [incProc, zero_add, hω i, sub_zero]

/-- **The law of the field and the standardized values**: `(X, W(s)/√s)` has the law `μ ⊗ γ^⊗` when `X` is
`ℱ₀`-measurable of law `μ`. -/
theorem map_pair_std [Countable ι] (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≠ 0) {X : Ω → α}
    (hX : Measurable[ℱ 0] X) {μ : Measure α} (hlaw : P.map X = μ) :
    P.map (fun ω => (X ω, fun i => W i s ω / √(s : ℝ))) = μ.prod (stdGauss ι) := by
  have : IsProbabilityMeasure P := hW.1
  have hg : Measurable fun (path : ι → ℝ≥0 → ℝ) (i : ι) => path i s / √(s : ℝ) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply s).comp (measurable_pi_apply i)).div_const _
  have hind : IndepFun X (fun ω i => W i s ω / √(s : ℝ)) P :=
    (indepFun_incProc hW hX hg).congr Filter.EventuallyEq.rfl (std_val_ae_eq hW s).symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.mono (ℱ.le 0) le_rfl).aemeasurable
    (hasLaw_std_val hW hs).aemeasurable).1 hind, hlaw, (hasLaw_std_val hW hs).map_eq]

/-- **The law of the field, the standardized values at `s₁` and the standardized increments on `[s₁, s₂]`**: it is
`μ ⊗ (γ^⊗ ⊗ γ^⊗)` when `X` is `ℱ₀`-measurable of law `μ`. -/
theorem map_triple_std [Countable ι] (hW : IsBrownianFamily P ℱ W) {s₁ s₂ : ℝ≥0} (h₀ : 0 < s₁) (h : s₁ < s₂)
    {X : Ω → α} (hX : Measurable[ℱ 0] X) {μ : Measure α} (hlaw : P.map X = μ) :
    P.map (fun ω => (X ω, fun i => W i s₁ ω / √(s₁ : ℝ), fun i => (W i s₂ ω - W i s₁ ω) / √((s₂ : ℝ) - s₁))) =
      μ.prod ((stdGauss ι).prod (stdGauss ι)) := by
  have : IsProbabilityMeasure P := hW.1
  set a : Ω → ι → ℝ := fun ω i => W i s₁ ω / √(s₁ : ℝ) with ha
  set b : Ω → ι → ℝ := fun ω i => (W i s₂ ω - W i s₁ ω) / √((s₂ : ℝ) - s₁) with hb
  have hla := hasLaw_std_val hW h₀.ne' (ι := ι)
  have hlb := hasLaw_std_incr hW h (ι := ι)
  -- `a` is `ℱ_{s₁}`-measurable and `b` is a function of the increments after `s₁`
  have ham : Measurable[ℱ s₁] a := by
    rw [ha]
    exact @Measurable.of_eval Ω ι (fun _ => ℝ) (ℱ s₁) _ _ fun i => (hW.2.2.2.1 i s₁).div_const _
  have hgb : Measurable fun (path : ι → ℝ≥0 → ℝ) (i : ι) => path i (s₂ - s₁) / √((s₂ : ℝ) - s₁) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply _).comp (measurable_pi_apply i)).div_const _
  have hbeq : b = fun ω => (fun (path : ι → ℝ≥0 → ℝ) (i : ι) => path i (s₂ - s₁) / √((s₂ : ℝ) - s₁))
      (incProc W s₁ ω) := by
    funext ω i
    simp only [hb, incProc, add_tsub_cancel_of_le h.le]
  have hab : IndepFun a b P := by
    rw [hbeq]
    exact indepFun_incProc hW ham hgb
  have hlab : P.map (fun ω => (a ω, b ω)) = (stdGauss ι).prod (stdGauss ι) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hla.aemeasurable hlb.aemeasurable).1 hab, hla.map_eq, hlb.map_eq]
  -- `(a, b)` is almost surely a function of the increments after `0`
  let g₀ : (ι → ℝ≥0 → ℝ) → (ι → ℝ) × (ι → ℝ) := fun path =>
    (fun i => path i s₁ / √(s₁ : ℝ), fun i => (path i s₂ - path i s₁) / √((s₂ : ℝ) - s₁))
  have hg₀ : Measurable g₀ := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun i => ((measurable_pi_apply _).comp (measurable_pi_apply i)).div_const _
    · refine measurable_pi_iff.2 fun i => Measurable.div_const ?_ _
      fun_prop
  have hae : (fun ω => (a ω, b ω)) =ᵐ[P] fun ω => g₀ (incProc W 0 ω) := by
    filter_upwards [std_val_ae_eq hW s₁] with ω hω
    refine Prod.ext hω ?_
    funext i
    simp only [hb, g₀, incProc, zero_add, sub_sub_sub_cancel_right]
  have hXab : IndepFun X (fun ω => (a ω, b ω)) P :=
    (indepFun_incProc hW hX hg₀).congr Filter.EventuallyEq.rfl hae.symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.mono (ℱ.le 0) le_rfl).aemeasurable
    (hla.aemeasurable.prodMk hlb.aemeasurable)).1 hXab, hlaw, hlab]

end QD.Lib.BrownianIncrementLaw
