module

public import QD.Defs.M11.Inputs
public import QD.Lib.SectionAverage
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Basic

/-!
# Proposition 16.3: the law of the inputs and the integration of a conditional failure bound

§16.2 (the inputs at `s_J` are `W_ι(s_J)/√s_J`, independent of the conductances) and the proof of Proposition 16.3
("Integrating the conditional failure bound of the first lemma gives a total exceptional probability at most `C_D r^{-D}`").

* `hasLaw_wStd`: the standardized values `W_ι(s)/√s` of a Brownian family are independent standard Gaussians.
* `map_pair_eq_inputLaw`: for an `ℱ₀`-measurable field `cr` of law `μ`, the pair `(cr, W(s)/√s)` has the law `inputLaw μ`.
* `prob_not_mem_le`: a set of inputs that is null measurable for `inputLaw μ`, whose sections at `μ`-almost every field fail
  with outer probability at most `ε`, fails at `(cr, W(s)/√s)` with outer probability at most `ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.PHomresp

variable {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- The standardized Gaussian values `W_ι(s)/√s` (§16.2). -/
noncomputable def wStd (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : LatticeDirection M → ℝ :=
  fun ι => W ι s ω / √(s : ℝ)

lemma measurable_W (hW : IsBrownianFamily P ℱ W) (ι : LatticeDirection M) (t : ℝ≥0) : Measurable (W ι t) :=
  (hW.2.2.2.1 ι t).mono (ℱ.le t) le_rfl

lemma measurable_wStd (hW : IsBrownianFamily P ℱ W) (s : ℝ≥0) : Measurable (wStd W s) :=
  measurable_pi_iff.2 fun ι => (measurable_W hW ι s).div_const _

lemma hasLaw_std {s : ℝ≥0} (hs : s ≠ 0) :
    HasLaw (fun x : ℝ => (√(s : ℝ))⁻¹ * x) (gaussianReal 0 1) (gaussianReal 0 s) where
  aemeasurable := (measurable_const_mul _).aemeasurable
  map_eq := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt h0.le]
    field_simp

/-- The standardized values are independent standard Gaussians. -/
lemma hasLaw_wStd (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≠ 0) :
    HasLaw (wStd W s) (Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1) P := by
  have hone : ∀ ι, HasLaw (fun ω => W ι s ω / √(s : ℝ)) (gaussianReal 0 1) P := fun ι => by
    have h := (hasLaw_std hs).comp ((hW.2.1 ι).toIsPreBrownianReal.hasLaw_eval s)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply]
    ring
  have hind : iIndepFun (fun ι ω => W ι s ω / √(s : ℝ)) P :=
    hW.2.2.1.comp (fun _ path => path s / √(s : ℝ)) fun _ => (measurable_pi_apply s).div_const _
  exact hind.hasLaw_infinitePi hone (measurable_wStd hW s).aemeasurable

/-- The pair `(cr, W(s)/√s)` has the law `inputLaw μ` (§16.2, "independent also of `c`"). -/
lemma map_pair_eq_inputLaw (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≠ 0) {μ : Measure Cond} {cr : Ω → Cond}
    (hcr : Measurable[ℱ 0] cr) (hlaw : P.map cr = μ) :
    P.map (fun ω => (cr ω, wStd W s ω)) = (inputLaw μ : Measure (Input M)) := by
  have : IsProbabilityMeasure P := hW.1
  have hcr' : Measurable cr := hcr.mono (ℱ.le 0) le_rfl
  set inc : Ω → LatticeDirection M → ℝ≥0 → ℝ := fun ω i u => W i (0 + u) ω - W i 0 ω with hinc
  let w' : Ω → LatticeDirection M → ℝ := fun ω ι => inc ω ι s / √(s : ℝ)
  have hh : Measurable fun (path : LatticeDirection M → ℝ≥0 → ℝ) (ι : LatticeDirection M) => path ι s / √(s : ℝ) :=
    measurable_pi_iff.2 fun ι => ((measurable_pi_apply s).comp (measurable_pi_apply ι)).div_const _
  have hw'm : Measurable[MeasurableSpace.comap inc inferInstance] w' := hh.comp (comap_measurable inc)
  have hind : Indep (MeasurableSpace.comap w' inferInstance) (MeasurableSpace.comap cr inferInstance) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left (hW.2.2.2.2 0) hw'm.comap_le) hcr.comap_le
  have hfun : IndepFun w' cr P := hind
  have h0 : ∀ᵐ ω ∂P, ∀ ι, W ι 0 ω = 0 :=
    ae_all_iff.2 fun ι => (hW.2.1 ι).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hae : w' =ᵐ[P] wStd W s := by
    filter_upwards [h0] with ω hω
    funext ι
    simp only [w', hinc, wStd, zero_add, hω ι, sub_zero]
  have hfun' : IndepFun cr (wStd W s) P := (hfun.congr hae Filter.EventuallyEq.rfl).symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map hcr'.aemeasurable (measurable_wStd hW s).aemeasurable).1 hfun', hlaw,
    (hasLaw_wStd hW hs).map_eq]
  rfl

/-- **Integration of a conditional failure bound** (proof of Proposition 16.3). -/
lemma prob_not_mem_le {μ : Measure Cond} [IsProbabilityMeasure μ] {cr : Ω → Cond} {w : Ω → LatticeDirection M → ℝ}
    (hcr : Measurable cr) (hw : Measurable w)
    (hlaw : P.map (fun ω => (cr ω, w ω)) = (inputLaw μ : Measure (Input M)))
    (hwlaw : P.map w = Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1)
    {G : Set (Input M)} (hG : NullMeasurableSet G (inputLaw μ)) {A : Set Cond} (hA : ∀ᵐ c ∂μ, c ∈ A) {ε : ℝ≥0∞}
    (hsec : ∀ c ∈ A, P {ω | (c, w ω) ∉ G} ≤ ε) :
    P {ω | (cr ω, w ω) ∉ G} ≤ ε :=
  QD.Lib.SectionAverage.measure_not_mem_le_of_sections (hcr.prodMk hw).aemeasurable hw.aemeasurable hlaw hwlaw hG hA hsec

/-- The cube input at `s` from the Brownian family is the cube input of the standardized values (§16.2). -/
lemma hermitianBM_eq_cubeInputOf (c : Cond) (Λ : Finset Site) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    hermitianBM (walkMatrix c Λ) W s.toNNReal ω = cubeInputOf c (wStd W s.toNNReal ω) Λ s := by
  have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hq : (√s : ℝ) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  unfold hermitianBM cubeInputOf wStd
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_smul, hs']
  congr 1
  have hq' : ((√s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  push_cast
  exact (mul_div_cancel₀ _ hq').symm

end QD.PHomresp
