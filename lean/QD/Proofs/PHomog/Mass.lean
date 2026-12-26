module

public import QD.Lib.UpperMeasurable
public import QD.Lib.CubeBox
public import QD.Statements.M1.Stability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QD.Lib.HomogStat

/-!
# Proposition 16.1: the mass `ρ_J` (§16.1)

"The mass `ϖ_J` is clipped to `[1 - M^{-0.40}log(eM), 1 + M^{-0.40}log(eM)]`", so `|ρ_J - 1| ≤ M^{-0.40}log(eM) ≤ CM^{-0.38}` and
`ρ_J > 0` for large `M`. The clipped mass is integrable: on the samples with (C3) the upper solution on the auxiliary cube is unique
(Proposition 5.1), hence measurable in the inputs, and the mass is a continuous function of it.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField QD.Lib.StatLattice

variable {M : ℕ}

/-! ### The clipping -/

lemma clipTo_mem {lo hi : ℝ} (h : lo ≤ hi) (t : ℝ) : lo ≤ clipTo lo hi t ∧ clipTo lo hi t ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma massClipRadius_nonneg (hM : 1 ≤ M) : 0 ≤ massClipRadius M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg ?_)
  have := Real.add_one_le_exp 1
  nlinarith

lemma auxMass_mem (hM : 1 ≤ M) (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (x : Site) :
    |auxMass sol E J ω x - 1| ≤ massClipRadius M := by
  have h := clipTo_mem (by linarith [massClipRadius_nonneg hM] : 1 - massClipRadius M ≤ 1 + massClipRadius M)
    ((siteValue (transposeSum (slidingTransform (slidingAverage (auxCube J fun i => (x i : ℝ)) (ellOf J))
      (massRatio (sol ω.1 (auxCube J fun i => (x i : ℝ)) (cubeInputOf ω.1 ω.2 (auxCube J fun i => (x i : ℝ))
        (timeOf J))) (vStarReal E)))) x).re)
  rw [abs_le]
  exact ⟨by unfold auxMass; linarith [h.1], by unfold auxMass; linarith [h.2]⟩

/-- `M^{-0.40} log(eM) ≤ 51 M^{-0.38}`. -/
lemma massClipRadius_le (hM : 1 ≤ M) : massClipRadius M ≤ 51 * (M : ℝ) ^ (-(0.38 : ℝ)) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlog : Real.log (Real.exp 1 * M) ≤ 1 + 50 * (M : ℝ) ^ (0.02 : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
    have h := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 0.02)
    have : (M : ℝ) ^ (0.02 : ℝ) / 0.02 = 50 * (M : ℝ) ^ (0.02 : ℝ) := by ring
    linarith
  have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (0.02 : ℝ) := Real.one_le_rpow hM' (by norm_num)
  have e : (M : ℝ) ^ (-(0.40 : ℝ)) * (M : ℝ) ^ (0.02 : ℝ) = (M : ℝ) ^ (-(0.38 : ℝ)) := by
    rw [← Real.rpow_add hM0]
    norm_num
  have hp : 0 ≤ (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_nonneg hM0.le _
  calc massClipRadius M = (M : ℝ) ^ (-(0.40 : ℝ)) * Real.log (Real.exp 1 * M) := rfl
    _ ≤ (M : ℝ) ^ (-(0.40 : ℝ)) * (51 * (M : ℝ) ^ (0.02 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hp
    _ = 51 * (M : ℝ) ^ (-(0.38 : ℝ)) := by rw [← e]; ring

/-! ### Measurability -/

/-- The unclipped mass at `x` from the trace field `g` on `Λ`. -/
noncomputable def massOf (E J : ℝ) (Λ : Finset Site) (x : Site) (g : Λ → ℂ) : ℝ :=
  (siteValue (transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E)))) x).re

lemma continuous_massOf (E J : ℝ) (Λ : Finset Site) (x : Site) : Continuous (massOf E J Λ x) := by
  have hd : Continuous fun g : Λ → ℂ => (Matrix.diagonal fun y => (((massRatio g (vStarReal E) y : ℝ) : ℂ) - 1)) := by
    refine Continuous.matrix_diagonal (continuous_pi fun y => ?_)
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_im.comp (continuous_apply y)).div_const _)).sub
      continuous_const
  have hT : Continuous fun g : Λ → ℂ => slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E)) :=
    continuous_const.add (hd.matrix_mul continuous_const)
  have hv : Continuous fun g : Λ → ℂ =>
      transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E))) :=
    hT.matrix_transpose.matrix_mulVec continuous_const
  unfold massOf siteValue
  by_cases hx : x ∈ Λ
  · simp only [hx, dite_true]
    exact Complex.continuous_re.comp ((continuous_apply _).comp hv)
  · simp only [hx, dite_false, Complex.zero_re]
    exact continuous_const

/-- **The mass is measurable** on the samples with (C3), hence almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_auxMass (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hM : 0 < M) {E J : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {P : Measure (Input M)} (hae : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (x : Site) :
    AEStronglyMeasurable (fun ω => auxMass sol E J ω x) P := by
  set Λ := auxCube J fun i => (x i : ℝ) with hΛ
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide (n := ⌈J ^ (100 : ℝ)⌉₊) ⟨_, rfl⟩
    (Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hJ0 _))
  have hs0 : 0 ≤ timeOf J := by
    unfold timeOf
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num : (-2 : ℝ) ≤ 0)]
  have hs1 : timeOf J ≤ 1 := by
    unfold timeOf
    linarith [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  have him : 0 < (auxParam E J).im := by
    simp only [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add]
    linarith [Real.rpow_pos_of_pos hJ0 (-10 : ℝ)]
  set G := C3Set (M := M) cstar
  -- on the samples with (C3) the upper solution is unique, hence measurable
  have hex : ∀ a : G, ∃! g, IsUpperSolution (cubeInputOf (a : Input M).1 (a : Input M).2 Λ (timeOf J))
      (walkMatrix (a : Input M).1 Λ) (timeOf J) (auxParam E J) g := fun a =>
    (hstab cstar hc0 hc12 Λ hbox _ a.2.1 a.2.2 M hM _
      (QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _) _ hs0 hs1).1 _ him
  have hg : ∀ a : G, IsUpperSolution (cubeInputOf (a : Input M).1 (a : Input M).2 Λ (timeOf J))
      (walkMatrix (a : Input M).1 Λ) (timeOf J) (auxParam E J)
      (sol (a : Input M).1 Λ (cubeInputOf (a : Input M).1 (a : Input M).2 Λ (timeOf J))) := fun a =>
    hsol _ _ _ (hex a).exists
  have hc : Measurable fun a : G => (a : Input M).1 := measurable_fst.comp measurable_subtype_coe
  have hw : Measurable fun a : G => (a : Input M).2 := measurable_snd.comp measurable_subtype_coe
  have hmeas := QD.Lib.UpperMeasurable.measurable_upper (QD.Lib.UpperMeasurable.measurable_walkMatrix hc)
    (QD.Lib.UpperMeasurable.measM_cubeInput (Λ := Λ) hc hw (timeOf J)) hg fun a g' hg' => (hex a).unique hg' (hg a)
  have hf : Measurable fun a : G => auxMass sol E J (a : Input M) x := by
    have hcl : Continuous (clipTo (1 - massClipRadius M) (1 + massClipRadius M)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (hcl.comp (continuous_massOf E J Λ x)).measurable.comp hmeas
  have h := aemeasurable_restrict_of_measurable_subtype (μ := P) (measurableSet_C3Set cstar)
    (f := fun ω => auxMass sol E J ω x) hf
  rw [Measure.restrict_eq_self_of_ae_mem hae] at h
  exact h.aestronglyMeasurable

/-- The mass is integrable under a probability measure carried by the samples with (C3). -/
theorem integrable_auxMass (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hM : 1 ≤ M) {E J : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {P : Measure (Input M)} [IsFiniteMeasure P] (hae : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (x : Site) :
    Integrable (fun ω => auxMass sol E J ω x) P := by
  refine Integrable.of_bound (C := 1 + massClipRadius M)
    (aestronglyMeasurable_auxMass hstab hc0 hc12 hM hJ hsol hae x) (ae_of_all _ fun ω => ?_)
  have h := abs_le.1 (auxMass_mem hM sol E J ω x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [massClipRadius_nonneg hM]

end QD.PHomog
