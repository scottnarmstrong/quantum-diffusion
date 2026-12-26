module

public import QD.Lib.SiteProjectionNorm
public import QD.Lib.PosMeasureSum
public import QD.Lib.DistanceMultiplier
public import QD.Defs.Setting.Boundary
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The position measure: integrals and characteristic function

proof of Theorem 1: the measure `∑_x ‖P_x v‖² δ_{x/r}` integrates `f` to `∑_x ‖P_x v‖² f(x/r)`, and its
characteristic function at `q` is `∑_x e^{i q·x/r} ‖P_x v‖² = ⟪v, 𝗆_q v⟫` ("the first term of (4.4)").
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.RandomTwo

open QD.Lib.SiteProjectionNorm QD.Lib.DistanceMultiplier QD.Lib.PosMeasureSum

variable {M : ℕ}

theorem summable_sq_norm_siteProjection (v : Hil M) : Summable fun x : Site => ‖siteProjection M x v‖ ^ 2 :=
  (hasSum_sq_norm_siteProjection v).summable

theorem posMeasure_univ (v : Hil M) (r : ℝ) : posMeasure M v r Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  have h := lintegral_posMeasure v r fun _ => 1
  simp only [mul_one, lintegral_const, one_mul] at h
  rw [h, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_sq_norm_siteProjection v),
    (hasSum_sq_norm_siteProjection v).tsum_eq]

instance posMeasure.instIsFiniteMeasure (v : Hil M) (r : ℝ) : IsFiniteMeasure (posMeasure M v r) :=
  ⟨by rw [posMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `∫ f d(posMeasure v r) = ∑_x ‖P_x v‖² f(x/r)` for integrable `f`. -/
theorem integral_posMeasure (v : Hil M) (r : ℝ) {f : R3 → ℂ} (hf : Integrable f (posMeasure M v r)) :
    ∫ y, f y ∂posMeasure M v r = ∑' x : Site, ((‖siteProjection M x v‖ ^ 2 : ℝ) : ℂ) * f (r⁻¹ • Site.toE x) := by
  rw [posMeasure] at hf ⊢
  rw [integral_sum_measure hf]
  refine tsum_congr fun x => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]

/-- A bounded measurable function is integrable for the position measure. -/
theorem integrable_posMeasure_of_bound (v : Hil M) (r : ℝ) {f : R3 → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) : Integrable f (posMeasure M v r) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- `⟪v, 𝗆_q v⟫ = ∑_x e^{i q·x/r} ‖P_x v‖²`. -/
theorem inner_phaseMultiplier (v : Hil M) (q : R3) (r : ℝ) :
    ⟪v, phaseMultiplier M q r v⟫_ℂ = ∑' x : Site,
      Complex.exp (Complex.I * (inner ℝ q (r⁻¹ • Site.toE x) : ℂ)) * ((‖siteProjection M x v‖ ^ 2 : ℝ) : ℂ) := by
  set g : Site → ℂ := fun u => Complex.exp (Complex.I * (inner ℝ q (r⁻¹ • Site.toE u) : ℂ))
  have hg : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    rw [Complex.norm_exp]
    simp
  have hterm : ∀ a : Site × Fin M, ⟪v a, (phaseMultiplier M q r v) a⟫_ℂ = g a.1 * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [phaseMultiplier, siteMultiplier_apply hg, RCLike.inner_apply]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (v a)]
    ring
  have hs : Summable fun a : Site × Fin M => ‖v a‖ ^ 2 := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.summable
  have hsum : HasSum (fun a : Site × Fin M => g a.1 * ((‖v a‖ ^ 2 : ℝ) : ℂ)) ⟪v, phaseMultiplier M q r v⟫_ℂ := by
    have h := lp.hasSum_inner (𝕜 := ℂ) v (phaseMultiplier M q r v)
    simp only [hterm] at h
    exact h
  rw [← (hsum.prod_fiberwise fun x => hasSum_fintype _).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [sq_norm_siteProjection, Complex.ofReal_sum, Finset.mul_sum]

/-- The characteristic function of the position measure: `charFun (posMeasure v r) q = ⟪v, 𝗆_q v⟫`. -/
theorem charFun_posMeasure (v : Hil M) (q : R3) (r : ℝ) :
    charFun (posMeasure M v r) q = ⟪v, phaseMultiplier M q r v⟫_ℂ := by
  have hm : Measurable fun y : R3 => Complex.exp ((inner ℝ y q : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply, integral_posMeasure v r (integrable_posMeasure_of_bound v r hm (C := 1) fun y => by
    rw [Complex.norm_exp]; simp), inner_phaseMultiplier]
  refine tsum_congr fun x => ?_
  rw [mul_comm, real_inner_comm, mul_comm (inner ℝ q _ : ℂ)]

end QD.Lib.RandomTwo
