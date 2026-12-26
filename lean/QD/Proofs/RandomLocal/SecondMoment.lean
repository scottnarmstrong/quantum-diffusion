module

public import QD.Proofs.RandomLocal.MomentCompare
public import QD.Lib.RandomTwo.MomentLimit
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Theorem 3: fourth moments, finite second moments, and the entries of the second-moment matrix

proof of Theorem 3 ("The fourth moments of `π_t` about `x_0/n` and of the Gaussians are bounded by `C_M`,
because `|x_0/n| ≤ 1`"). For `π = Z⁻¹ ∑_x ‖P_x v‖² δ_{x/r}`: a bound on `∫ |y|⁴ dπ` gives the centred fourth moment, the
finiteness of `∑_x |x - x₀|² ‖P_x v‖²`, and `∫ (y - x₀/r)_i (y - x₀/r)_j dπ = (r² Z)⁻¹ ∑_x (x - x₀)_i (x - x₀)_j ‖P_x v‖²`.
The centred fourth moment of `N(m, S)` is at most `‖S‖² ∫ |x|⁴ dN(0, Id)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo

variable {M : ℕ}

theorem pow_four_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  rw [h3]
  calc ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by linarith

theorem norm_sub_pow_four_le (y m : R3) : ‖y - m‖ ^ 4 ≤ 8 * (‖y‖ ^ 4 + ‖m‖ ^ 4) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y m) 4).trans (pow_four_add_le _ _)

/-- A bound on `∫⁻ |y|⁴` gives integrability and the same bound on `∫ |y|⁴`. -/
theorem integrable_four_of_lintegral {π : Measure R3} {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂π ≤ ENNReal.ofReal K) :
    Integrable (fun y : R3 => ‖y‖ ^ 4) π ∧ ∫ y, ‖y‖ ^ 4 ∂π ≤ K := by
  have hm : AEMeasurable (fun y : R3 => ENNReal.ofReal (‖y‖ ^ 4)) π := by fun_prop
  have hne : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hi : Integrable (fun y : R3 => ‖y‖ ^ 4) π := (integrable_toReal_of_lintegral_ne_top hm hne).congr
    (ae_of_all _ fun y => ENNReal.toReal_ofReal (by positivity))
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => by positivity) hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK h

/-- The centred fourth moment. -/
theorem integrable_centred_four {π : Measure R3} [IsProbabilityMeasure π] {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂π ≤ ENNReal.ofReal K) (m : R3) :
    Integrable (fun y : R3 => ‖y - m‖ ^ 4) π ∧ ∫ y, ‖y - m‖ ^ 4 ∂π ≤ 8 * (K + ‖m‖ ^ 4) := by
  obtain ⟨hi, hle⟩ := integrable_four_of_lintegral hK h
  have hb : Integrable (fun y : R3 => 8 * (‖y‖ ^ 4 + ‖m‖ ^ 4)) π := (hi.add (integrable_const _)).const_mul 8
  have hi' : Integrable (fun y : R3 => ‖y - m‖ ^ 4) π :=
    hb.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact norm_sub_pow_four_le y m)
  refine ⟨hi', (integral_mono hi' hb fun y => norm_sub_pow_four_le y m).trans ?_⟩
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

/-- The centred fourth moment of a Gaussian. -/
theorem integrable_centred_four_gaussian (m : R3) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) :
    Integrable (fun y : R3 => ‖y - m‖ ^ 4) (gaussianLaw m S) ∧
      ∫ y, ‖y - m‖ ^ 4 ∂gaussianLaw m S ≤ ‖S‖ ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3 := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hA : ‖A‖ ^ 4 = ‖S‖ ^ 2 := by
    change ‖CFC.sqrt S‖ ^ 4 = _
    rw [CFC.norm_sqrt S (Matrix.nonneg_iff_posSemidef.2 hS)]
    have := Real.sq_sqrt (norm_nonneg S)
    nlinarith
  have hγ : Integrable (fun x : R3 => ‖x‖ ^ 4) (stdGaussian R3) :=
    (IsGaussian.memLp_id (stdGaussian R3) (4 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
  have hg : Continuous fun x : R3 => m + A x := continuous_const.add A.continuous
  have hf : Continuous fun y : R3 => ‖y - m‖ ^ 4 := by fun_prop
  have e : ∀ x : R3, ‖m + A x - m‖ ^ 4 = ‖A x‖ ^ 4 := fun x => by rw [add_sub_cancel_left]
  have hle : ∀ x : R3, ‖A x‖ ^ 4 ≤ ‖A‖ ^ 4 * ‖x‖ ^ 4 := fun x => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 4
  have hint : Integrable (fun x : R3 => ‖A x‖ ^ 4) (stdGaussian R3) :=
    (hγ.const_mul (‖A‖ ^ 4)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle x)
  have hmap : gaussianLaw m S = (stdGaussian R3).map fun x => m + A x := rfl
  refine ⟨?_, ?_⟩
  · rw [hmap, integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    exact hint.congr (ae_of_all _ fun x => (e x).symm)
  · rw [hmap, integral_map hg.aemeasurable hf.aestronglyMeasurable]
    simp_rw [e]
    rw [← hA, ← integral_const_mul]
    exact integral_mono hint (hγ.const_mul _) hle

theorem toE_sub (x x₀ : Site) : Site.toE (x - x₀) = Site.toE x - Site.toE x₀ := by
  ext i
  simp [Site.toE]

theorem toE_apply (x : Site) (i : Fin 3) : Site.toE x i = (x i : ℝ) := rfl

/-- From a fourth-moment bound for `Z⁻¹ posMeasure v r`: the squared displacement about `x₀` is finite. -/
theorem hasFiniteSqDisplacement_of_lintegral {v : Hil M} {r z K : ℝ} (hr : 0 < r)
    (h : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 4) ∂((ENNReal.ofReal z)⁻¹ • posMeasure M v r) ≤ ENNReal.ofReal K) (x₀ : Site) :
    HasFiniteSqDisplacement M v x₀ := by
  have hz : (ENNReal.ofReal z)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [lintegral_smul_measure, QD.Lib.PosMeasureSum.lintegral_posMeasure] at h
  have hne : ∑' x : Site, ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) * ENNReal.ofReal (‖r⁻¹ • Site.toE x‖ ^ 4) ≠ ⊤ :=
    fun htop => by rw [htop, smul_eq_mul, ENNReal.mul_top hz] at h; exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  have hs := ENNReal.summable_toReal hne
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), norm_smul_toE, abs_of_pos hr] at hs
  have h4 : Summable fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2 := by
    refine (hs.mul_left (r ^ 4)).congr fun x => ?_
    rw [ENNReal.toReal_ofReal (by positivity), mul_pow, inv_pow]
    field_simp
  have h2 := summable_sq_of_four h4
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    ((h2.mul_left 2).add ((summable_sq_norm_siteProjection v).mul_left (2 * Site.norm x₀ ^ 2)))
  have hn : Site.norm (x - x₀) ≤ Site.norm x + Site.norm x₀ := by
    rw [Site.norm, Site.norm, Site.norm, toE_sub]; exact norm_sub_le _ _
  have hsq : Site.norm (x - x₀) ^ 2 ≤ 2 * Site.norm x ^ 2 + 2 * Site.norm x₀ ^ 2 := by
    have := site_norm_nonneg (x - x₀)
    nlinarith [sq_nonneg (Site.norm x - Site.norm x₀), site_norm_nonneg x, site_norm_nonneg x₀]
  have := sq_nonneg ‖siteProjection M x v‖
  calc Site.norm (x - x₀) ^ 2 * ‖siteProjection M x v‖ ^ 2
      ≤ (2 * Site.norm x ^ 2 + 2 * Site.norm x₀ ^ 2) * ‖siteProjection M x v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq this
    _ = 2 * (Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2) +
        2 * Site.norm x₀ ^ 2 * ‖siteProjection M x v‖ ^ 2 := by ring

/-- The entries of the centred second-moment matrix as integrals against `Z⁻¹ posMeasure v r`. -/
theorem integral_cpr_eq {v : Hil M} {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (x₀ : Site) (i j : Fin 3)
    (hi : Integrable (cpr (r⁻¹ • Site.toE x₀) i j) ((ENNReal.ofReal z)⁻¹ • posMeasure M v r)) :
    ∫ y, cpr (r⁻¹ • Site.toE x₀) i j y ∂((ENNReal.ofReal z)⁻¹ • posMeasure M v r) =
      ((r ^ 2 * z)⁻¹ • secondMomentMatrix M v x₀) i j := by
  have hz' : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.2 hz).ne'
  have hρ : posMeasure M v r = ENNReal.ofReal z • ((ENNReal.ofReal z)⁻¹ • posMeasure M v r) := by
    rw [smul_smul, ENNReal.mul_inv_cancel hz' ENNReal.ofReal_ne_top, one_smul]
  have hi' : Integrable (cpr (r⁻¹ • Site.toE x₀) i j) (posMeasure M v r) := by
    rw [hρ]; exact hi.smul_measure ENNReal.ofReal_ne_top
  have e : ∀ x : Site, cpr (r⁻¹ • Site.toE x₀) i j (r⁻¹ • Site.toE x) =
      (r ^ 2)⁻¹ * (((x - x₀) i : ℝ) * ((x - x₀) j : ℝ)) := fun x => by
    simp only [cpr, PiLp.smul_apply, toE_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub]
    ring
  rw [integral_smul_measure, posMeasure] at *
  rw [integral_sum_measure hi']
  simp_rw [integral_smul_measure, integral_dirac, e]
  rw [Matrix.smul_apply, secondMomentMatrix, Matrix.of_apply, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hz.le]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun x => by field_simp

end QD.RandomLocal
