module

public import QD.Proofs.RandomLocal.OneEnergy
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Theorem 3: centred second moments are controlled by `d_BL` and fourth moments

proof of Theorem 3: "For `L ≥ 1`, cut off the product of two coordinates of `x - x₀/n` … The resulting
function is bounded by `4L²` and has Lipschitz constant at most `CL`, so its integrals against the two laws differ by at most
`CL²` times their distance `d_BL`. The cutoff changes either integral by at most `C_M L^{-2}`." Here the cutoff clamps each
coordinate to `[-L, L]`: the product is bounded by `L²`, has Lipschitz constant `2L ≤ L²` (for `L ≥ 2`), and differs from the
product by at most `2|x - m|⁴/L²`. The covariance of `N(m, S)` is `S`; the operator norm is at most the sum of the entries.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.RandomLocal

open QD.Lib.RandomTwo QD.Lib.BLDistance

/-- Clamp to `[-L, L]`. -/
noncomputable def clampL (L u : ℝ) : ℝ :=
  max (-L) (min L u)

theorem abs_clampL_le {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : |clampL L u| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clampL_sub_le (L u v : ℝ) : |clampL L u - clampL L v| ≤ |u - v| := by
  have h1 : |min L u - min L v| ≤ |u - v| := by
    have := abs_min_sub_min_le_max L u L v
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
  rw [clampL, clampL, max_comm (-L), max_comm (-L)]
  exact (abs_max_sub_max_le_abs _ _ _).trans h1

theorem clampL_eq {L u : ℝ} (h : |u| ≤ L) : clampL L u = u := by
  rw [clampL, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem continuous_clampL (L : ℝ) : Continuous (clampL L) := by
  unfold clampL
  fun_prop

theorem abs_coord_le (y : R3) (i : Fin 3) : |y i| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i

/-- The product of two centred coordinates. -/
noncomputable def cpr (m : R3) (i j : Fin 3) (y : R3) : ℝ :=
  (y i - m i) * (y j - m j)

/-- Its truncation at `L`. -/
noncomputable def cprL (L : ℝ) (m : R3) (i j : Fin 3) (y : R3) : ℝ :=
  clampL L (y i - m i) * clampL L (y j - m j)

theorem abs_sub_coord_le (y m : R3) (i : Fin 3) : |y i - m i| ≤ ‖y - m‖ := by
  have := abs_coord_le (y - m) i
  rwa [PiLp.sub_apply] at this

theorem abs_cpr_le (m : R3) (i j : Fin 3) (y : R3) : |cpr m i j y| ≤ ‖y - m‖ ^ 2 := by
  rw [cpr, abs_mul, sq]
  exact mul_le_mul (abs_sub_coord_le y m i) (abs_sub_coord_le y m j) (abs_nonneg _) (norm_nonneg _)

theorem abs_cprL_le {L : ℝ} (hL : 0 ≤ L) (m : R3) (i j : Fin 3) (y : R3) : |cprL L m i j y| ≤ L ^ 2 := by
  rw [cprL, abs_mul, sq]
  exact mul_le_mul (abs_clampL_le hL _) (abs_clampL_le hL _) (abs_nonneg _) hL

theorem abs_cprL_sub_le {L : ℝ} (hL : 0 ≤ L) (m : R3) (i j : Fin 3) (y y' : R3) :
    |cprL L m i j y - cprL L m i j y'| ≤ 2 * L * ‖y - y'‖ := by
  set a := clampL L (y i - m i)
  set b := clampL L (y j - m j)
  set a' := clampL L (y' i - m i)
  set b' := clampL L (y' j - m j)
  have ha : |a - a'| ≤ ‖y - y'‖ := (abs_clampL_sub_le L _ _).trans (by
    rw [sub_sub_sub_cancel_right, ← PiLp.sub_apply]; exact abs_coord_le _ _)
  have hb : |b - b'| ≤ ‖y - y'‖ := (abs_clampL_sub_le L _ _).trans (by
    rw [sub_sub_sub_cancel_right, ← PiLp.sub_apply]; exact abs_coord_le _ _)
  have e : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [cprL, cprL, e]
  calc |a * (b - b') + b' * (a - a')| ≤ |a| * |b - b'| + |b'| * |a - a'| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ L * ‖y - y'‖ + L * ‖y - y'‖ := add_le_add
        (mul_le_mul (abs_clampL_le hL _) hb (abs_nonneg _) hL)
        (mul_le_mul (abs_clampL_le hL _) ha (abs_nonneg _) hL)
    _ = 2 * L * ‖y - y'‖ := by ring

theorem abs_cpr_sub_cprL_le {L : ℝ} (hL : 0 < L) (m : R3) (i j : Fin 3) (y : R3) :
    |cpr m i j y - cprL L m i j y| ≤ 2 * ‖y - m‖ ^ 4 / L ^ 2 := by
  by_cases h : |y i - m i| ≤ L ∧ |y j - m j| ≤ L
  · rw [cprL, clampL_eq h.1, clampL_eq h.2, ← cpr, sub_self, abs_zero]
    positivity
  · have hL' : L < ‖y - m‖ := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact h.trans_le (abs_sub_coord_le y m i)
      · exact h.trans_le (abs_sub_coord_le y m j)
    have h1 := abs_cpr_le m i j y
    have h2 := abs_cprL_le hL.le m i j y
    have h3 : L ^ 2 ≤ ‖y - m‖ ^ 2 := pow_le_pow_left₀ hL.le hL'.le 2
    have h4 : 2 * ‖y - m‖ ^ 2 ≤ 2 * ‖y - m‖ ^ 4 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖y - m‖)
      nlinarith
    calc |cpr m i j y - cprL L m i j y| ≤ |cpr m i j y| + |cprL L m i j y| := abs_sub _ _
      _ ≤ 2 * ‖y - m‖ ^ 2 := by linarith
      _ ≤ _ := h4

theorem continuous_cpr (m : R3) (i j : Fin 3) : Continuous (cpr m i j) := by
  unfold cpr
  fun_prop

theorem continuous_cprL (L : ℝ) (m : R3) (i j : Fin 3) : Continuous (cprL L m i j) := by
  unfold cprL
  exact ((continuous_clampL L).comp (by fun_prop)).mul ((continuous_clampL L).comp (by fun_prop))

theorem integrable_cpr {π : Measure R3} [IsFiniteMeasure π] {m : R3}
    (hπ : Integrable (fun y => ‖y - m‖ ^ 4) π) (i j : Fin 3) : Integrable (cpr m i j) π := by
  refine ((integrable_const 1).add hπ).mono' (continuous_cpr m i j).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have := abs_cpr_le m i j y
  nlinarith [sq_nonneg (‖y - m‖ ^ 2 - 1)]

theorem integrable_cprL {π : Measure R3} [IsFiniteMeasure π] {L : ℝ} (hL : 0 ≤ L) (m : R3) (i j : Fin 3) :
    Integrable (cprL L m i j) π :=
  Integrable.of_bound (continuous_cprL L m i j).aestronglyMeasurable (L ^ 2)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_cprL_le hL m i j y)

theorem abs_integral_cpr_sub_cprL_le {π : Measure R3} [IsFiniteMeasure π] {m : R3}
    (hπ : Integrable (fun y => ‖y - m‖ ^ 4) π) {L : ℝ} (hL : 0 < L) (i j : Fin 3) :
    |∫ y, cpr m i j y ∂π - ∫ y, cprL L m i j y ∂π| ≤ 2 / L ^ 2 * ∫ y, ‖y - m‖ ^ 4 ∂π := by
  rw [← integral_sub (integrable_cpr hπ i j) (integrable_cprL hL.le m i j), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
    (hπ.const_mul _) (ae_of_all _ fun y => ?_))
  have := abs_cpr_sub_cprL_le hL m i j y
  calc |cpr m i j y - cprL L m i j y| ≤ 2 * ‖y - m‖ ^ 4 / L ^ 2 := this
    _ = 2 / L ^ 2 * ‖y - m‖ ^ 4 := by ring

/-- **Comparison of a centred second moment** of two probability laws. -/
theorem abs_integral_cpr_sub_le {π N : Measure R3} [IsProbabilityMeasure π] [IsProbabilityMeasure N] {m : R3}
    (hπ : Integrable (fun y => ‖y - m‖ ^ 4) π) (hN : Integrable (fun y => ‖y - m‖ ^ 4) N) {K : ℝ}
    (hK : ∫ y, ‖y - m‖ ^ 4 ∂π + ∫ y, ‖y - m‖ ^ 4 ∂N ≤ K) {L : ℝ} (hL : 2 ≤ L) (i j : Fin 3) :
    |∫ y, cpr m i j y ∂π - ∫ y, cpr m i j y ∂N| ≤ L ^ 2 * dBL π N + 2 / L ^ 2 * K := by
  have hL0 : 0 < L := by linarith
  have h1 := abs_integral_cpr_sub_cprL_le hπ hL0 i j
  have h2 := abs_integral_cpr_sub_cprL_le hN hL0 i j
  set g : R3 → ℝ := fun y => (L ^ 2)⁻¹ * cprL L m i j y
  have hg1 : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_mul, abs_inv, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact abs_cprL_le hL0.le m i j y
  have hgL : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← mul_sub, abs_mul, abs_inv,
      abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h2L : 2 * L ≤ L ^ 2 := by nlinarith
    exact (abs_cprL_sub_le hL0.le m i j y y').trans (mul_le_mul_of_nonneg_right h2L (norm_nonneg _))
  have h3 := le_dBL (μ := π) (ν := N) hg1 hgL
  have e : ∀ ρ : Measure R3, ∫ y, cprL L m i j y ∂ρ = L ^ 2 * ∫ y, g y ∂ρ := fun ρ => by
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h4 : |∫ y, cprL L m i j y ∂π - ∫ y, cprL L m i j y ∂N| ≤ L ^ 2 * dBL π N := by
    rw [e, e, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 2 / L ^ 2 * ∫ y, ‖y - m‖ ^ 4 ∂π + 2 / L ^ 2 * ∫ y, ‖y - m‖ ^ 4 ∂N ≤ 2 / L ^ 2 * K := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have := abs_sub_le (∫ y, cpr m i j y ∂π) (∫ y, cprL L m i j y ∂π) (∫ y, cpr m i j y ∂N)
  have := abs_sub_le (∫ y, cprL L m i j y ∂π) (∫ y, cprL L m i j y ∂N) (∫ y, cpr m i j y ∂N)
  rw [abs_sub_comm (∫ y, cprL L m i j y ∂N)] at this
  linarith

/-- The centred second moments of `N(m, S)` are the entries of `S`. -/
theorem integral_cpr_gaussianLaw {m : R3} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (i j : Fin 3) :
    ∫ y, cpr m i j y ∂gaussianLaw m S = S i j := by
  have hmean : ∀ k : Fin 3, ∫ y : R3, y k ∂gaussianLaw m S = m k := fun k => by
    have h := (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian m S))
    rw [gaussianLaw]
    have e : ∫ x : R3, id x ∂multivariateGaussian m S = m := integral_id_multivariateGaussian
    rw [e] at h
    exact h
  have h := covariance_eval_multivariateGaussian (μ := m) hS i j
  rw [covariance] at h
  rw [← h, ← gaussianLaw]
  simp only [cpr, hmean]

/-- The operator norm of a real `3 × 3` matrix is at most the sum of the absolute values of its entries. -/
theorem matOpNorm_le_sum_abs (A : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm A ≤ ∑ i, ∑ j, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w := Matrix.toEuclideanCLM (𝕜 := ℝ) A v
  have hw : ∀ i, |w i| ≤ (∑ j, |A i j|) * ‖v‖ := fun i => by
    have e : w i = ∑ j, A i j * v j := rfl
    rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coord_le v j) (abs_nonneg _)
  have h1 : ‖w‖ ≤ ∑ i, |w i| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, Fin.sum_univ_three, sq_abs]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), sq_abs (w 0), sq_abs (w 1), sq_abs (w 2)]
  calc ‖w‖ ≤ ∑ i, |w i| := h1
    _ ≤ ∑ i, (∑ j, |A i j|) * ‖v‖ := Finset.sum_le_sum fun i _ => hw i
    _ = (∑ i, ∑ j, |A i j|) * ‖v‖ := by rw [Finset.sum_mul]

end QD.RandomLocal
