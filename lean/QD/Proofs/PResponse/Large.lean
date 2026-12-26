module

public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Proposition 17.1: elementary size facts for the constants

* `rpow_neg_le_of_le`: `r^{-a} ≤ J^{-ba}` for `r ≥ J^b`.
* `ev_rpow_mul_exp_le`: `J^X exp(-J^{0.00003}) ≤ 1` for all large `J` (the conditional failure of Proposition
  11.1).
* `height_bound`: `h(τ)^{-0.1} = (τ+η)^{0.05} ≤ 2J^{-0.1}` for `η ≤ τ = J^{-2}`.
* `volume_closedBall_eq`: `|B_x| = |B_1| x³`.
* `ceil_four_bounds`: `r⁴ ≤ ⌈r⁴⌉ ≤ 2r⁴` for `r ≥ 1`.
-/

@[expose] public section

open Filter MeasureTheory

namespace QD.PResponse

lemma rpow_neg_le_of_le {J r a b : ℝ} (hJ : 1 ≤ J) (hr : J ^ b ≤ r) (ha : 0 ≤ a) :
    r ^ (-a) ≤ J ^ (-(b * a)) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have e : J ^ (-(b * a)) = (J ^ b) ^ (-a) := by rw [← Real.rpow_mul hJ0.le]; ring_nf
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hr (by linarith)

lemma ev_rpow_mul_exp_le (X : ℝ) : ∀ᶠ J : ℝ in atTop, J ^ X * Real.exp (-(J ^ (0.00003 : ℝ))) ≤ 1 := by
  -- `X log J ≤ J^{0.00003}` for large `J`
  have hlog : ∀ᶠ J : ℝ in atTop, |X| * Real.log J ≤ J ^ (0.00003 : ℝ) := by
    filter_upwards [((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.00003)).const_mul_left |X|).bound one_pos,
      eventually_ge_atTop 1] with J hJ hJ1
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hJ
    exact (Real.le_norm_self _).trans hJ
  filter_upwards [hlog, eventually_ge_atTop 1] with J hJ hJ1
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  rw [Real.rpow_def_of_pos hJ0, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  have : Real.log J * X ≤ |X| * Real.log J := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self X) (Real.log_nonneg hJ1)
  linarith

/-- `h^{-0.1} ≤ 2J^{-0.1}` at the height `η ≤ τ = J^{-2}`. -/
lemma height_bound {J η : ℝ} (hJ : 1 ≤ J) (hη : 0 < η) (hητ : η ≤ J ^ (-2 : ℝ)) :
    heightLength (J ^ (-2 : ℝ)) η ^ (-0.1 : ℝ) ≤ 2 * J ^ (-0.1 : ℝ) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hτ : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  unfold heightLength
  rw [← Real.rpow_mul (by positivity)]
  have e : -(1 / 2 : ℝ) * -0.1 = 0.05 := by norm_num
  rw [e]
  calc (J ^ (-2 : ℝ) + η) ^ (0.05 : ℝ) ≤ (2 * J ^ (-2 : ℝ)) ^ (0.05 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = 2 ^ (0.05 : ℝ) * J ^ (-0.1 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hτ.le, ← Real.rpow_mul hJ0.le]
        norm_num
    _ ≤ 2 * J ^ (-0.1 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (0.05 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

/-- The volume of a ball in `ℝ³`. -/
lemma volume_closedBall_eq {x : ℝ} (hx : 0 ≤ x) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * x ^ 3 := by
  rw [Measure.addHaar_closedBall _ _ hx, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

lemma ceil_four_bounds {r : ℝ} (hr : 1 ≤ r) : r ^ 4 ≤ ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ∧ ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ≤ 2 * r ^ 4 := by
  have h1 : 1 ≤ r ^ 4 := one_le_pow₀ hr
  refine ⟨Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r ^ 4)
  linarith

end QD.PResponse
