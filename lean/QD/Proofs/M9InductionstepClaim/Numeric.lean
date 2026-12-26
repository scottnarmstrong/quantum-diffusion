module

public import QD.Lib.BoundaryLevels
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.ENNReal.Real

/-!
# Claim `M9InductionstepClaim`: the numerical comparisons of the step

proof of Theorem 3.3: the bound (14.33) fits in `𝖺_j`, the bound (14.40) fits in `𝖾_j` once
`C_𝖾` exceeds three times the constant of Lemma 14.22 (`J_-^{-0.1} = J^{-1/(10B)} ≤ J^{-γ₃}`), and the failure
`n^{-D_raw} + O(n^{-D₀-5})` is at most `n^{-D₀}`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace QD.M9InductionstepClaim

/-- The bound of (14.33) (and `𝖺₀` at level zero) is at most `𝖺_j` once `C ≤ C_𝖺`. -/
lemma aj_le (M : ℕ) {B : ℝ} (hB : 1 ≤ B) {Ca Cev : ℝ} (h : Cev ≤ Ca) (j : ℕ) :
    (if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundA M B Ca (j - 1) + Cev * (lengthJ M B (j - 1) ^ (-0.1 : ℝ) + lengthJ M B j ^ (-0.0001 : ℝ))) ≤
      errorBoundA M B Ca j := by
  have hpos : ∀ i, 0 < lengthJ M B i := fun i => zero_lt_one.trans_le ((QD.Lib.BoundaryLevels.lengthJ_mono hB).2 i)
  rcases j with _ | k
  · simp [errorBoundA]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have ht : 0 ≤ lengthJ M B k ^ (-0.1 : ℝ) + lengthJ M B (k + 1) ^ (-0.0001 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (hpos k).le _) (Real.rpow_nonneg (hpos (k + 1)).le _)
    unfold errorBoundA
    rw [Finset.sum_range_succ, mul_add]
    unfold Numbers.flowIncrementExp Numbers.removalIncrementExp
    linarith [mul_le_mul_of_nonneg_right h ht]

/-- The bound of (14.40) at level `k + 1` is at most `𝖾_{k+1}` once `3 max(C, 0) ≤ C_𝖾`. -/
lemma ej_le {M : ℕ} {B Ce Crr γ₃ : ℝ} (hB : 1 ≤ B) (hγ : 0 ≤ γ₃) (hBγ : B * γ₃ ≤ 0.1) (hγ2 : γ₃ ≤ 0.2)
    (hCe : 3 * max Crr 0 ≤ Ce) (k : ℕ) :
    errorBoundE M B Ce γ₃ k + Crr * (lengthJ M B k ^ (-0.1 : ℝ) + lengthJ M B (k + 1) ^ (-0.2 : ℝ) +
        Real.log (lengthJ M B (k + 1)) ^ (-Numbers.gluingIncrementExp) + lengthJ M B (k + 1) ^ (-(3 * γ₃))) ≤
      errorBoundE M B Ce γ₃ (k + 1) := by
  have hJm : 1 ≤ lengthJ M B k := (QD.Lib.BoundaryLevels.lengthJ_mono hB).2 k
  have hJ : 1 ≤ lengthJ M B (k + 1) := (QD.Lib.BoundaryLevels.lengthJ_mono hB).2 (k + 1)
  have hpos : ∀ i, 0 < lengthJ M B i := fun i => zero_lt_one.trans_le ((QD.Lib.BoundaryLevels.lengthJ_mono hB).2 i)
  set u := lengthJ M B (k + 1) ^ (-γ₃) with hu
  set L := Real.log (lengthJ M B (k + 1)) ^ (-Numbers.gluingIncrementExp) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg hJ) _
  have h1 : lengthJ M B k ^ (-0.1 : ℝ) ≤ u := by
    have e : u = lengthJ M B k ^ (B * -γ₃) := by
      rw [hu, Real.rpow_mul (hpos k).le]
      rfl
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hJm (by linarith)
  have h2 : lengthJ M B (k + 1) ^ (-0.2 : ℝ) ≤ u := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have h3 : lengthJ M B (k + 1) ^ (-(3 * γ₃)) ≤ u := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hX0 : 0 ≤ lengthJ M B k ^ (-0.1 : ℝ) + lengthJ M B (k + 1) ^ (-0.2 : ℝ) + L +
      lengthJ M B (k + 1) ^ (-(3 * γ₃)) :=
    add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg (hpos k).le _)
      (Real.rpow_nonneg (hpos (k + 1)).le _)) hL0) (Real.rpow_nonneg (hpos (k + 1)).le _)
  have hK : 0 ≤ max Crr 0 := le_max_right _ _
  have hA : Crr * (lengthJ M B k ^ (-0.1 : ℝ) + lengthJ M B (k + 1) ^ (-0.2 : ℝ) + L +
      lengthJ M B (k + 1) ^ (-(3 * γ₃))) ≤ max Crr 0 * (3 * u + L) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (hpos (k + 1)).le _
  have hB' : max Crr 0 * (3 * u + L) ≤ Ce * (L + u) := by nlinarith
  unfold errorBoundE
  rw [Finset.sum_range_succ, mul_add]
  rw [← hu, ← hL]
  linarith

/-- `n^{-D_raw} + C n^{-D₀-5} ≤ n^{-D₀}` once `D_raw ≥ D₀ + 1` and `n ≥ 1 + max(C, 0)`. -/
lemma ofReal_add_le {x C D₀ Draw : ℝ} (hx : 1 + max C 0 ≤ x) (hD : D₀ + 1 ≤ Draw) :
    ENNReal.ofReal (x ^ (-Draw)) + ENNReal.ofReal (C * x ^ (-D₀ - 5)) ≤ ENNReal.ofReal (x ^ (-D₀)) := by
  have hK : 0 ≤ max C 0 := le_max_right _ _
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hC : ENNReal.ofReal (C * x ^ (-D₀ - 5)) ≤ ENNReal.ofReal (max C 0 * x ^ (-D₀ - 5)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _))
  refine (add_le_add_right hC _).trans ?_
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hx0.le _) (mul_nonneg hK (Real.rpow_nonneg hx0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : x ^ (-Draw) ≤ x ^ (-(D₀ + 1)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : x ^ (-D₀ - 5) ≤ x ^ (-(D₀ + 1)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e : x ^ (-(D₀ + 1)) = x ^ (-D₀) * x⁻¹ := by
    rw [show -(D₀ + 1) = -D₀ + -1 by ring, Real.rpow_add hx0, Real.rpow_neg_one]
  have hp : 0 < x ^ (-D₀) := Real.rpow_pos_of_pos hx0 _
  have h3 : (1 + max C 0) * x⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hx0]
    exact hx
  calc x ^ (-Draw) + max C 0 * x ^ (-D₀ - 5) ≤ (1 + max C 0) * x ^ (-(D₀ + 1)) := by nlinarith
    _ = x ^ (-D₀) * ((1 + max C 0) * x⁻¹) := by rw [e]; ring
    _ ≤ x ^ (-D₀) := mul_le_of_le_one_right hp.le h3

/-- `J₀ = exp(M^{0.9})` exceeds any given bound for `M` large. -/
lemma exists_le_exp (K : ℝ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → K ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) :=
  eventually_atTop.1 ((Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop K)

end QD.M9InductionstepClaim
