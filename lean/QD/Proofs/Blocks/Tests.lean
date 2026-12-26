module

public import QD.Proofs.Blocks.Heat
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proposition 21.1: the cut-off characters as tests of Proposition 21.4

proof of Proposition 21.1 ("Multiply the character by a smooth cutoff between zero and one, equal to one on the ball of
radius `J^σ/2` and supported in the ball of radius `J^σ`. The real and imaginary parts are tests of Proposition 21.4, since
their `C^{12}` norms are at most `C(1 + |q|)^{12}`"). Here the cutoff radius is `ρ ≥ 1` (later `ρ = r^{2β} ≤ J^σ`): the tests
`ζ(y/ρ) cos(q·y)`, `ζ(y/ρ) sin(q·y)` are smooth, bounded by `1`, supported in the ball of radius `ρ`, and
`‖D^i‖ ≤ C_ζ (1 + |q|)^i` (Leibniz, and composition with linear maps of norms `ρ⁻¹ ≤ 1` and `|q|`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace QD.Blocks

/-- The bump of the cutoff. -/
noncomputable def cutBump : ContDiffBump (0 : R3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cutoff `ζ`: smooth, `0 ≤ ζ ≤ 1`, `ζ = 1` on the ball of radius `1/2`, supported in the ball of radius `1`. -/
noncomputable def zeta : R3 → ℝ :=
  fun y => cutBump y

lemma contDiff_zeta : ContDiff ℝ ∞ zeta :=
  cutBump.contDiff

lemma zeta_nonneg (y : R3) : 0 ≤ zeta y :=
  cutBump.nonneg

lemma zeta_le_one (y : R3) : zeta y ≤ 1 :=
  cutBump.le_one

lemma zeta_eq_one {y : R3} (hy : ‖y‖ ≤ 1 / 2) : zeta y = 1 :=
  cutBump.one_of_mem_closedBall (by simpa [cutBump] using hy)

lemma tsupport_zeta : tsupport zeta = Metric.closedBall 0 1 :=
  cutBump.tsupport_eq

lemma hasCompactSupport_zeta : HasCompactSupport zeta :=
  cutBump.hasCompactSupport

lemma exists_bound_zeta : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 12, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C := fun i =>
    (hasCompactSupport_zeta.iteratedFDeriv i).exists_bound_of_continuous
      (contDiff_zeta.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range 13, max (C j) 0, Finset.sum_nonneg fun j _ => le_max_right _ _, ?_⟩
  intro i hi y
  have hsingle : max (C i) 0 ≤ ∑ j ∈ Finset.range 13, max (C j) 0 :=
    Finset.single_le_sum (f := fun j => max (C j) 0) (fun j _ => le_max_right _ _) (Finset.mem_range.2 (by omega))
  exact (hC i y).trans ((le_max_left (C i) 0).trans hsingle)

lemma norm_iteratedFDeriv_comp_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (L : R3 →L[ℝ] ℝ) (n : ℕ) (y : R3) :
    ‖iteratedFDeriv ℝ n (g ∘ L) y‖ ≤ ‖iteratedFDeriv ℝ n g (L y)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hg y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

lemma norm_iteratedFDeriv_comp_le' {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (L : R3 →L[ℝ] R3) (n : ℕ) (y : R3) :
    ‖iteratedFDeriv ℝ n (g ∘ L) y‖ ≤ ‖iteratedFDeriv ℝ n g (L y)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hg y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

lemma norm_iteratedFDeriv_cos_le (n : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ n Real.cos t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_eq_abs]
    exact Real.abs_cos_le_one t
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_eq_abs]
    exact Real.abs_sin_le_one t

lemma norm_iteratedFDeriv_sin_le (n : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ n Real.sin t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_eq_abs]
    exact Real.abs_sin_le_one t
  · rw [Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_eq_abs]
    exact Real.abs_cos_le_one t

/-- The scaled cutoff `y ↦ ζ(y/ρ)` as a composition. -/
lemma zeta_scaled_eq (ρ : ℝ) : (fun y : R3 => zeta (ρ⁻¹ • y)) = zeta ∘ (ρ⁻¹ • ContinuousLinearMap.id ℝ R3) := by
  ext y
  simp

lemma trig_inner_eq (g : ℝ → ℝ) (q : R3) : (fun y : R3 => g ⟪q, y⟫) = g ∘ (innerSL ℝ q) := by
  ext y
  simp

lemma norm_iteratedFDeriv_zeta_scaled_le {C ρ : ℝ} (hC : ∀ i ≤ 12, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C) (hρ : 1 ≤ ρ)
    {i : ℕ} (hi : i ≤ 12) (y : R3) : ‖iteratedFDeriv ℝ i (fun y : R3 => zeta (ρ⁻¹ • y)) y‖ ≤ C := by
  rw [zeta_scaled_eq]
  have hL : ‖ρ⁻¹ • ContinuousLinearMap.id ℝ R3‖ ≤ 1 := by
    refine (norm_smul_le (ρ⁻¹ : ℝ) (ContinuousLinearMap.id ℝ R3)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ρ⁻¹ * ‖ContinuousLinearMap.id ℝ R3‖ ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ hρ) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine (norm_iteratedFDeriv_comp_le' contDiff_zeta _ i y).trans ?_
  have h1 := hC i hi ((ρ⁻¹ • ContinuousLinearMap.id ℝ R3) y)
  have h2 : ‖ρ⁻¹ • ContinuousLinearMap.id ℝ R3‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
  nlinarith [norm_nonneg (iteratedFDeriv ℝ i zeta ((ρ⁻¹ • ContinuousLinearMap.id ℝ R3) y)),
    pow_nonneg (norm_nonneg (ρ⁻¹ • ContinuousLinearMap.id ℝ R3)) i]

/-- Leibniz bound for `ζ(y/ρ) g(q·y)` with `|g^{(j)}| ≤ 1`. -/
lemma norm_iteratedFDeriv_test_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgb : ∀ n t, ‖iteratedFDeriv ℝ n g t‖ ≤ 1)
    {C ρ : ℝ} (hC : ∀ i ≤ 12, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C) (hC0 : 0 ≤ C) (hρ : 1 ≤ ρ) (q : R3) {n : ℕ}
    (hn : n ≤ 12) (y : R3) :
    ‖iteratedFDeriv ℝ n (fun y : R3 => zeta (ρ⁻¹ • y) * g ⟪q, y⟫) y‖ ≤ C * (1 + ‖q‖) ^ n := by
  have hz : ContDiff ℝ ∞ (fun y : R3 => zeta (ρ⁻¹ • y)) := contDiff_zeta.comp (contDiff_id.const_smul ρ⁻¹)
  have ht : ContDiff ℝ ∞ (fun y : R3 => g ⟪q, y⟫) := hg.comp (contDiff_const.inner ℝ contDiff_id)
  refine (norm_iteratedFDeriv_mul_le hz ht y (by exact_mod_cast le_top)).trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := norm_iteratedFDeriv_zeta_scaled_le hC hρ (hi'.trans hn) y
  have h2 : ‖iteratedFDeriv ℝ (n - i) (fun y : R3 => g ⟪q, y⟫) y‖ ≤ ‖q‖ ^ (n - i) := by
    rw [trig_inner_eq]
    refine (norm_iteratedFDeriv_comp_le hg _ _ y).trans ?_
    rw [innerSL_apply_norm]
    have := hgb (n - i) ((innerSL ℝ q) y)
    nlinarith [pow_nonneg (norm_nonneg q) (n - i)]
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : R3 => zeta (ρ⁻¹ • y)) y‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun y : R3 => g ⟪q, y⟫) y‖
      ≤ (n.choose i : ℝ) * C * ‖q‖ ^ (n - i) := by
        gcongr
    _ = C * (1 ^ i * ‖q‖ ^ (n - i) * (n.choose i : ℝ)) := by ring

lemma contDiff_cosTest (ρ : ℝ) (q : R3) : ContDiff ℝ ∞ (cosTest zeta ρ q) := by
  unfold cosTest
  exact (contDiff_zeta.comp (contDiff_id.const_smul ρ⁻¹)).mul
    (Real.contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id))

lemma contDiff_sinTest (ρ : ℝ) (q : R3) : ContDiff ℝ ∞ (sinTest zeta ρ q) := by
  unfold sinTest
  exact (contDiff_zeta.comp (contDiff_id.const_smul ρ⁻¹)).mul
    (Real.contDiff_sin.comp (contDiff_const.inner ℝ contDiff_id))

lemma abs_cosTest_le (ρ : ℝ) (q y : R3) : |cosTest zeta ρ q y| ≤ 1 := by
  rw [cosTest, abs_mul, abs_of_nonneg (zeta_nonneg _)]
  exact (mul_le_mul (zeta_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma abs_sinTest_le (ρ : ℝ) (q y : R3) : |sinTest zeta ρ q y| ≤ 1 := by
  rw [sinTest, abs_mul, abs_of_nonneg (zeta_nonneg _)]
  exact (mul_le_mul (zeta_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma tsupport_test_subset {g : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (q : R3) :
    tsupport (fun y : R3 => zeta (ρ⁻¹ • y) * g ⟪q, y⟫) ⊆ Metric.closedBall 0 ρ := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hy
  have hz : zeta (ρ⁻¹ • y) ≠ 0 := left_ne_zero_of_mul hy
  have hmem : ρ⁻¹ • y ∈ tsupport zeta := subset_tsupport _ hz
  rw [tsupport_zeta, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hmem

lemma iteratedFDeriv_cosTest_le {C ρ : ℝ} (hC : ∀ i ≤ 12, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C) (hC0 : 0 ≤ C)
    (hρ : 1 ≤ ρ) (q : R3) {n : ℕ} (hn : n ≤ 12) (y : R3) :
    ‖iteratedFDeriv ℝ n (cosTest zeta ρ q) y‖ ≤ C * (1 + ‖q‖) ^ n :=
  norm_iteratedFDeriv_test_le Real.contDiff_cos norm_iteratedFDeriv_cos_le hC hC0 hρ q hn y

lemma iteratedFDeriv_sinTest_le {C ρ : ℝ} (hC : ∀ i ≤ 12, ∀ y, ‖iteratedFDeriv ℝ i zeta y‖ ≤ C) (hC0 : 0 ≤ C)
    (hρ : 1 ≤ ρ) (q : R3) {n : ℕ} (hn : n ≤ 12) (y : R3) :
    ‖iteratedFDeriv ℝ n (sinTest zeta ρ q) y‖ ≤ C * (1 + ‖q‖) ^ n :=
  norm_iteratedFDeriv_test_le Real.contDiff_sin norm_iteratedFDeriv_sin_le hC hC0 hρ q hn y

end QD.Blocks
