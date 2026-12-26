module

public import QD.Lib.IteratedDerivSupport
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lemma 20.4: the profiles

Derivative bounds for the modulated profiles `f(θ) χ(c + aθ)`, `cos(aθ) χ(θ)`,
`sin(aθ) χ(θ)`, and a smooth real profile equal to one on `supp χ` and supported in a fixed small neighbourhood of it, with
derivative bounds which do not depend on `χ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

namespace QD.IncrementsTime

open QD.Lib.IteratedDerivSupport

/-- Leibniz bound: the derivatives of the first factor are needed only on the support of the second. -/
lemma abs_iteratedDeriv_mul_le {φ χ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) {n : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hφb : ∀ j ≤ n, ∀ θ ∈ tsupport χ, |iteratedDeriv j φ θ| ≤ A)
    (hχb : ∀ j ≤ n, ∀ θ, |iteratedDeriv j χ θ| ≤ B) :
    ∀ i ≤ n, ∀ θ, |iteratedDeriv i (fun x => φ x * χ x) θ| ≤ 2 ^ n * A * B := by
  intro i hi θ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hχb 0 (Nat.zero_le _) 0)
  have k := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hφ hχ θ (n := i) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at k
  refine k.trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * |iteratedDeriv j φ θ| * |iteratedDeriv (i - j) χ θ| ≤
      (i.choose j : ℝ) * (A * B) := by
    intro j hj
    have hji : j ≤ n := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi
    have hij : i - j ≤ n := (Nat.sub_le _ _).trans hi
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases h : θ ∈ tsupport χ
    · exact mul_le_mul (hφb j hji θ h) (hχb _ hij θ) (abs_nonneg _) hA
    · rw [iteratedDeriv_eq_zero_of_notMem_tsupport h, abs_zero, mul_zero]
      exact mul_nonneg hA hB
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA hB)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ one_le_two hi

lemma abs_iteratedDeriv_affine_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (c : ℝ) {a B : ℝ} (ha : |a| ≤ 1) {j : ℕ}
    (hb : ∀ θ, |iteratedDeriv j χ θ| ≤ B) (θ : ℝ) : |iteratedDeriv j (fun x => χ (c + a * x)) θ| ≤ B := by
  have h1 : ContDiff ℝ j fun y => χ (c + y) := (hχ.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
  have e : iteratedDeriv j (fun x => χ (c + a * x)) θ = a ^ j * iteratedDeriv j χ (c + a * θ) := by
    rw [iteratedDeriv_comp_const_mul h1 a]
    simp only [iteratedDeriv_comp_const_add]
  rw [e, abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans (hb _)

/-- A function `g(aθ)` with all derivatives of `g` bounded by one. -/
lemma abs_iteratedDeriv_scaled_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hb : ∀ j x, |iteratedDeriv j g x| ≤ 1)
    {a : ℝ} (j : ℕ) (θ : ℝ) : |iteratedDeriv j (fun x => g (a * x)) θ| ≤ |a| ^ j := by
  rw [iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)) a, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (hb _ _)

lemma abs_iteratedDeriv_cos_scaled_le {a : ℝ} (ha : |a| ≤ 1) (j : ℕ) (θ : ℝ) :
    |iteratedDeriv j (fun x => Real.cos (a * x)) θ| ≤ 1 :=
  (abs_iteratedDeriv_scaled_le Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one j θ).trans
    (pow_le_one₀ (abs_nonneg _) ha)

lemma abs_iteratedDeriv_sin_scaled_le {a : ℝ} (ha : |a| ≤ 1) (j : ℕ) (θ : ℝ) :
    |iteratedDeriv j (fun x => Real.sin (a * x)) θ| ≤ 1 :=
  (abs_iteratedDeriv_scaled_le Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one j θ).trans
    (pow_le_one₀ (abs_nonneg _) ha)

lemma abs_iteratedDeriv_sin_small {a L : ℝ} (ha : |a| ≤ 1) (hL : 1 ≤ L) (j : ℕ) {θ : ℝ} (hθ : |θ| ≤ L) :
    |iteratedDeriv j (fun x => Real.sin (a * x)) θ| ≤ |a| * L := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
  | succ j =>
    refine (abs_iteratedDeriv_scaled_le Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one _ θ).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (abs_nonneg _) ha).trans hL) (abs_nonneg _)

lemma abs_iteratedDeriv_cos_sub_one_small {a L : ℝ} (ha : |a| ≤ 1) (hL : 1 ≤ L) (j : ℕ) {θ : ℝ} (hθ : |θ| ≤ L) :
    |iteratedDeriv j (fun x => Real.cos (a * x) - 1) θ| ≤ |a| * L := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    have k := Real.abs_cos_sub_cos_le (a * θ) 0
    rw [Real.cos_zero, sub_zero, abs_mul] at k
    exact k.trans (mul_le_mul_of_nonneg_left hθ (abs_nonneg _))
  | succ j =>
    have e : iteratedDeriv (j + 1) (fun x => Real.cos (a * x) - 1) =
        iteratedDeriv (j + 1) (fun x => Real.cos (a * x)) := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext x
      exact deriv_sub_const 1
    rw [e]
    refine (abs_iteratedDeriv_scaled_le Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one _ θ).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (abs_nonneg _) ha).trans hL) (abs_nonneg _)

lemma iteratedDeriv_convolution_right {f : ℝ → ℝ} (hf : LocallyIntegrable f) (j : ℕ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    iteratedDeriv j (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) =
      MeasureTheory.convolution f (iteratedDeriv j g) (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume := by
  induction j generalizing g with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have e : deriv (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) =
        MeasureTheory.convolution f (deriv g) (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume := by
      funext x
      exact (hc.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
        (hg.of_le (by exact_mod_cast le_top)) x).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', e]
    exact ih (hg.deriv' (n := ∞)) hc.deriv

/-- A smooth plateau equal to one on `S` and supported within `3r` of `S`, with derivative bounds depending only on `r`. -/
lemma exists_plateau {r : ℝ} (hr : 0 < r) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Set ℝ), ∃ χ₀ : ℝ → ℝ,
    ContDiff ℝ ∞ χ₀ ∧ (∀ θ ∈ S, χ₀ θ = 1) ∧ tsupport χ₀ ⊆ Metric.cthickening (3 * r) S ∧
      ∀ i ≤ n, ∀ θ, |iteratedDeriv i χ₀ θ| ≤ K := by
  set bp : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ with hbp
  set ρ : ℝ → ℝ := bp.normed volume with hρ
  have hρs : ContDiff ℝ ∞ ρ := bp.contDiff_normed
  have hρc : HasCompactSupport ρ := bp.hasCompactSupport_normed
  have hρ0 : ∀ x, ρ x ≠ 0 → |x| < r := by
    intro x hx
    have k : x ∈ Function.support ρ := hx
    rw [hρ, bp.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at k
    exact k
  have hit : ∀ i, ContDiff ℝ ∞ (iteratedDeriv i ρ) ∧ HasCompactSupport (iteratedDeriv i ρ) := by
    intro i
    induction i with
    | zero => exact ⟨by rwa [iteratedDeriv_zero], by rwa [iteratedDeriv_zero]⟩
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv' (n := ∞), ih.2.deriv⟩
  have hint : ∀ i, Integrable fun t => |iteratedDeriv i ρ t| := fun i =>
    ((hit i).1.continuous.integrable_of_hasCompactSupport (hit i).2).abs
  refine ⟨∑ i ∈ Finset.range (n + 1), ∫ t, |iteratedDeriv i ρ t|,
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _, fun S => ?_⟩
  set N : Set ℝ := Metric.cthickening (2 * r) S with hN
  set f : ℝ → ℝ := N.indicator fun _ => (1 : ℝ) with hf
  have hfl : LocallyIntegrable f :=
    (locallyIntegrable_const (1 : ℝ)).indicator Metric.isClosed_cthickening.measurableSet
  have hf1 : ∀ t, |f t| ≤ 1 := by
    intro t
    by_cases h : t ∈ N
    · rw [hf, Set.indicator_of_mem h, abs_one]
    · rw [hf, Set.indicator_of_notMem h, abs_zero]
      exact zero_le_one
  set χ₀ : ℝ → ℝ := MeasureTheory.convolution f ρ (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume with hχ₀
  have hval : ∀ (g : ℝ → ℝ) θ, (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) θ =
      ∫ t, f t * g (θ - t) := fun g θ => rfl
  refine ⟨χ₀, hρc.contDiff_convolution_right _ hfl hρs, fun θ hθ => ?_, ?_, fun i hi θ => ?_⟩
  · have e : ∀ t, f t * ρ (θ - t) = ρ (θ - t) := by
      intro t
      rcases eq_or_ne (ρ (θ - t)) 0 with h0 | h0
      · rw [h0, mul_zero]
      have ht : t ∈ N := by
        refine Metric.mem_cthickening_of_dist_le t θ (2 * r) S hθ ?_
        rw [Real.dist_eq, abs_sub_comm]
        exact (hρ0 _ h0).le.trans (by linarith)
      rw [hf, Set.indicator_of_mem ht, one_mul]
    rw [hχ₀, hval]
    simp only [e]
    rw [integral_sub_left_eq_self ρ volume θ, hρ, bp.integral_normed]
  · refine closure_minimal (fun θ hθ => ?_) Metric.isClosed_cthickening
    have h0 : ∃ t, f t * ρ (θ - t) ≠ 0 := by
      by_contra k
      push Not at k
      refine hθ ?_
      rw [hχ₀, hval]
      simp only [k, integral_zero]
    obtain ⟨t, ht⟩ := h0
    have htN : t ∈ N := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul ht)
    have htr : dist θ t ≤ r := by
      rw [Real.dist_eq]
      exact (hρ0 _ (right_ne_zero_of_mul ht)).le
    have key : Metric.infEDist θ S ≤ ENNReal.ofReal (3 * r) := by
      have h1 : Metric.infEDist t S ≤ ENNReal.ofReal (2 * r) := htN
      have h2 : edist θ t ≤ ENNReal.ofReal r := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal htr
      refine (Metric.infEDist_le_infEDist_add_edist (x := θ) (y := t)).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by linarith) hr.le]
      congr 1
      ring
    exact key
  · rw [hχ₀, iteratedDeriv_convolution_right hfl i hρs hρc, hval]
    have h1 : |∫ t, f t * iteratedDeriv i ρ (θ - t)| ≤ ∫ t, |iteratedDeriv i ρ t| := by
      rw [← integral_sub_left_eq_self (fun t => |iteratedDeriv i ρ t|) volume θ]
      refine (Real.norm_eq_abs _).symm.le.trans
        (norm_integral_le_of_norm_le ((hint i).comp_sub_left θ) (ae_of_all _ fun t => ?_))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 t)
    exact h1.trans (Finset.single_le_sum (f := fun i => ∫ t, |iteratedDeriv i ρ t|)
      (fun i _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

end QD.IncrementsTime
