module

public import QD.Proofs.PHomresp.Tail
public import QD.Defs.M11.Response

/-!
# Proposition 16.3: decay of the tests, of products and of sampled differences (proof of Proposition 16.3)

* `test_eq_zero`, `decayBound_of_test`: a test with support radius and `C^{12}` norm at most `K` vanishes beyond `K` and has
  derivatives at most `K(1 + K)^{10}(1 + |y|)^{-10}`.
* `decayBound_mul`: `D^m(fg)` by Leibniz, for `f` with bounded derivatives and `g` with decay.
* `sample_diff_le`: `|F(y/r) - F(x/r)| ≤ 2^{10} P wt(x) |y - x|/r` for `|y - x| ≤ r`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.PHomresp

open QD.Lib.ResponseWeight


lemma test_eq_zero {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsTestFunctionWithin K f) {y : EuclideanSpace ℝ (Fin 3)} (hy : K < ‖y‖) : f y = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := hf.2.1 h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

lemma iteratedFDeriv_test_eq_zero {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsTestFunctionWithin K f) (m : ℕ) {y : EuclideanSpace ℝ (Fin 3)} (hy : K < ‖y‖) :
    iteratedFDeriv ℝ m f y = 0 := by
  refine Function.notMem_support.1 fun h => ?_
  have := hf.2.1 (support_iteratedFDeriv_subset m h)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- **The decay of a test.** -/
lemma decayBound_of_test {K : ℝ} (hK : 0 ≤ K) {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IsTestFunctionWithin K f) :
    DecayBound 12 (K * (1 + K) ^ 10) f := by
  intro m hm y
  by_cases hy : K < ‖y‖
  · rw [iteratedFDeriv_test_eq_zero hf m hy, norm_zero]
    positivity
  · push Not at hy
    have h1 : 1 ≤ (1 + K) ^ 10 * (1 + ‖y‖) ^ (-10 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 10
    calc ‖iteratedFDeriv ℝ m f y‖ ≤ K := hf.2.2 m hm y
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * ((1 + K) ^ 10 * (1 + ‖y‖) ^ (-10 : ℤ)) := mul_le_mul_of_nonneg_left h1 hK
      _ = _ := by ring

/-- **The decay of a product** (Leibniz). -/
lemma decayBound_mul {N : ℕ} {K P : ℝ} (hK : 0 ≤ K) {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g)
    (hfK : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ K) (hD : DecayBound N P g) :
    DecayBound N (2 ^ N * K * P) (fun y => f y * g y) := by
  have hP := decay_P_nonneg hD
  intro m hm y
  refine (norm_iteratedFDeriv_mul_le hf hg y (by exact_mod_cast hm)).trans ?_
  have hw : 0 ≤ (1 + ‖y‖) ^ (-10 : ℤ) := by positivity
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (m - i) g y‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * K * (P * (1 + ‖y‖) ^ (-10 : ℤ)) :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          gcongr
          · exact hfK i (hi'.trans hm) y
          · exact hD (m - i) ((Nat.sub_le m i).trans hm) y
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * K * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = 2 ^ m * K * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := by
        congr 2
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ N * K * (P * (1 + ‖y‖) ^ (-10 : ℤ)) := by
        gcongr
        norm_num
    _ = _ := by ring

/-- **Sampled differences.** -/
lemma sample_diff_le {N : ℕ} {P r : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : ContDiff ℝ N F) (hD : DecayBound N P F) (hN : 1 ≤ N)
    (hr : 0 < r) {x y : Site} (hxy : Site.norm (y - x) ≤ r) :
    ‖F (samplePt r y) - F (samplePt r x)‖ ≤ 2 ^ 10 * P * wt r x * (Site.norm (y - x) / r) := by
  have h0 : Site.norm (x - x) ≤ r := by
    rw [sub_self, QD.Lib.M11CorrectorFields.siteNorm_zero]
    exact hr.le
  have h := norm_dd_sample_sub_le hF hD hr (n := 0) (by omega) ![] h0 hxy
  simp only [dd, iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  exact h

end QD.PHomresp
