module

public import QD.Lib.HeightLength
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 13.8, Step 3, Step 3: the window of the heights on a stretch and the energy interval of the parameters

* `height_window`: on a stretch `[s_a, s_b]` between consecutive correction times (`1 - s_a ≤ 4(1 - s_b)`,
  `Lib.M8GoodSet.one_sub_le_four_mul`), `h₀ = h(1 - s_a) ≤ h(1 - t) ≤ 2h₀`: the hypothesis `hh` of `StopSet.block_le`,
  `StopSet.cont_le`, `StopSet.circ_le` and `circLoc_tail`, with `h₀ = h(1 - s_a)`.
* `mul_mem_Icc_min_max`: `E' = √(s_fin)E ∈ I' = [min(a, 0), max(b, 0)]` for `E ∈ [a, b]` (the interval of the tails).
-/

@[expose] public section

namespace QD.M8Distances

/-- **The window of the heights on a stretch.** See the module docstring. -/
lemma height_window {sa sb t η : ℝ} (hη : 0 < η) (hsat : sa ≤ t) (htb : t ≤ sb) (hb1 : sb ≤ 1)
    (h4 : 1 - sa ≤ 4 * (1 - sb)) :
    heightLength (1 - sa) η ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η := by
  have ht : 0 < 1 - t + η := by linarith
  have ha : 0 < 1 - sa + η := by linarith
  have h0a : 0 ≤ heightLength (1 - sa) η := Real.rpow_nonneg ha.le _
  have h0t : 0 ≤ heightLength (1 - t) η := Real.rpow_nonneg ht.le _
  have sa2 := QD.Lib.HeightLength.heightLength_sq ha
  have st2 := QD.Lib.HeightLength.heightLength_sq ht
  refine ⟨(pow_le_pow_iff_left₀ h0a h0t two_ne_zero).1 ?_, (pow_le_pow_iff_left₀ h0t (by linarith) two_ne_zero).1 ?_⟩
  · rw [sa2, st2]
    exact inv_anti₀ ht (by linarith)
  · rw [mul_pow, sa2, st2]
    have h1 : 1 - sa + η ≤ 4 * (1 - t + η) := by linarith
    have h2 : (4 * (1 - t + η))⁻¹ ≤ (1 - sa + η)⁻¹ := inv_anti₀ ha h1
    rw [mul_inv] at h2
    have h3 : (1 - t + η)⁻¹ = 4 * ((4 : ℝ)⁻¹ * (1 - t + η)⁻¹) := by ring
    rw [h3]
    norm_num
    linarith

/-- `tE ∈ [min(a, 0), max(b, 0)]` for `E ∈ [a, b]` and `0 ≤ t ≤ 1`. -/
lemma mul_mem_Icc_min_max {a b E t : ℝ} (hE : E ∈ Set.Icc a b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * E ∈ Set.Icc (min a 0) (max b 0) := by
  obtain ⟨haE, hEb⟩ := hE
  rcases le_total 0 E with h | h
  · refine ⟨(min_le_right _ _).trans (mul_nonneg ht0 h), ?_⟩
    exact (mul_le_of_le_one_left h ht1).trans (hEb.trans (le_max_left _ _))
  · refine ⟨(min_le_left _ _).trans (haE.trans ?_), (mul_nonpos_of_nonneg_of_nonpos ht0 h).trans (le_max_right _ _)⟩
    nlinarith

end QD.M8Distances
