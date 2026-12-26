module

public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Nat

/-!
# `M6DistanceClaim`: the doubling times

The doubling times `t_k = (1 + η)(1 - 4^{-k})` have `h(t_k) = h(0) 2^k` (`h(t) = (1 - t + η)^{-1/2}`), and every time `s`
lies after a last doubling time `t_K ≤ s` with `h(s) ≤ 2 h(t_K)` (§10.4, "at the preceding doubling times").
-/

public section

namespace QD.M6DistanceClaim

/-- The doubling time `t_k = (1 + η)(1 - 4^{-k})`. -/
noncomputable def dtime (η : ℝ) (k : ℕ) : ℝ :=
  (1 + η) * (1 - (4 : ℝ)⁻¹ ^ k)

variable {η : ℝ}

lemma dtime_zero (η : ℝ) : dtime η 0 = 0 := by
  simp [dtime]

lemma one_sub_dtime_add (η : ℝ) (k : ℕ) : 1 - dtime η k + η = (1 + η) * (4 : ℝ)⁻¹ ^ k := by
  unfold dtime
  ring

lemma dtime_nonneg (hη : 0 ≤ η) (k : ℕ) : 0 ≤ dtime η k := by
  unfold dtime
  have : (4 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ 1 + η := by linarith
  nlinarith

lemma dtime_mono (hη : 0 ≤ η) : Monotone (dtime η) := by
  intro j k hjk
  unfold dtime
  have : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  have : (0 : ℝ) ≤ 1 + η := by linarith
  nlinarith

lemma height_dtime (hη : 0 ≤ η) (k : ℕ) : heightLength (1 - dtime η k) η = heightLength 1 η * 2 ^ k := by
  unfold heightLength
  rw [one_sub_dtime_add, Real.mul_rpow (by linarith) (by positivity), inv_pow,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
  congr 1
  rw [show (4 : ℝ) ^ k = (2 ^ k) ^ (2 : ℝ) by rw [Real.rpow_two, ← pow_mul, pow_mul']; norm_num,
    ← Real.rpow_mul (by positivity)]
  norm_num

lemma height_le_iff {u s : ℝ} (hu : 0 < 1 - u + η) (hs : 0 < 1 - s + η) :
    heightLength (1 - u) η ≤ heightLength (1 - s) η ↔ u ≤ s := by
  unfold heightLength
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_rpow_of_neg hu (by linarith : 1 - u + η < 1 - s + η) (by norm_num : -(1 / 2 : ℝ) < 0)
    linarith
  · intro h
    exact Real.rpow_le_rpow_of_nonpos hs (by linarith) (by norm_num)

/-- The last doubling time before `s`. -/
lemma exists_last (hη : 0 ≤ η) {s : ℝ} (hs0 : 0 ≤ s) (hpos : 0 < 1 - s + η) (N : ℕ)
    (hN : ∀ k, dtime η k ≤ s → k ≤ N) :
    ∃ K ≤ N, dtime η K ≤ s ∧ heightLength (1 - s) η ≤ 2 * heightLength (1 - dtime η K) η := by
  have hpk : ∀ k, 0 < 1 - dtime η k + η := fun k => by
    rw [one_sub_dtime_add]; positivity
  refine ⟨Nat.findGreatest (fun k => dtime η k ≤ s) N, Nat.findGreatest_le N, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun k => dtime η k ≤ s) (Nat.zero_le N) (by rw [dtime_zero]; exact hs0)
  · set K := Nat.findGreatest (fun k => dtime η k ≤ s) N
    have hlt : s < dtime η (K + 1) := by
      by_contra hle
      push Not at hle
      have hK1 : K + 1 ≤ N := hN _ hle
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self K) hK1 hle
    have h1 : heightLength (1 - s) η ≤ heightLength (1 - dtime η (K + 1)) η :=
      (height_le_iff hpos (hpk _)).2 hlt.le
    rw [height_dtime hη, pow_succ] at h1
    rw [height_dtime hη]
    linarith

end QD.M6DistanceClaim
