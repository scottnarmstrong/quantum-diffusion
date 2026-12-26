module

public import QD.Defs.M1.Shifted
public import QD.Defs.M7.Continuation
public import QD.Defs.Setting.Lengths
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QD.Lib.DoublingScales

/-!
# Proposition 11.5: the heights `h = (τ + η)^{-1/2}` on the doubling intervals

The height increases with the time; at `s_J = 1 - J^{-2}` it is at least `J/2`
("`J ≤ 2h₀`"), at the final time at most `n`; on a doubling interval `[s_a, s_b]` it lies between `h_a` and `2h_a`; there are
at most `n + 1` doubling intervals, and each is fixed by its index `k`.
-/

@[expose] public section

open Real QD.Lib.DoublingScales

namespace QD.FContinuation

lemma one_sub_timeOf (J : ℝ) : 1 - timeOf J = J ^ (-2 : ℝ) := by
  unfold timeOf; ring

/-- Equal heights at two times of positive `τ + η` mean equal times. -/
lemma eq_of_heightLength_eq {η t t' : ℝ} (ht : 0 < 1 - t + η) (ht' : 0 < 1 - t' + η)
    (he : heightLength (1 - t) η = heightLength (1 - t') η) : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd he (heightLength_lt h ht').ne
  · exact h
  · exact absurd he (heightLength_lt h ht).ne'

/-- `h_J ≥ J/2` at `s_J = 1 - J^{-2}` for `η ≤ J^{-10}`, `J ≥ 1`. -/
lemma half_le_heightLength_sJ {J η : ℝ} (hJ : 1 ≤ J) (hη : 0 ≤ η) (hηJ : η ≤ J ^ (-10 : ℝ)) :
    J / 2 ≤ heightLength (1 - timeOf J) η := by
  have hJ0 : 0 < J := by linarith
  have h2 : J ^ (-10 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have hp : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  rw [one_sub_timeOf]
  unfold heightLength
  have hle : (J ^ (-2 : ℝ) + η) ^ (-(1 / 2 : ℝ)) ≥ (4 * J ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have e : (4 * J ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = J / 2 := by
    rw [Real.mul_rpow (by norm_num) hp.le, ← Real.rpow_mul hJ0.le]
    have e4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e4]
    norm_num
    ring
  linarith

/-- `τ + η > 0` up to the final time. -/
lemma pos_of_le_finalTime {n : ℕ} {η t : ℝ} (hn : 1 ≤ n) (hη : η = 0 ∨ (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (ht : t ≤ M7.finalTime n η) : 0 < 1 - t + η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  unfold M7.finalTime at ht
  rcases hη with h | h
  · rw [ite_eq_left h] at ht; rw [h]; linarith
  · split_ifs at ht <;> linarith

/-- The height at the final time is at most `n`. -/
lemma heightLength_finalTime_le {n : ℕ} {η : ℝ} (hn : 1 ≤ n) (hη : η = 0 ∨ (n : ℝ) ^ (-2 : ℝ) ≤ η) :
    heightLength (1 - M7.finalTime n η) η ≤ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have key : (n : ℝ) ^ (-2 : ℝ) ≤ 1 - M7.finalTime n η + η := by
    unfold M7.finalTime
    rcases hη with h | h
    · rw [ite_eq_left h, h]; linarith
    · split_ifs <;> linarith
  unfold heightLength
  calc (1 - M7.finalTime n η + η) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hp key (by norm_num)
    _ = n := by rw [← Real.rpow_mul hn0.le]; norm_num

/-- On a doubling interval the height lies between `h_a` and `2 h_a`. -/
lemma heightLength_doubling {η sa sb t sF : ℝ} (hsat : sa ≤ t) (htsb : t ≤ sb) (hpos : 0 < 1 - sb + η)
    (hb : heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η)) :
    heightLength (1 - sa) η ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η := by
  refine ⟨heightLength_le hsat (by linarith), ?_⟩
  calc heightLength (1 - t) η ≤ heightLength (1 - sb) η := heightLength_le htsb hpos
    _ ≤ 2 * heightLength (1 - sa) η := hb ▸ min_le_left _ _

/-- The index of a doubling interval is at most `n`: `2^k h_J = h_a ≤ h_F ≤ n` and `h_J ≥ 1`. -/
lemma index_le {n : ℕ} {η sJ sa sF : ℝ} {k : ℕ} (hJ1 : 1 ≤ heightLength (1 - sJ) η) (hsa : sa ≤ sF)
    (hpos : 0 < 1 - sF + η) (hF : heightLength (1 - sF) η ≤ n)
    (ha : heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η) : k < n := by
  have h1 : (2 : ℝ) ^ k ≤ n := by
    calc (2 : ℝ) ^ k ≤ 2 ^ k * heightLength (1 - sJ) η := le_mul_of_one_le_right (by positivity) hJ1
      _ = heightLength (1 - sa) η := ha.symm
      _ ≤ heightLength (1 - sF) η := heightLength_le hsa hpos
      _ ≤ n := hF
  have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  exact_mod_cast h2.trans_le h1

end QD.FContinuation
