module

public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `M6TraceClaim`: the doubling intervals (§10.4)
-/

public section

open MeasureTheory

namespace QD.M6TraceClaim

/-- The number of doubling times in the range `h ≤ M^b` is at most `C_b (1 + log M)`. -/
lemma doubling_count (b : ℝ) (hb : 0 < b) : ∃ Cb : ℝ, 0 < Cb ∧ ∀ M : ℕ, 1 ≤ M → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ k : ℕ,
    heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + b / Real.log 2, by positivity, fun M hM η hη hη1 k hk => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hlow : 1 / 2 ≤ heightLength 1 η := by
    have h1 : 0 < 1 + η := by linarith
    have h3 : √(1 + η) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    rw [heightLength, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr h1) h3
  have h4 : (2 : ℝ) ^ k ≤ 2 * (M : ℝ) ^ b := by
    have := (mul_le_mul_of_nonneg_right hlow (pow_nonneg zero_le_two k)).trans hk
    linarith
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hM0 b).ne', Real.log_rpow hM0] at h5
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h6 : (k : ℝ) ≤ 1 + b / Real.log 2 * Real.log M := by
    refine le_of_mul_le_mul_right (h5.trans_eq ?_) h2
    field_simp
  have h7 : 0 ≤ b / Real.log 2 := by positivity
  nlinarith only [h6, h7, hL]

/-- On an interval on which the length at most doubles, `∫ h² ds ≤ 2 log 2` and the profile at the right endpoint is at most
`2^q` times the profile at every earlier time. -/
lemma doubling_interval (η sa u s : ℝ) (_hη : 0 ≤ η) (hsu : sa ≤ u) (hus : u ≤ s) (hs : 0 < 1 - s + η)
    (hd : heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η) :
    IntervalIntegrable (fun t => heightLength (1 - t) η ^ 2) volume sa s ∧
    ∫ t in sa..s, heightLength (1 - t) η ^ 2 ≤ 2 * Real.log 2 ∧
    ∀ (Cpr q : ℝ), 1 ≤ Cpr → 1 ≤ q → ∀ x y : Fin 3 → ℤ,
      M6.sqProfile Cpr q (heightLength (1 - s) η) x y ≤ 2 ^ q * M6.sqProfile Cpr q (heightLength (1 - u) η) x y := by
  have hsas : sa ≤ s := hsu.trans hus
  have hpos : ∀ t, t ≤ s → 0 < 1 - t + η := fun t ht => by linarith
  have hsq : ∀ t, t ≤ s → heightLength (1 - t) η ^ 2 = (1 + η - t)⁻¹ := fun t ht => by
    rw [heightLength, ← Real.rpow_mul_natCast (hpos t ht).le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hEq : Set.EqOn (fun t => (1 + η - t)⁻¹) (fun t => heightLength (1 - t) η ^ 2) (Set.uIcc sa s) := fun t ht => by
    rw [Set.uIcc_of_le hsas] at ht
    exact (hsq t ht.2).symm
  have hcont : ContinuousOn (fun t : ℝ => (1 + η - t)⁻¹) (Set.uIcc sa s) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    rw [Set.uIcc_of_le hsas] at ht
    have := hpos t ht.2
    exact ne_of_gt (by linarith)
  refine ⟨(hcont.congr hEq.symm).intervalIntegrable, ?_, fun Cpr q hC hq x y => ?_⟩
  · have hb : 0 < 1 + η - s := by linarith
    have ha : 0 < 1 + η - sa := by linarith
    have h4 : 1 + η - sa ≤ 4 * (1 + η - s) := by
      have h0 : 0 ≤ heightLength (1 - s) η := Real.rpow_nonneg (hpos s le_rfl).le _
      have h1 := pow_le_pow_left₀ h0 hd 2
      rw [mul_pow, hsq s le_rfl, hsq sa hsas] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos ha hb).le
      have e1 : (1 + η - sa) * (1 + η - s) * (1 + η - s)⁻¹ = 1 + η - sa := by field_simp
      have e2 : (1 + η - sa) * (1 + η - s) * (2 ^ 2 * (1 + η - sa)⁻¹) = 4 * (1 + η - s) := by
        field_simp
        ring
      rwa [e1, e2] at h2
    rw [← intervalIntegral.integral_congr hEq, intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹),
      integral_inv_of_pos hb ha]
    have h5 : (1 + η - sa) / (1 + η - s) ≤ 4 := (div_le_iff₀ hb).mpr h4
    refine (Real.log_le_log (div_pos ha hb) h5).trans_eq ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  · have hu := hpos u hus
    have hmono : ∀ t t' : ℝ, t ≤ t' → t' ≤ s → heightLength (1 - t) η ≤ heightLength (1 - t') η := fun t t' h1 h2 => by
      refine Real.rpow_le_rpow_of_nonpos (hpos t' h2) (by linarith) (by norm_num)
    have h1 : 0 < heightLength (1 - u) η := Real.rpow_pos_of_pos hu _
    have h2 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hs _
    have h3 : heightLength (1 - s) η ≤ 2 * heightLength (1 - u) η :=
      hd.trans (mul_le_mul_of_nonneg_left (hmono sa u hsu hus) zero_le_two)
    have hC0 : 0 < Cpr := by linarith
    have hq0 : 0 < q := by linarith
    unfold M6.sqProfile
    set r : ℝ := (supDist x y : ℝ)
    have hr : 0 ≤ r := Nat.cast_nonneg _
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
    set a : ℝ := r / (Cpr * q * heightLength (1 - u) η) with haa
    set a' : ℝ := r / (Cpr * q * heightLength (1 - s) η) with haa'
    have ha0 : 0 ≤ a := by positivity
    have ha'0 : 0 ≤ a' := by positivity
    have h4 : a ≤ 2 * a' := by
      have e : 2 * a' = r / (Cpr * q * (heightLength (1 - s) η / 2)) := by
        rw [haa']
        field_simp
      rw [e, haa]
      refine div_le_div_of_nonneg_left hr (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h5 : (1 + a) / 2 ≤ 1 + a' := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)).trans_eq ?_
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

end QD.M6TraceClaim
