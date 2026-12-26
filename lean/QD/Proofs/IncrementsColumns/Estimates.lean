module

public import QD.Defs.M1.Lattice
public import QD.Defs.M6.Profiles
public import QD.Defs.Model.Lattice
public import QD.Defs.Setting.Inputs
public import QD.Lib.Shells
public import QD.Lib.SampleSum
public import QD.Lib.SqProfileSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# Lemma 20.3: the elementary estimates

The weighted sum of the squared profile, and the smallness of the error of (15.1) and of the
exponential failure probabilities against powers of the side.
-/

@[expose] public section

namespace QD.IncrementsColumns

/-- A power times a decaying exponential is bounded. -/
lemma pow_mul_exp_neg_le {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (m : ℕ) :
    y ^ m * Real.exp (-(a * y)) ≤ m.factorial / a ^ m := by
  have h := Real.pow_div_factorial_le_exp (x := a * y) (mul_nonneg ha.le hy) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, mul_comm (Real.exp (a * y))⁻¹, ← mul_assoc,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (y ^ m)]
  exact h.trans_eq (mul_comm _ _)

/-- **The error of (15.1) on the cube of radius `K`**, for a resolvent height `η ≥ (8K)^{-1/3}`, is smaller than every fixed
inverse power of `K`. -/
lemma cut_error_sq_le {C c CD : ℝ} (hC : 0 < C) (hc : 0 < c) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ K n η b : ℝ, 1 ≤ K → 1 ≤ n → n ≤ 8 * K → 0 < η → (η ^ 3)⁻¹ ≤ 8 * K → 0 ≤ b →
      b ≤ |CD| * (1 + √(Real.log n)) →
      (C * n ^ 4 * b * η ^ (-2 : ℤ) * Real.exp (-(c * K * η / b))) ^ 2 ≤ B / K ^ p := by
  obtain ⟨β, hβ⟩ : ∃ t : ℝ, t = 4 * |CD| + 1 := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ by positivity
  obtain ⟨a, ha⟩ : ∃ t : ℝ, t = c / (2 * β) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ div_pos hc (by positivity)
  obtain ⟨D, hD⟩ : ∃ t : ℝ, t = (C * 8 ^ 4 * β * 4) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ sq_nonneg _
  refine ⟨D * ((2 * p + 20).factorial / (2 * a) ^ (2 * p + 20)), mul_nonneg hD0 (by positivity),
    fun K n η b hK hn hnK hη hηK hb hbb => ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = K ^ ((6 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  have ht6 : t ^ 6 = K := ht ▸ Real.rpow_inv_natCast_pow hK0.le (by norm_num)
  have ht1 : 1 ≤ t := ht ▸ Real.one_le_rpow hK (by positivity)
  have ht0 : 0 < t := one_pos.trans_le ht1
  rcases hb.eq_or_lt with h0 | hb0
  · rw [← h0, mul_zero, zero_mul, zero_mul, zero_pow two_ne_zero]
    exact div_nonneg (mul_nonneg hD0 (by positivity)) (pow_nonneg hK0.le _)
  have hbt : b ≤ β * t := by
    have h8 : (8 * K) ^ ((3 : ℝ)⁻¹) = 2 * t ^ 2 := by
      have e : 8 * K = (2 * t ^ 2) ^ 3 := by
        rw [← ht6]
        ring
      rw [e]
      exact_mod_cast Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 2 * t ^ 2) (by norm_num : (3 : ℕ) ≠ 0)
    have hlog : Real.log n ≤ (3 * t) ^ 2 := by
      have h := Real.log_le_rpow_div (zero_le_one.trans (hn.trans hnK)) (show (0 : ℝ) < 3⁻¹ by norm_num)
      rw [h8, div_inv_eq_mul] at h
      refine (Real.log_le_log (one_pos.trans_le hn) hnK).trans (h.trans ?_)
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith only [ht2]
    have hsqrt : √(Real.log n) ≤ 3 * t := (Real.sqrt_le_left (by positivity)).2 hlog
    refine hbb.trans ?_
    refine (mul_le_mul_of_nonneg_left (show 1 + √(Real.log n) ≤ 4 * t by linarith only [hsqrt, ht1])
      (abs_nonneg _)).trans ?_
    rw [hβ]
    linarith only [ht0]
  have hηt : η⁻¹ ≤ 2 * t ^ 2 := by
    have h : η⁻¹ ^ 3 ≤ (2 * t ^ 2) ^ 3 := by
      rw [inv_pow]
      refine hηK.trans_eq ?_
      rw [← ht6]
      ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have hη2 : η ^ (-2 : ℤ) ≤ 4 * t ^ 4 := by
    have e : η ^ (-2 : ℤ) = η⁻¹ ^ 2 := by
      rw [zpow_neg, inv_pow]
      rfl
    rw [e]
    refine (pow_le_pow_left₀ (inv_nonneg.2 hη.le) hηt 2).trans_eq ?_
    ring
  have hexp : Real.exp (-(c * K * η / b)) ≤ Real.exp (-(a * t ^ 3)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ hb0]
    have h1 : 1 ≤ 2 * t ^ 2 * η := by
      have h := mul_le_mul_of_nonneg_right hηt hη.le
      rwa [inv_mul_cancel₀ hη.ne'] at h
    have h2 : a * t ^ 3 * b ≤ a * t ^ 3 * (β * t) := mul_le_mul_of_nonneg_left hbt (by positivity)
    have h3 : a * t ^ 3 * (β * t) = c * t ^ 4 / 2 := by
      rw [ha]
      field_simp
    have h4 : c * t ^ 4 * 1 ≤ c * t ^ 4 * (2 * t ^ 2 * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : c * K * η = c * t ^ 4 * (2 * t ^ 2 * η) / 2 := by
      rw [← ht6]
      ring
    linarith only [h2, h3, h4, h5]
  have hmain : C * n ^ 4 * b * η ^ (-2 : ℤ) * Real.exp (-(c * K * η / b)) ≤
      C * (8 * t ^ 6) ^ 4 * (β * t) * (4 * t ^ 4) * Real.exp (-(a * t ^ 3)) := by
    have hn0 : 0 ≤ n := zero_le_one.trans hn
    have hz : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη.le _
    rw [ht6]
    gcongr
  have h0 : 0 ≤ C * n ^ 4 * b * η ^ (-2 : ℤ) * Real.exp (-(c * K * η / b)) := by
    have hz : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη.le _
    positivity
  refine (pow_le_pow_left₀ h0 hmain 2).trans ?_
  rw [le_div_iff₀ (pow_pos hK0 _)]
  have hy := pow_mul_exp_neg_le (show 0 < 2 * a by positivity) (pow_nonneg ht0.le 3) (2 * p + 20)
  have e : (C * (8 * t ^ 6) ^ 4 * (β * t) * (4 * t ^ 4) * Real.exp (-(a * t ^ 3))) ^ 2 * K ^ p =
      D * (t ^ (6 * p + 58) * Real.exp (-(2 * a * t ^ 3))) := by
    have e1 : Real.exp (-(2 * a * t ^ 3)) = Real.exp (-(a * t ^ 3)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [e1, hD, ← ht6]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hy) hD0
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht1 (by omega)

/-- A stretched exponential beats every power. -/
lemma rpow_mul_exp_neg_le {e : ℝ} (he : 0 < e) (m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ J : ℝ, 1 ≤ J → J ^ m * Real.exp (-(J ^ e)) ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_ge (m / e)
  refine ⟨N.factorial, Nat.cast_nonneg _, fun J hJ => ?_⟩
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hy1 : 1 ≤ J ^ e := Real.one_le_rpow hJ he.le
  have h1 : J ^ m ≤ (J ^ e) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
    refine Real.rpow_le_rpow_of_exponent_le hJ ?_
    rw [div_le_iff₀ he] at hN
    rwa [mul_comm]
  have h2 := pow_mul_exp_neg_le one_pos (zero_le_one.trans hy1) N
  rw [one_mul, one_pow, div_one] at h2
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2

/-- The square of the profile of order `q`. -/
lemma profile_sq {Cpr q h : ℝ} (hL : 0 ≤ Cpr * q * h) (x y : Fin 3 → ℤ) :
    profile Cpr q h x y ^ 2 = (1 + (supDist x y : ℝ))⁻¹ * (1 + (supDist x y : ℝ) / (Cpr * q * h)) ^ (-q) := by
  have h1 : (0 : ℝ) ≤ 1 + (supDist x y : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ 1 + (supDist x y : ℝ) / (Cpr * q * h) :=
    add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hL)
  unfold profile
  rw [mul_pow, ← Real.rpow_mul_natCast h1, ← Real.rpow_mul_natCast h2, ← Real.rpow_neg_one]
  congr 2 <;> push_cast <;> ring

/-- **The weighted sum of the squared profile** (proof of Lemma 20.3), for a profile of order
`q ≥ 2k + 4`. -/
lemma sum_weight_profile_sq_le {Cpr q h : ℝ} (hL : 1 ≤ Cpr * q * h) (k : ℕ) (hq : 2 * (k : ℝ) + 4 ≤ q)
    (T : Finset Site) (x₀ : Site) :
    ∑ x ∈ T, (1 + (supDist x x₀ : ℝ)) ^ (2 * k) * profile Cpr q h x x₀ ^ 2 ≤
      54 * (Cpr * q * h) ^ (2 * k + 2) := by
  obtain ⟨L, hLdef⟩ : ∃ t : ℝ, t = Cpr * q * h := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hLdef ▸ hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  set F : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ (2 * k) * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
  have e : ∀ x ∈ T, (1 + (supDist x x₀ : ℝ)) ^ (2 * k) * profile Cpr q h x x₀ ^ 2 = F (supDist x x₀) := by
    intro x _
    rw [profile_sq (zero_le_one.trans hL), ← hLdef]
  have hshell : ∀ j : ℕ, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * L ^ (2 * k + 3) * ((L + j) ^ 2)⁻¹ := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hLj : 0 < L + j := by linarith only [hL0, hj]
    have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) / L := le_add_of_nonneg_right (div_nonneg hj hL0.le)
    have h2 : (1 + (j : ℝ) / L) ^ (-q) ≤ L ^ (2 * k + 4) / (L + j) ^ (2 * k + 4) := by
      have e1 : L ^ (2 * k + 4) / (L + j) ^ (2 * k + 4) = (1 + (j : ℝ) / L) ^ (-((2 * k + 4 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (zero_le_one.trans h1), Real.rpow_natCast, ← div_pow, ← inv_pow]
        congr 1
        field_simp
      rw [e1]
      refine Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg ?_)
      push_cast
      linarith only [hq]
    have h3 : (1 + (j : ℝ)) ^ (2 * k + 1) ≤ (L + j) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL1]) _
    have e2 : 27 * (1 + (j : ℝ)) ^ 2 * F j = 27 * ((1 + (j : ℝ)) ^ (2 * k + 1) * (1 + (j : ℝ) / L) ^ (-q)) := by
      have h0 : (1 + (j : ℝ)) ≠ 0 := by positivity
      rw [hF]
      dsimp only
      field_simp
      ring
    have e3 : (L + j) ^ (2 * k + 1) * (L ^ (2 * k + 4) / (L + j) ^ (2 * k + 4)) =
        L ^ (2 * k + 3) * (L / (L + j)) * ((L + j) ^ 2)⁻¹ := by
      field_simp
      ring
    rw [e2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul h3 h2 (Real.rpow_nonneg (zero_le_one.trans h1) _) (by positivity)).trans ?_
    rw [e3]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_) (by positivity)
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hj) hLj.le
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le T x₀ F hF0
  rw [Finset.sum_congr rfl e, ← hLdef]
  refine hN.trans ((Finset.sum_le_sum fun j _ => hshell j).trans ?_)
  rw [← Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range N, ((L + j) ^ 2)⁻¹ ≤ 2 / L :=
    (QD.Lib.SqProfileSum.sum_inv_sq_shift_le hL1 N).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  ring

end QD.IncrementsColumns
