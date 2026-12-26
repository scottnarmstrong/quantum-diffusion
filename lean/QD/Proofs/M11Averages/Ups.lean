module

public import QD.Lib.M11CorrectorFields.Contract
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 16.10: the bound `Υ_R ≤ R²/3` on `[0, 12]` (§16.6)

"Using also Taylor's formula when `R√λ ≤ 1`, we obtain `0 ≤ 1 - Φ_R(λ) ≤ C min{1, R²λ}`", which gives `Υ_R ≤ CR²` and, by the
bound on `√λ Υ_R(λ)`, (16.24). With `s = √(λ/12) = sin θ` and `x = sin(Rθ)/(R sin θ)`: `sin y ≥ y - y³/6` and
`R sin θ ≤ Rθ` give `1 - x ≤ (Rθ)²/3`, Jordan's inequality `θ ≤ πs/2` gives `θ² ≤ 10λ/48`, and `1 - x⁴ ≤ 4(1 - x)`.
-/

@[expose] public section

open Polynomial Real

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields

/-- `1 - x⁴ ≤ 4(1 - x)`. -/
lemma one_sub_pow_four_le (x : ℝ) : 1 - x ^ 4 ≤ 4 * (1 - x) := by
  nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), mul_nonneg (sq_nonneg (x - 1)) (sq_nonneg (x + 1))]

/-- `1 - sin(Rθ)/(R sin θ) ≤ (Rθ)²/3` when the quotient is at least `-1`. -/
lemma one_sub_quot_le {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hx : -1 ≤ sin (R * θ) / (R * sin θ))
    (hs : 0 < sin θ) : 1 - sin (R * θ) / (R * sin θ) ≤ (R * θ) ^ 2 / 3 := by
  set y := R * θ with hy
  have hy0 : 0 < y := mul_pos hR hθ
  have hRs : 0 < R * sin θ := mul_pos hR hs
  have hRsy : R * sin θ ≤ y := mul_le_mul_of_nonneg_left (sin_le hθ.le) hR.le
  rcases le_or_gt (y ^ 2) 6 with h6 | h6
  · have hsin := sin_ge_sub_cube hy0.le
    have hnum : 0 ≤ y - y ^ 3 / 6 := by nlinarith
    have h1 : (y - y ^ 3 / 6) / y ≤ sin y / (R * sin θ) := by
      calc (y - y ^ 3 / 6) / y ≤ (y - y ^ 3 / 6) / (R * sin θ) := div_le_div_of_nonneg_left hnum hRs hRsy
        _ ≤ sin y / (R * sin θ) := div_le_div_of_nonneg_right hsin hRs.le
    have e : (y - y ^ 3 / 6) / y = 1 - y ^ 2 / 6 := by field_simp
    rw [e] at h1
    nlinarith
  · linarith

/-- **`1 - Φ_R(λ) ≤ R²λ/3`** on `(0, 12]`. -/
lemma one_sub_phiR_le {R : ℕ} (hR : 2 ≤ R) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 12) :
    1 - phiR R t ≤ (R : ℝ) ^ 2 * t / 3 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (by omega)
  set s : ℝ := √(t / 12) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]
    linarith
  set θ := arcsin s with hθ
  have hsinθ : sin θ = s := sin_arcsin (by linarith) hs1
  have hθ0 : 0 < θ := arcsin_pos.2 hs0
  have hθπ : θ ≤ π / 2 := arcsin_le_pi_div_two s
  have hphi : phiR R t = (sin (R * θ) / (R * s)) ^ 4 := by
    rw [phiR, ite_eq_right_iff.2 (fun h => absurd h ht0.ne')]
  have hle1 := (phiR_bounds hR ht0.le ht).2.1
  rw [hphi] at hle1
  set x := sin (R * θ) / (R * s) with hx
  have hxa : |x| ≤ 1 := by
    have h4 : |x| ^ 4 ≤ 1 := by rw [pow_abs, abs_of_nonneg (by positivity)]; exact hle1
    exact (pow_le_one_iff_of_nonneg (abs_nonneg x) (by norm_num)).1 h4
  have hx1 : 1 - x ≤ ((R : ℝ) * θ) ^ 2 / 3 := by
    have h := one_sub_quot_le hR0 hθ0 (by rw [hsinθ]; exact (abs_le.1 hxa).1) (by rw [hsinθ]; exact hs0)
    rw [hsinθ] at h
    exact h
  -- Jordan's inequality
  have hJ : 2 / π * θ ≤ s := hsinθ ▸ mul_le_sin hθ0.le hθπ
  have hθs : θ ≤ π / 2 * s := by
    have hπ := pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at hJ
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hss : s ^ 2 = t / 12 := Real.sq_sqrt (by positivity)
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hθ2 : θ ^ 2 ≤ 10 * t / 48 := by
    have h1 : θ ^ 2 ≤ (π / 2 * s) ^ 2 := pow_le_pow_left₀ hθ0.le hθs 2
    have e : (π / 2 * s) ^ 2 = π ^ 2 * s ^ 2 / 4 := by ring
    rw [e, hss] at h1
    nlinarith
  have h4 := one_sub_pow_four_le x
  have hRθ : ((R : ℝ) * θ) ^ 2 / 3 ≤ (R : ℝ) ^ 2 * (10 * t / 48) / 3 := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2 (sq_nonneg _)) (by norm_num)
  nlinarith

/-- **`0 ≤ Υ_R ≤ R²/3` on `[0, 12]`.** -/
lemma upsilon_le {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) :
    (upsilonRPoly R).eval t ≤ (R : ℝ) ^ 2 / 3 := by
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 12 → (upsilonRPoly R).eval s ≤ (R : ℝ) ^ 2 / 3 := fun s hs hs12 => by
    have h := congrArg (eval s) (upsilon_mul_X h0R)
    rw [eval_mul, eval_X, eval_sub, eval_one, hpoly s hs.le hs12] at h
    have h2 := one_sub_phiR_le hR hs hs12
    rw [← h] at h2
    have e : (R : ℝ) ^ 2 * s / 3 = (R : ℝ) ^ 2 / 3 * s := by ring
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 hs
  rcases ht0.eq_or_lt with rfl | htp
  · have hlim : Filter.Tendsto (fun s => (upsilonRPoly R).eval s) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((upsilonRPoly R).eval 0)) :=
      ((upsilonRPoly R).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 12)] with s hs
    exact hpos s hs.1 hs.2.le
  · exact hpos t htp ht

end QD.M11Averages
