module

public import QD.Proofs.FContinuation.BFeedAux
public import QD.Proofs.FContinuation.Constants

/-!
# Proposition 11.5, part (b): the numerics of the per-point bound

  and ("All normalized errors are at most `h_0^{-0.2}` since
`-0.24 + 0.005 + 202·10^{-6} < -0.2`"). With `a = J^{0.0005}` and `w = J^{0.00005}`, the size of the increments of Step 1 is at
most `2C√C_d a⁴ h^{-1/4}` (`bnd_le`, (11.16)). A threshold `u = √(2wv)` with `v = Pε² + ε²` gives the
exponent `u²/(2v) = w` and `u ≤ (1 + 2w(P + 1))ε` (`thr_le`). Powers `c x^k x^{-e}` with `k + 1 ≤ e` are at most `c/x`
(`pow_mul_rpow_neg_le`), and `A h^{-0.24} ≤ h^{-0.2}/4` for large `h` (`small_of_large`).
-/

@[expose] public section

namespace QD.FContinuation

/-- `J^e ≤ J^{0.0005}` for `e ≤ 0.0005`. -/
lemma rpow_le_a {J e : ℝ} (hJ : 1 ≤ J) (he : e ≤ 0.0005) : J ^ e ≤ J ^ (0.0005 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hJ he

/-- **The size of the increments of Step 1** ((11.16)): with `a = J^{0.0005}`, at most `2C√C_d a⁴ h^{-1/4}`. -/
lemma bnd_le {C' J h ν₀ Cd : ℝ} (hC' : 0 ≤ C') (hJ : 1 ≤ J) (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ))
    (hCd : 1 ≤ Cd) (hh : 1 ≤ h) :
    M3.incrementBound C' (J ^ ν₀) (J ^ (0.00005 : ℝ))
        ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h ^ (-(1 / 2 : ℝ))) ≤
      2 * C' * √Cd * (J ^ (0.0005 : ℝ)) ^ 4 * h ^ (-(1 / 4 : ℝ)) := by
  rw [ten_rpow_neg_sixteen] at hν1
  have hJ0 : 0 ≤ J := by linarith
  set a : ℝ := J ^ (0.0005 : ℝ) with ha
  set b : ℝ := h ^ (-(1 / 4 : ℝ)) with hb
  have ha1 : 1 ≤ a := Real.one_le_rpow hJ (by norm_num)
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by linarith) _
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num)
  have hb2 : h ^ (-(1 / 2 : ℝ)) = b ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hR2000 : (J ^ ν₀) ^ 2000 ≤ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
    exact rpow_le_a hJ (by push_cast; nlinarith)
  have hR2 : (J ^ ν₀) ^ 2 ≤ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
    exact rpow_le_a hJ (by push_cast; nlinarith)
  have hw : J ^ (0.00005 : ℝ) ≤ a := rpow_le_a hJ (by norm_num)
  have hsC : 1 ≤ √Cd := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCd
  have hmax : √(max Cd (J ^ M3.baseLengthExp)) ≤ √Cd * a := by
    have hb8 : J ^ M3.baseLengthExp ≤ a := rpow_le_a hJ (by rw [M3.baseLengthExp]; norm_num)
    have h1 : max Cd (J ^ M3.baseLengthExp) ≤ (√Cd * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      refine max_le (le_mul_of_one_le_right (by linarith) (by nlinarith)) ?_
      nlinarith [Real.rpow_nonneg hJ0 M3.baseLengthExp]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hR0 : 0 ≤ (J ^ ν₀) ^ 2 := sq_nonneg _
  set υ : ℝ := (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h ^ (-(1 / 2 : ℝ)) with hυ
  have hυ0 : 0 ≤ υ := by positivity
  have hυ1 : υ ≤ √Cd * a ^ 2 * b ^ 2 := by
    rw [hυ, hb2]
    calc _ ≤ a * (√Cd * a) * b ^ 2 := by gcongr
      _ = _ := by ring
  have hυ2 : υ ≤ √Cd * a ^ 2 * b := hυ1.trans (by
    have : b ^ 2 ≤ b := by nlinarith
    have : 0 ≤ √Cd * a ^ 2 := by positivity
    nlinarith)
  have hwυ : √(J ^ (0.00005 : ℝ) * υ) ≤ √Cd * a ^ 2 * b := by
    have h1 : J ^ (0.00005 : ℝ) * υ ≤ (√Cd * a ^ 2 * b) ^ 2 := by
      have hw0 : 0 ≤ J ^ (0.00005 : ℝ) := Real.rpow_nonneg hJ0 _
      calc J ^ (0.00005 : ℝ) * υ ≤ a * (√Cd * a ^ 2 * b ^ 2) := mul_le_mul hw hυ1 hυ0 (by linarith)
        _ ≤ (√Cd * a ^ 2 * b) ^ 2 := by
          have hC2 : √Cd ≤ √Cd ^ 2 := by nlinarith
          have ha3 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
          have : 0 ≤ b ^ 2 := sq_nonneg b
          calc a * (√Cd * a ^ 2 * b ^ 2) = √Cd * a ^ 3 * b ^ 2 := by ring
            _ ≤ √Cd ^ 2 * a ^ 4 * b ^ 2 := by gcongr
            _ = _ := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  unfold M3.incrementBound
  calc C' * (J ^ ν₀) ^ 2000 * (√(J ^ (0.00005 : ℝ) * υ) + υ) ≤ C' * a * (√Cd * a ^ 2 * b + √Cd * a ^ 2 * b) := by
        gcongr
    _ = 2 * C' * √Cd * a ^ 3 * b := by ring
    _ ≤ 2 * C' * √Cd * a ^ 4 * b := by
        have : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
        have : 0 ≤ 2 * C' * √Cd := by positivity
        gcongr

/-- **The threshold of a tail**: `u = √(2wv)` with `v = Pε² + ε²` is at most `(1 + 2w(P + 1))ε`. -/
lemma thr_le {w P ε : ℝ} (hw : 0 ≤ w) (hP : 0 ≤ P) (hε : 0 ≤ ε) :
    √(2 * w * (P * ε ^ 2 + ε ^ 2)) ≤ (1 + 2 * w * (P + 1)) * ε := by
  have h1 : 2 * w * (P * ε ^ 2 + ε ^ 2) ≤ ((1 + 2 * w * (P + 1)) * ε) ^ 2 := by
    have hq : 0 ≤ 2 * w * (P + 1) := by positivity
    have : 2 * w * (P + 1) ≤ (1 + 2 * w * (P + 1)) ^ 2 := by nlinarith
    calc 2 * w * (P * ε ^ 2 + ε ^ 2) = 2 * w * (P + 1) * ε ^ 2 := by ring
      _ ≤ (1 + 2 * w * (P + 1)) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

/-- The exponent of the threshold: `u²/(2v) = w`. -/
lemma thr_sq {w v : ℝ} (hw : 0 ≤ w) (hv : 0 < v) : √(2 * w * v) ^ 2 / (2 * v) = w := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- `c x^k x^{-e} ≤ c/x` for `x ≥ 1`, `k + 1 ≤ e`. -/
lemma pow_mul_rpow_neg_le {x c e : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) {k : ℕ} (hke : (k : ℝ) + 1 ≤ e) :
    c * x ^ k * x ^ (-e) ≤ c * x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have : x ^ k * x ^ (-e) ≤ x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc c * x ^ k * x ^ (-e) = c * (x ^ k * x ^ (-e)) := by ring
    _ ≤ c * x⁻¹ := mul_le_mul_of_nonneg_left this hc

/-- **For large `h`, `A h^{-0.24} ≤ h^{-0.2}/4`.** -/
lemma small_of_large (A : ℝ) : ∃ H : ℝ, 1 ≤ H ∧ ∀ h : ℝ, H ≤ h → A * h ^ (-0.24 : ℝ) ≤ h ^ (-0.2 : ℝ) / 4 := by
  refine ⟨max 1 ((4 * |A|) ^ (1 / (0.04 : ℝ))), le_max_left _ _, fun h hh => ?_⟩
  have h1 : 1 ≤ h := (le_max_left _ _).trans hh
  have h0 : 0 < h := by linarith
  have hA : 4 * |A| ≤ h ^ (0.04 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hh) (show (0 : ℝ) ≤ 0.04 by norm_num)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num), Real.rpow_one] at this
  have e : h ^ (-0.24 : ℝ) = h ^ (-0.2 : ℝ) * (h ^ (0.04 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg h0.le, ← Real.rpow_add h0]
    norm_num
  have hp : 0 < h ^ (0.04 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hq : 0 ≤ h ^ (-0.2 : ℝ) := Real.rpow_nonneg h0.le _
  rw [e]
  have : A * (h ^ (0.04 : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith [le_abs_self A]
  nlinarith

end QD.FContinuation
