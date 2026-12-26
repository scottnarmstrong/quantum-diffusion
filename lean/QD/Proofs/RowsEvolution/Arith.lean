module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponents of Steps 2-3 (proof of Lemma 18.5)

With `X = h^{10⁻⁸}`, `q = h^{1/4}` (`R ≤ X`, `h_d ≤ KXh`, `τh² ≤ 1`), the constants of `local_data`
(`a = √(R²/δ)`, `g = δ⁻¹`, `δ = (9/10)R⁻¹h⁻²`, `B = R h_d^{1/2}`, `w = C'R^{200}(B/h)h³`) give
`a ≤ 2X²q⁴`, `g ≤ 2Xq⁸`, `B ≤ KX²q²`, `w ≤ C'KX^{202}q^{10}`; the drift bound is at most a constant times
`X^{204}q^{14} ≤ h^{3.7}` (`drift_arith`) and the noise bound (`θ = q^{-2}`) a constant times `X⁸q^{11} ≤ h^{2.8}`
(`noise_arith`).
-/

@[expose] public section

namespace QD.RowsEvolution

section Arith

variable {R h hd τ X q K : ℝ} (hR1 : 1 ≤ R) (hRX : R ≤ X) (hq1 : 1 ≤ q) (hh : h = q ^ 4)
  (hdK : hd ≤ K * X * h) (hK : 1 ≤ K)
include hR1 hRX hq1 hh

lemma arith_a : √(R ^ 2 / (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)) ≤ 2 * X ^ 2 * q ^ 4 := by
  have hX := hR1.trans hRX
  have hR0 : 0 < R := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hδ : R ^ 2 / (9 / 10 * R⁻¹ * (h ^ 2)⁻¹) = 10 / 9 * R ^ 3 * h ^ 2 := by field_simp
  rw [Real.sqrt_le_left (by positivity), hδ, hh]
  have h3 : R ^ 3 ≤ X ^ 4 := (pow_le_pow_left₀ hR0.le hRX 3).trans (pow_le_pow_right₀ hX (by norm_num))
  have e : (2 * X ^ 2 * q ^ 4) ^ 2 = 4 * X ^ 4 * (q ^ 4) ^ 2 := by ring
  rw [e]
  have hq : 0 ≤ (q ^ 4) ^ 2 := by positivity
  nlinarith

lemma arith_g : (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹ ≤ 2 * X * q ^ 8 := by
  have hR0 : 0 < R := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hδ : (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹ = 10 / 9 * R * h ^ 2 := by field_simp
  rw [hδ, hh]
  have e : (q ^ 4) ^ 2 = q ^ 8 := by ring
  rw [e]
  have : 0 ≤ q ^ 8 := by positivity
  nlinarith

include hdK hK

lemma arith_B : R * √hd ≤ K * X ^ 2 * q ^ 2 := by
  have hX := hR1.trans hRX
  have hKX : 1 ≤ K * X := one_le_mul_of_one_le_of_one_le hK hX
  have hs : √hd ≤ K * X * q ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hdK.trans ?_
    rw [hh]
    have e : (K * X * q ^ 2) ^ 2 = (K * X) * (K * X * q ^ 4) := by ring
    rw [e]
    have : 0 ≤ K * X * q ^ 4 := by positivity
    nlinarith
  calc R * √hd ≤ X * (K * X * q ^ 2) := mul_le_mul hRX hs (Real.sqrt_nonneg _) (by linarith)
    _ = K * X ^ 2 * q ^ 2 := by ring

lemma arith_w {C' : ℝ} (hC' : 0 ≤ C') :
    C' * R ^ 200 * (R * √hd / h) * h ^ 3 ≤ C' * K * X ^ 202 * q ^ 10 := by
  have hR0 : 0 < R := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hB := arith_B hR1 hRX hq1 hh hdK hK
  have e : C' * R ^ 200 * (R * √hd / h) * h ^ 3 = C' * R ^ 200 * (R * √hd) * h ^ 2 := by
    field_simp
  rw [e]
  have h200 : R ^ 200 ≤ X ^ 200 := pow_le_pow_left₀ hR0.le hRX 200
  calc C' * R ^ 200 * (R * √hd) * h ^ 2 ≤ C' * X ^ 200 * (K * X ^ 2 * q ^ 2) * h ^ 2 := by gcongr
    _ = C' * K * X ^ 202 * q ^ 10 := by rw [hh]; ring

/-- **The drift exponent**: the bound of `sum_norm_rowDrift_le_of` is at most `C X^{204} q^{14}`. -/
lemma drift_arith {C' Kb : ℝ} {M : ℕ} (hC' : 0 ≤ C') (hKb : 0 ≤ Kb) (hM : 1 ≤ M) (hτ0 : 0 ≤ τ) (hτ : τ * h ^ 2 ≤ 1) :
    let a := √(R ^ 2 / (9 / 10 * R⁻¹ * (h ^ 2)⁻¹))
    let g := (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹
    let B := R * √hd
    let w := C' * R ^ 200 * (R * √hd / h) * h ^ 3
    2 * (w * a) + 2 * (√(g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2) * √(Kb * a ^ 2 * a ^ 2)) +
        g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2 ≤
      (4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2) * X ^ 204 * q ^ 14 := by
  intro a g B w
  have hX := hR1.trans hRX
  have hR0 : 0 < R := by linarith
  have ha := arith_a hR1 hRX hq1 hh
  have hg := arith_g hR1 hRX hq1 hh
  have hB := arith_B hR1 hRX hq1 hh hdK hK
  have hw := arith_w hR1 hRX hq1 hh hdK hK hC'
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hKr : Kb * (M : ℝ)⁻¹ ≤ Kb := by
    have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
    nlinarith
  have hKr0 : 0 ≤ Kb * (M : ℝ)⁻¹ := mul_nonneg hKb (inv_nonneg.2 (Nat.cast_nonneg _))
  have hτq : τ * q ^ 8 ≤ 1 := by
    have e : q ^ 8 = h ^ 2 := by rw [hh]; ring
    rwa [e]
  -- `F = g²τ²K_rB² ≤ 4K_bK²X⁶q⁴`
  have hF : g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) ≤ 4 * Kb * K ^ 2 * X ^ 6 * q ^ 4 := by
    have h1 : g ^ 2 * τ ^ 2 ≤ 4 * X ^ 2 := by
      have : g * τ ≤ 2 * X := by
        calc g * τ ≤ 2 * X * q ^ 8 * τ := mul_le_mul_of_nonneg_right hg hτ0
          _ = 2 * X * (τ * q ^ 8) := by ring
          _ ≤ 2 * X * 1 := by gcongr
          _ = 2 * X := by ring
      have h0 : 0 ≤ g * τ := mul_nonneg hg0 hτ0
      nlinarith
    have h2 : Kb * (M : ℝ)⁻¹ * B ^ 2 ≤ Kb * (K * X ^ 2 * q ^ 2) ^ 2 := by gcongr
    calc g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) = (g ^ 2 * τ ^ 2) * (Kb * (M : ℝ)⁻¹ * B ^ 2) := by ring
      _ ≤ (4 * X ^ 2) * (Kb * (K * X ^ 2 * q ^ 2) ^ 2) := by
          gcongr
      _ = 4 * Kb * K ^ 2 * X ^ 6 * q ^ 4 := by ring
  have ha2 : a ^ 2 ≤ (2 * X ^ 2 * q ^ 4) ^ 2 := by gcongr
  have hFa : g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2 ≤ (4 * √Kb * K * X ^ 5 * q ^ 6) ^ 2 := by
    calc _ ≤ 4 * Kb * K ^ 2 * X ^ 6 * q ^ 4 * (2 * X ^ 2 * q ^ 4) ^ 2 := by
          gcongr
      _ = (4 * √Kb * K * X ^ 5 * q ^ 6) ^ 2 := by
          rw [show (4 * √Kb * K * X ^ 5 * q ^ 6) ^ 2 = 16 * (√Kb) ^ 2 * K ^ 2 * X ^ 10 * q ^ 12 by ring,
            Real.sq_sqrt hKb]
          ring
  have hBa : Kb * a ^ 2 * a ^ 2 ≤ (4 * √Kb * X ^ 4 * q ^ 8) ^ 2 := by
    calc _ ≤ Kb * (2 * X ^ 2 * q ^ 4) ^ 2 * (2 * X ^ 2 * q ^ 4) ^ 2 := by gcongr
      _ = (4 * √Kb * X ^ 4 * q ^ 8) ^ 2 := by
          rw [show (4 * √Kb * X ^ 4 * q ^ 8) ^ 2 = 16 * (√Kb) ^ 2 * X ^ 8 * q ^ 16 by ring, Real.sq_sqrt hKb]
          ring
  have s1 : √(g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2) ≤ 4 * √Kb * K * X ^ 5 * q ^ 6 :=
    Real.sqrt_le_left (by positivity) |>.2 hFa
  have s2 : √(Kb * a ^ 2 * a ^ 2) ≤ 4 * √Kb * X ^ 4 * q ^ 8 := Real.sqrt_le_left (by positivity) |>.2 hBa
  have t1 : 2 * (w * a) ≤ 4 * C' * K * X ^ 204 * q ^ 14 := by
    calc 2 * (w * a) ≤ 2 * ((C' * K * X ^ 202 * q ^ 10) * (2 * X ^ 2 * q ^ 4)) := by gcongr
      _ = 4 * C' * K * X ^ 204 * q ^ 14 := by ring
  have t2 : 2 * (√(g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2) * √(Kb * a ^ 2 * a ^ 2)) ≤
      32 * Kb * K * X ^ 204 * q ^ 14 := by
    calc _ ≤ 2 * ((4 * √Kb * K * X ^ 5 * q ^ 6) * (4 * √Kb * X ^ 4 * q ^ 8)) := by gcongr
      _ = 32 * (√Kb) ^ 2 * K * X ^ 9 * q ^ 14 := by ring
      _ ≤ 32 * Kb * K * X ^ 204 * q ^ 14 := by
          rw [Real.sq_sqrt hKb]
          gcongr; norm_num
  have t3 : g ^ 2 * (τ ^ 2 * (Kb * (M : ℝ)⁻¹ * B ^ 2)) * a ^ 2 ≤ 16 * Kb * K ^ 2 * X ^ 204 * q ^ 14 := by
    refine hFa.trans ?_
    rw [show (4 * √Kb * K * X ^ 5 * q ^ 6) ^ 2 = 16 * (√Kb) ^ 2 * K ^ 2 * X ^ 10 * q ^ 12 by ring,
      Real.sq_sqrt hKb]
    gcongr <;> norm_num
  linarith

/-- **The noise exponent**: the bound of `sum_norm_rowNoise_pair_sq_le` at `θ = q^{-2}` is at most `C X⁸ q^{11}`. -/
lemma noise_arith {Kn : ℝ} {M : ℕ} (hKn : 0 ≤ Kn) (hM : 1 ≤ M) :
    let a := √(R ^ 2 / (9 / 10 * R⁻¹ * (h ^ 2)⁻¹))
    let g := (9 / 10 * R⁻¹ * (h ^ 2)⁻¹)⁻¹
    let B := R * √hd
    4 * (Kn / M * B * B * (g * √((q ^ 2)⁻¹) + a * B / √((q ^ 2)⁻¹))) ≤ 16 * Kn * K ^ 3 * X ^ 8 * q ^ 11 := by
  intro a g B
  have hX := hR1.trans hRX
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have ha := arith_a hR1 hRX hq1 hh
  have hg := arith_g hR1 hRX hq1 hh
  have hB := arith_B hR1 hRX hq1 hh hdK hK
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hsq : √((q ^ 2)⁻¹) = q⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hq0.le]
  rw [hsq, div_inv_eq_mul]
  have hKn' : Kn / M ≤ Kn := div_le_self hKn (by exact_mod_cast hM)
  have hKn0 : 0 ≤ Kn / M := div_nonneg hKn (Nat.cast_nonneg _)
  have h1 : g * q⁻¹ + a * B * q ≤ 4 * K * X ^ 4 * q ^ 7 := by
    have e1 : g * q⁻¹ ≤ 2 * X * q ^ 7 := by
      calc g * q⁻¹ ≤ 2 * X * q ^ 8 * q⁻¹ := by gcongr
        _ = 2 * X * q ^ 7 := by field_simp
    have e2 : a * B * q ≤ 2 * K * X ^ 4 * q ^ 7 := by
      calc a * B * q ≤ (2 * X ^ 2 * q ^ 4) * (K * X ^ 2 * q ^ 2) * q := by gcongr
        _ = 2 * K * X ^ 4 * q ^ 7 := by ring
    have e3 : 2 * X * q ^ 7 ≤ 2 * K * X ^ 4 * q ^ 7 := by
      have : X ≤ K * X ^ 4 := by
        calc X = 1 * X ^ 1 := by ring
          _ ≤ K * X ^ 4 := by gcongr; norm_num
      have : 0 ≤ q ^ 7 := by positivity
      nlinarith
    linarith
  calc 4 * (Kn / M * B * B * (g * q⁻¹ + a * B * q)) ≤ 4 * (Kn * (K * X ^ 2 * q ^ 2) * (K * X ^ 2 * q ^ 2) *
        (4 * K * X ^ 4 * q ^ 7)) := by
        have : 0 ≤ g * q⁻¹ + a * B * q := by positivity
        gcongr
    _ = 16 * Kn * K ^ 3 * X ^ 8 * q ^ 11 := by ring

end Arith

/-- The powers: `X^{204}q^{14} ≤ h^{3.7}` and `X⁸q^{11} ≤ h^{2.8}` for `X = h^{10⁻⁸}`, `q = h^{1/4}`, `h ≥ 1`. -/
lemma powers_le {h : ℝ} (hh : 1 ≤ h) :
    (h ^ (1 / 10 ^ 8 : ℝ)) ^ 204 * (h ^ (1 / 4 : ℝ)) ^ 14 ≤ h ^ (3.7 : ℝ) ∧
      (h ^ (1 / 10 ^ 8 : ℝ)) ^ 8 * (h ^ (1 / 4 : ℝ)) ^ 11 ≤ h ^ (2.8 : ℝ) := by
  have h0 : 0 ≤ h := by linarith
  have hp : 0 < h := by linarith
  simp only [← Real.rpow_mul_natCast h0, ← Real.rpow_add hp]
  constructor <;> refine Real.rpow_le_rpow_of_exponent_le hh ?_ <;> norm_num

/-- `q = h^{1/4}` satisfies `q⁴ = h`. -/
lemma rpow_quarter_pow_four {h : ℝ} (hh : 0 ≤ h) : (h ^ (1 / 4 : ℝ)) ^ 4 = h := by
  rw [← Real.rpow_mul_natCast hh]; norm_num

end QD.RowsEvolution
