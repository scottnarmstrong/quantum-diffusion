module

public import QD.Lib.HeightLength
public import QD.Defs.M8.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Lemma 13.8, Step 3, Step 3: real facts of the localized `C°` tail

* `htilde_facts`: on an interval with `1 - s_a ≤ 4(1 - s₁)` and `η ≤ 3(1 - s_a)`: `h̃(s_a) ≤ h̃(s₁) ≤ 2h̃(s_a)`,
  `h̃(s_a) ≤ 2h(s_a)`, `h(s_a) ≤ h̃(s_a)`; `htilde_mono`: `h̃` increases.
* `geo_bound`: `4C₁h̃ + 2C_p(b' + b_𝒬)lg + 3 ≤ h̃K₁ℓ_in^{3·10⁻⁸}lg` for `b' = max(1, h̃(s₁)ℓ_in^{3·10⁻⁸})`,
  `K₁ = 4C₁ + 2C_p(2 + C_grid) + 3`.
* `ratio_facts`: `(n₁/h₀)² ≤ ℓ_in^{0.001}` and `m ≤ ℓ_in^{0.0015}` from `n₁ ≤ Y ≤ h̃K₁a`, `m ≤ (Y/(c₁h̃))³`.
* `farCoeff_sizes`: the size conditions of `farCoeff_of_stop` at `K = C_vol + 2`.
* `farSum_rpow`: `88X⁶ℓ_inℓ_in^{-(6C_vol + 2)} = 88ℓ_in^{-1}` for `X = ℓ_in^{C_vol}`; `ofReal_tail_eq`.
-/

@[expose] public section

namespace QD.M8Distances

lemma htilde_mono {t s : ℝ} (hts : t ≤ s) (hs : s < 1) : heightLength (1 - t) 0 ≤ heightLength (1 - s) 0 := by
  unfold heightLength
  rw [add_zero, add_zero]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

/-- **The heights on a localized interval.** See the module docstring. -/
lemma htilde_facts {sa s₁ η : ℝ} (h1 : sa ≤ s₁) (hs : s₁ < 1) (h4 : 1 - sa ≤ 4 * (1 - s₁)) (hη : 0 < η)
    (h3 : η ≤ 3 * (1 - sa)) :
    heightLength (1 - sa) 0 ≤ heightLength (1 - s₁) 0 ∧ heightLength (1 - s₁) 0 ≤ 2 * heightLength (1 - sa) 0 ∧
      heightLength (1 - sa) 0 ≤ 2 * heightLength (1 - sa) η ∧ heightLength (1 - sa) η ≤ heightLength (1 - sa) 0 := by
  have ha : 0 < 1 - sa + 0 := by linarith
  have hb : 0 < 1 - s₁ + 0 := by linarith
  have hc : 0 < 1 - sa + η := by linarith
  have pa : 0 ≤ heightLength (1 - sa) 0 := Real.rpow_nonneg ha.le _
  have pb : 0 ≤ heightLength (1 - s₁) 0 := Real.rpow_nonneg hb.le _
  have pc : 0 ≤ heightLength (1 - sa) η := Real.rpow_nonneg hc.le _
  have sa2 := QD.Lib.HeightLength.heightLength_sq ha
  have sb2 := QD.Lib.HeightLength.heightLength_sq hb
  have sc2 := QD.Lib.HeightLength.heightLength_sq hc
  refine ⟨htilde_mono h1 hs, ?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ pb (mul_nonneg zero_le_two pa) two_ne_zero).1 ?_
    rw [mul_pow, sa2, sb2]
    have : (1 - sa + 0)⁻¹ * 4 ≥ (1 - s₁ + 0)⁻¹ := by
      rw [ge_iff_le, inv_le_comm₀ hb (by positivity), mul_inv, inv_inv]
      linarith
    linarith
  · refine (pow_le_pow_iff_left₀ pa (mul_nonneg zero_le_two pc) two_ne_zero).1 ?_
    rw [mul_pow, sa2, sc2]
    have : (1 - sa + η)⁻¹ * 4 ≥ (1 - sa + 0)⁻¹ := by
      rw [ge_iff_le, inv_le_comm₀ ha (by positivity), mul_inv, inv_inv]
      linarith
    linarith
  · unfold heightLength
    exact Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)

/-- **The side of the groups.** See the module docstring. -/
lemma geo_bound {C₁ Cp Cg hT hT₁ ℓin lg gd : ℝ} (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hT1 : 1 ≤ hT)
    (hℓ : 1 ≤ ℓin) (hlg : 1 ≤ lg) (hT₁2 : hT₁ ≤ 2 * hT) (hgd : gd ≤ Cg * hT) :
    4 * (C₁ * hT) + 2 * (Cp * (max 1 (hT₁ * ℓin ^ (3 / 10 ^ 8 : ℝ)) + gd) * lg) + 3 ≤
      hT * ((4 * C₁ + 2 * Cp * (2 + Cg) + 3) * ℓin ^ (3 / 10 ^ 8 : ℝ) * lg) := by
  set a := ℓin ^ (3 / 10 ^ 8 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hℓ (by norm_num)
  have hb : max 1 (hT₁ * a) ≤ 2 * hT * a := max_le (by nlinarith) (by nlinarith)
  have hal : 1 ≤ a * lg := by nlinarith
  have h1 : max 1 (hT₁ * a) + gd ≤ (2 + Cg) * hT * a := by
    have : Cg * hT ≤ Cg * hT * a := le_mul_of_one_le_right (by positivity) ha
    linarith
  have h2 : Cp * (max 1 (hT₁ * a) + gd) * lg ≤ Cp * ((2 + Cg) * hT * a) * lg := by gcongr
  have h3 : 4 * (C₁ * hT) + 3 ≤ (4 * C₁ + 3) * hT * (a * lg) := by
    have hTu : hT ≤ hT * (a * lg) := le_mul_of_one_le_right (by linarith) hal
    have : (4 * C₁ + 3) * hT ≤ (4 * C₁ + 3) * (hT * (a * lg)) := mul_le_mul_of_nonneg_left hTu (by linarith)
    nlinarith
  calc 4 * (C₁ * hT) + 2 * (Cp * (max 1 (hT₁ * a) + gd) * lg) + 3
      ≤ (4 * C₁ + 3) * hT * (a * lg) + 2 * (Cp * ((2 + Cg) * hT * a) * lg) := by linarith
    _ = hT * ((4 * C₁ + 2 * Cp * (2 + Cg) + 3) * a * lg) := by ring

/-- **The ratio and the overlap.** See the module docstring. -/
lemma ratio_facts {n₁ Y hT h₀ K₁ a c₁ ℓin : ℝ} {m : ℕ} (hn₁0 : 0 ≤ n₁) (hn₁ : n₁ ≤ Y) (hY : Y ≤ hT * (K₁ * a))
    (hY0 : 0 ≤ Y) (hT0 : 0 < hT) (hTh : hT ≤ 2 * h₀) (hc₁ : 0 < c₁) (hm : (m : ℝ) ≤ (Y / (c₁ * hT)) ^ 3)
    (h2 : 2 * K₁ * a ≤ ℓin ^ (0.0005 : ℝ)) (hc : K₁ / c₁ * a ≤ ℓin ^ (0.0005 : ℝ)) (hℓ : 0 < ℓin) :
    (n₁ / h₀) ^ 2 ≤ ℓin ^ (0.001 : ℝ) ∧ (m : ℝ) ≤ ℓin ^ (0.0015 : ℝ) := by
  have hh₀ : 0 < h₀ := by linarith
  have e1 : ℓin ^ (0.001 : ℝ) = (ℓin ^ (0.0005 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  have e2 : ℓin ^ (0.0015 : ℝ) = (ℓin ^ (0.0005 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  have hKa : 0 ≤ K₁ * a := (mul_nonneg_iff_of_pos_left hT0).1 (hY0.trans hY)
  constructor
  · rw [e1]
    have hr : n₁ / h₀ ≤ ℓin ^ (0.0005 : ℝ) := by
      rw [div_le_iff₀ hh₀]
      calc n₁ ≤ hT * (K₁ * a) := hn₁.trans hY
        _ ≤ (2 * h₀) * (K₁ * a) := mul_le_mul_of_nonneg_right hTh hKa
        _ = h₀ * (2 * K₁ * a) := by ring
        _ ≤ h₀ * ℓin ^ (0.0005 : ℝ) := mul_le_mul_of_nonneg_left h2 hh₀.le
        _ = ℓin ^ (0.0005 : ℝ) * h₀ := mul_comm _ _
    exact pow_le_pow_left₀ (div_nonneg hn₁0 hh₀.le) hr 2
  · rw [e2]
    refine hm.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    rw [div_le_iff₀ (by positivity)]
    have e : K₁ / c₁ * a * (c₁ * hT) = hT * (K₁ * a) := by field_simp
    calc Y ≤ hT * (K₁ * a) := hY
      _ = K₁ / c₁ * a * (c₁ * hT) := e.symm
      _ ≤ ℓin ^ (0.0005 : ℝ) * (c₁ * hT) := mul_le_mul_of_nonneg_right hc (by positivity)

/-- **The sizes of `farCoeff_of_stop` at `K = C_vol + 2`.** See the module docstring. -/
lemma farCoeff_sizes {ℓin Cvol B v q X cΛ R Mr : ℝ} {qs : ℕ} (hℓ : 2 ≤ ℓin) (hCvol : 0 ≤ Cvol) (hX : X = ℓin ^ Cvol)
    (hB : 2 * B ≤ ℓin) (hv : 0 < v) (hv' : 2 + 1 / v ≤ ℓin) (hc0 : 0 ≤ cΛ) (hc : cΛ ≤ X)
    (hR : R ^ 2 ≤ ℓin) (hM : Mr ≤ X) (hqs : 10 ^ 8 * (Cvol + q) ≤ qs) :
    Mr ≤ ℓin ^ (Cvol + 2) ∧ 2 * B ≤ ℓin ^ (Cvol + 2) ∧ cΛ * R ^ 2 ≤ ℓin ^ (Cvol + 2) ∧
      2 + cΛ * R ^ 2 / v ≤ ℓin ^ (Cvol + 2) ∧ cΛ * ℓin ^ (-(1 / 10 ^ 8 : ℝ) * qs) ≤ ℓin ^ (-q) := by
  have hℓ0 : 0 < ℓin := by linarith
  have hℓ1 : 1 ≤ ℓin := by linarith
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_rpow hℓ1 hCvol
  have e : ℓin ^ (Cvol + 2) = X * ℓin * ℓin := by
    rw [Real.rpow_add hℓ0, hX, Real.rpow_two]; ring
  have hXl : X ≤ X * ℓin := le_mul_of_one_le_right (by linarith) hℓ1
  have hXll : X * ℓin ≤ X * ℓin * ℓin := le_mul_of_one_le_right (by positivity) hℓ1
  have hcR : cΛ * R ^ 2 ≤ X * ℓin := mul_le_mul hc hR (by positivity) (by linarith)
  refine ⟨by rw [e]; linarith, by rw [e]; nlinarith, by rw [e]; linarith, ?_, ?_⟩
  · rw [e]
    have h1 : cΛ * R ^ 2 / v ≤ X * ℓin / v := div_le_div_of_nonneg_right hcR hv.le
    have h2 : 2 + X * ℓin / v ≤ X * ℓin * (2 + 1 / v) := by
      have : 1 ≤ X * ℓin := by nlinarith
      rw [mul_add, mul_one_div]
      nlinarith
    nlinarith
  · calc cΛ * ℓin ^ (-(1 / 10 ^ 8 : ℝ) * qs) ≤ ℓin ^ Cvol * ℓin ^ (-(1 / 10 ^ 8 : ℝ) * qs) :=
          mul_le_mul_of_nonneg_right (hX ▸ hc) (by positivity)
      _ = ℓin ^ (Cvol + -(1 / 10 ^ 8 : ℝ) * qs) := (Real.rpow_add hℓ0 _ _).symm
      _ ≤ ℓin ^ (-q) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by nlinarith)

/-- `88X⁶ℓ_inℓ_in^{-(6C_vol + 2)} = 88ℓ_in^{-1}` for `X = ℓ_in^{C_vol}`. -/
lemma farSum_rpow {ℓin Cvol : ℝ} (hℓ : 0 < ℓin) :
    88 * (ℓin ^ Cvol) ^ 6 * ℓin * ℓin ^ (-(6 * Cvol + 2)) = 88 * ℓin ^ (-1 : ℝ) := by
  have e : (ℓin ^ Cvol) ^ 6 * ℓin * ℓin ^ (-(6 * Cvol + 2)) = ℓin ^ (-1 : ℝ) := by
    calc (ℓin ^ Cvol) ^ 6 * ℓin * ℓin ^ (-(6 * Cvol + 2))
        = ℓin ^ (Cvol * 6) * ℓin ^ (1 : ℝ) * ℓin ^ (-(6 * Cvol + 2)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
      _ = ℓin ^ (Cvol * 6 + 1 + -(6 * Cvol + 2)) := by rw [Real.rpow_add hℓ, Real.rpow_add hℓ]
      _ = ℓin ^ (-1 : ℝ) := by ring_nf
  rw [mul_assoc, mul_assoc, ← mul_assoc ((ℓin ^ Cvol) ^ 6), e]

/-- The bound of `circLoc_tail` as one real number. -/
lemma ofReal_tail_eq {N k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (N : ENNReal) * (ENNReal.ofReal x + 2 * (k : ENNReal) * ENNReal.ofReal y) =
      ENNReal.ofReal (N * (x + 2 * k * y)) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_add hx (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  norm_num

lemma le_of_sq_le_of_one_le {M X : ℝ} (hM : 1 ≤ M) (h : M ^ 2 ≤ X) : M ≤ X := by nlinarith

lemma dir_le_sq {dir cΛ M X : ℝ} (hd : dir ≤ 9 * cΛ * M ^ 2) (hc0 : 0 ≤ cΛ) (hc : cΛ ≤ X) (hM : M ^ 2 ≤ X) :
    dir ≤ 9 * X ^ 2 := by nlinarith [sq_nonneg M]

lemma one_add_sq_le {n X : ℝ} (hn : 1 ≤ n) (h : n ^ 3 ≤ X) : 1 + n ^ 2 ≤ 2 * X := by nlinarith

lemma mul_le_half {B ε : ℝ} (hB : 0 ≤ B) (h : ε ≤ 1 / (2 * B + 1)) : B * ε ≤ 1 / 2 := by
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

lemma tail_factor_le {s n εf : ℝ} (hs0 : 0 ≤ s) (hεf : 0 ≤ εf) :
    (1 + (1 - s) * n ^ 2) * εf ≤ (1 + n ^ 2) * εf ∧ εf ≤ (1 + n ^ 2) * εf := by
  constructor <;> nlinarith [sq_nonneg n, mul_nonneg hεf (sq_nonneg n), mul_nonneg (mul_nonneg hs0 hεf) (sq_nonneg n)]

lemma rat_le {sa t s₁ η : ℝ} (ht : sa < t) (h4 : 1 - sa ≤ 4 * (1 - s₁)) (hη : 0 < η) :
    1 - t + η ≤ 4 * (1 - s₁ + η) := by linarith

end QD.M8Distances
