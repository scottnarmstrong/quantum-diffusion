module

public import QD.Proofs.M8Square.Drift
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 13.10, Step 3: the jump of `b + C_f Q_f` from (13.29)

proof of Lemma 13.10 ("Expanding the squares in (13.29) bounds the expected absolute jump of `b + C_f Q_f`"),
pathwise: from `|Δ√b| ≤ a` and `‖Δq_i‖₂ ≤ c h` (`i = 1, 2`, at the same time and hence the same `h`),
`|Δ(b + C Q_f)| ≤ a (2√b + a) + 2 C c (2√Q_f + c)` (`abs_sub_boxdata_le`); and `𝓑² ≤ 2ℓ_in^{24}n³ + 8ρ²(#s) ∑_{i ∈ s} b_i`
(`sq_boxB_le`, Cauchy–Schwarz over the parameters ).
-/

public section

open scoped Matrix

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|x'² - x²| ≤ d (2x + d)` for `x, x' ≥ 0` with `|x' - x| ≤ d`. -/
lemma abs_sq_sub_sq_le {x x' d : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (h : |x' - x| ≤ d) :
    |x' ^ 2 - x ^ 2| ≤ d * (2 * x + d) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have e : x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  have h1 : x' ≤ x + d := by
    have := le_abs_self (x' - x)
    linarith
  exact mul_le_mul h (by linarith) (add_nonneg hx' hx) hd

/-- `|b' - b| ≤ a (2√b + a)` from `|√b' - √b| ≤ a`. -/
lemma abs_sub_le_of_sqrt {b b' a : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (h : |√b' - √b| ≤ a) :
    |b' - b| ≤ a * (2 * √b + a) := by
  have h1 := abs_sq_sub_sq_le (Real.sqrt_nonneg b) (Real.sqrt_nonneg b') h
  rwa [Real.sq_sqrt hb, Real.sq_sqrt hb'] at h1

/-- The squared Euclidean norm changes by at most `d (2‖v‖ + d)` when `‖v' - v‖ ≤ d`. -/
lemma abs_sub_l2S_sq_le (v v' : Λ → ℂ) {d : ℝ} (h : √(∑ x, ‖v' x - v x‖ ^ 2) ≤ d) :
    |QD.Lib.Approx.l2S v' ^ 2 - QD.Lib.Approx.l2S v ^ 2| ≤ d * (2 * QD.Lib.Approx.l2S v + d) := by
  have h1 : QD.Lib.Approx.l2S (v' - v) ≤ d := by
    rw [QD.Lib.Approx.l2S_eq]
    simpa only [Pi.sub_apply] using h
  exact abs_sq_sub_sq_le (apply_nonneg _ _) (apply_nonneg _ _)
    ((abs_sub_map_le_sub QD.Lib.Approx.l2S v' v).trans h1)

/-- **The jump of `b + C Q_f`** at one correction (proof of Lemma 13.10), from the two bounds of (13.29). -/
theorem abs_sub_boxdata_le (Q : Finset (Fin 3 → ℤ)) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {h a c C : ℝ} (hh : 0 < h)
    (hC : 0 ≤ C) (hb : |√(M8.boxdataMass Q G') - √(M8.boxdataMass Q G)| ≤ a)
    (hq₁ : √(∑ x, ‖M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x‖ ^ 2) ≤ c * h)
    (hq₂ : √(∑ x, ‖M8.boxdataQ₂ Q G' x - M8.boxdataQ₂ Q G x‖ ^ 2) ≤ c * h) :
    |(M8.boxdataMass Q G' + C * M8.boxdataQf h Q G') - (M8.boxdataMass Q G + C * M8.boxdataQf h Q G)| ≤
      a * (2 * √(M8.boxdataMass Q G) + a) + C * (2 * c * (2 * √(M8.boxdataQf h Q G) + c)) := by
  have h1 := abs_sub_le_of_sqrt (boxdataMass_nonneg Q G) (boxdataMass_nonneg Q G') hb
  set x₁ := QD.Lib.Approx.l2S (M8.boxdataQ₁ Q G)
  set x₂ := QD.Lib.Approx.l2S (M8.boxdataQ₂ Q G)
  have hx₁ : 0 ≤ x₁ := apply_nonneg _ _
  have hx₂ : 0 ≤ x₂ := apply_nonneg _ _
  have hQ : M8.boxdataQf h Q G = (h ^ 2)⁻¹ * (x₁ ^ 2 + x₂ ^ 2) := boxdataQf_eq h Q G
  have hsQ : h * √(M8.boxdataQf h Q G) = √(x₁ ^ 2 + x₂ ^ 2) := by
    rw [hQ, Real.sqrt_mul (inv_nonneg.2 (sq_nonneg h)), Real.sqrt_inv, Real.sqrt_sq hh.le, ← mul_assoc,
      mul_inv_cancel₀ hh.ne', one_mul]
  have hle₁ : x₁ ≤ h * √(M8.boxdataQf h Q G) := by
    rw [hsQ]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hle₂ : x₂ ≤ h * √(M8.boxdataQf h Q G) := by
    rw [hsQ]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have d₁ := abs_sub_l2S_sq_le _ _ hq₁
  have d₂ := abs_sub_l2S_sq_le _ _ hq₂
  have hc : 0 ≤ c * h := (Real.sqrt_nonneg _).trans hq₁
  set r := √(M8.boxdataQf h Q G) with hr
  have hQd : |M8.boxdataQf h Q G' - M8.boxdataQf h Q G| ≤ 2 * c * (2 * r + c) := by
    rw [hQ, boxdataQf_eq h Q G', ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg h))]
    have e : QD.Lib.Approx.l2S (M8.boxdataQ₁ Q G') ^ 2 + QD.Lib.Approx.l2S (M8.boxdataQ₂ Q G') ^ 2 - (x₁ ^ 2 + x₂ ^ 2) =
        (QD.Lib.Approx.l2S (M8.boxdataQ₁ Q G') ^ 2 - x₁ ^ 2) + (QD.Lib.Approx.l2S (M8.boxdataQ₂ Q G') ^ 2 - x₂ ^ 2) := by
      ring
    rw [e]
    have h2 : |(QD.Lib.Approx.l2S (M8.boxdataQ₁ Q G') ^ 2 - x₁ ^ 2) + (QD.Lib.Approx.l2S (M8.boxdataQ₂ Q G') ^ 2 - x₂ ^ 2)|
        ≤ c * h * (2 * (h * r) + c * h) * 2 := by
      refine (abs_add_le _ _).trans ?_
      have a₁ : c * h * (2 * x₁ + c * h) ≤ c * h * (2 * (h * r) + c * h) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      have a₂ : c * h * (2 * x₂ + c * h) ≤ c * h * (2 * (h * r) + c * h) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (sq_nonneg h))).trans_eq ?_
    field_simp
  have e : (M8.boxdataMass Q G' + C * M8.boxdataQf h Q G') - (M8.boxdataMass Q G + C * M8.boxdataQf h Q G) =
      (M8.boxdataMass Q G' - M8.boxdataMass Q G) + C * (M8.boxdataQf h Q G' - M8.boxdataQf h Q G) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left hQd hC

/-- `𝓑² ≤ 2ℓ^{24}n³ + 8ρ² #s ∑_{i ∈ s} b_i` (Cauchy–Schwarz over the parameters, proof of Lemma
13.10). -/
lemma sq_boxB_le {ℓin n ρ : ℝ} (hn : 0 ≤ n) (s : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ s, √(b i)) ^ 2 ≤
      2 * ℓin ^ 24 * n ^ 3 + 8 * ρ ^ 2 * s.card * ∑ i ∈ s, b i := by
  have hn3 : (n ^ (3 / 2 : ℝ)) ^ 2 = n ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hcs : (∑ i ∈ s, √(b i)) ^ 2 ≤ s.card * ∑ i ∈ s, b i := by
    refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => √(b i))).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  have h1 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
  refine (h1 _ _).trans ?_
  have e1 : (ℓin ^ 12 * n ^ (3 / 2 : ℝ)) ^ 2 = ℓin ^ 24 * n ^ 3 := by rw [mul_pow, hn3, ← pow_mul]
  have e2 : (2 * ρ * ∑ i ∈ s, √(b i)) ^ 2 = 4 * ρ ^ 2 * (∑ i ∈ s, √(b i)) ^ 2 := by ring
  rw [e1, e2]
  have h4 : 0 ≤ 4 * ρ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcs h4]

end QD.M8Square
