module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exponent counts of Steps 3-5

proof of Proposition 9.2: for `b` larger than a constant depending on `c_g, C_g, C_z`, the Gaussian block tail, the
least-singular-value bound and the Schur bound have the stated exponents.
-/

@[expose] public section

namespace QD.M5Directions

lemma nine_le_exp_four : (9 : ℝ) ≤ Real.exp 4 := by
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
  linarith

lemma pow_le_exp_mul {a r : ℝ} (ha : 0 ≤ a) (h : a ≤ Real.exp r) (k : ℕ) : a ^ k ≤ Real.exp (k * r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ ha h k

/-- The Gaussian block tail: `9^{4M} · 4 exp(-(e^b/2)²/(16 C_g/M)) ≤ exp(19M - 4Mb)` for `b ≥ max(1, 160 C_g)`. -/
lemma tail_arith {Cg : ℝ} (hCg : 0 < Cg) {M : ℕ} (hM : 1 ≤ M) {b : ℝ} (hb1 : 1 ≤ b) (hbC : 160 * Cg ≤ b) :
    9 ^ (4 * M) * (4 * Real.exp (-(Real.exp b / 2) ^ 2 / (16 * (Cg / M)))) ≤ Real.exp (19 * M - 4 * M * b) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2b : 2 * b ^ 2 ≤ Real.exp (2 * b) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * b by linarith)
    nlinarith
  have he : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul]; norm_num
  have hexp : -(Real.exp b / 2) ^ 2 / (16 * (Cg / M)) ≤ -(5 * M * b) := by
    rw [div_pow, he, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h1 : 5 * M * b * (16 * (Cg / M)) = 80 * Cg * b := by field_simp; ring
    rw [h1]
    nlinarith
  have h9 : (9 : ℝ) ^ (4 * M) ≤ Real.exp (16 * M) := by
    calc (9 : ℝ) ^ (4 * M) ≤ Real.exp ((4 * M : ℕ) * 4) := pow_le_exp_mul (by norm_num) nine_le_exp_four _
      _ = Real.exp (16 * M) := by push_cast; ring_nf
  have h4 : (4 : ℝ) ≤ Real.exp (2 * M) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * M by positivity)
    nlinarith
  calc 9 ^ (4 * M) * (4 * Real.exp (-(Real.exp b / 2) ^ 2 / (16 * (Cg / M)))) ≤
        Real.exp (16 * M) * (Real.exp (2 * M) * Real.exp (-(5 * M * b))) := by
        gcongr
    _ = Real.exp (18 * M - 5 * M * b) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (19 * M - 4 * M * b) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith

/-- Step 4: `(1 + 2/δ)^{2M} (e ε²/(q c_g/M))^q ≤ exp(19M - 4Mb)` with `δ = e^{-22b}`, `ε = √(τ/t) + √N e^b δ`,
`τ = e^{-140b}`, `t = e^{-100b}`, `q ≥ 5M/4`, `N ≤ b`, `b ≥ log(4e/c_g)`. -/
lemma step4_arith {cg : ℝ} (hcg : 0 < cg) {M : ℕ} (hM : 1 ≤ M) {b N : ℝ} (hb1 : 1 ≤ b)
    (hNb : N ≤ b) (hbc : Real.log (4 * Real.exp 1 / cg) ≤ b) {q : ℕ} (hq : 5 / 4 * (M : ℝ) ≤ q) :
    (1 + 2 / Real.exp (-(22 * b))) ^ (2 * M) * (Real.exp 1 * (√(Real.exp (-(140 * b)) / Real.exp (-(100 * b))) +
      √N * Real.exp b * Real.exp (-(22 * b))) ^ 2 / (q * (cg / M))) ^ q ≤ Real.exp (19 * M - 4 * M * b) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hb0 : 0 ≤ b := by linarith
  -- `ε ≤ 2 e^{-20b}`
  have hs1 : √(Real.exp (-(140 * b)) / Real.exp (-(100 * b))) = Real.exp (-(20 * b)) := by
    rw [← Real.exp_sub, show -(140 * b) - -(100 * b) = ((2 : ℕ) : ℝ) * (-(20 * b)) by push_cast; ring,
      Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le]
  have hs2 : √N * Real.exp b * Real.exp (-(22 * b)) ≤ Real.exp (-(20 * b)) := by
    have hsN : √N ≤ Real.exp b := by
      have h1 : √N ≤ √b := Real.sqrt_le_sqrt hNb
      have h2 : √b ≤ b := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith [Real.add_one_le_exp b]
    calc √N * Real.exp b * Real.exp (-(22 * b)) ≤ Real.exp b * Real.exp b * Real.exp (-(22 * b)) := by gcongr
      _ = Real.exp (-(20 * b)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set ε := √(Real.exp (-(140 * b)) / Real.exp (-(100 * b))) + √N * Real.exp b * Real.exp (-(22 * b)) with hε
  have hε2 : ε ^ 2 ≤ 4 * Real.exp (-(40 * b)) := by
    have h0 : 0 ≤ ε := by positivity
    have h1 : ε ≤ 2 * Real.exp (-(20 * b)) := by rw [hε, hs1]; linarith
    have e40 : Real.exp (-(40 * b)) = Real.exp (-(20 * b)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [e40]
    nlinarith
  -- the base is at most `e^{-39b}`
  have hcb : 4 * Real.exp 1 / cg ≤ Real.exp b := by
    rw [← Real.exp_log (by positivity : 0 < 4 * Real.exp 1 / cg)]
    exact Real.exp_le_exp.2 hbc
  have hbase : Real.exp 1 * ε ^ 2 / (q * (cg / M)) ≤ Real.exp (-(39 * b)) := by
    rw [div_le_iff₀ (by positivity)]
    have hMq : (M : ℝ) ≤ q := by linarith
    have h1 : Real.exp 1 * ε ^ 2 ≤ Real.exp 1 * (4 * Real.exp (-(40 * b))) := by gcongr
    have h2 : 4 * Real.exp 1 ≤ cg * Real.exp b := by rw [div_le_iff₀ hcg] at hcb; linarith
    have h3 : Real.exp (-(39 * b)) = Real.exp b * Real.exp (-(40 * b)) := by rw [← Real.exp_add]; ring_nf
    have h4 : cg ≤ q * (cg / M) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    rw [h3]
    calc Real.exp 1 * ε ^ 2 ≤ 4 * Real.exp 1 * Real.exp (-(40 * b)) := by linarith
      _ ≤ cg * Real.exp b * Real.exp (-(40 * b)) := by gcongr
      _ ≤ q * (cg / M) * Real.exp b * Real.exp (-(40 * b)) := by gcongr
      _ = _ := by ring
  have hbase0 : 0 ≤ Real.exp 1 * ε ^ 2 / (q * (cg / M)) := by positivity
  have hpow : (Real.exp 1 * ε ^ 2 / (q * (cg / M))) ^ q ≤ Real.exp (-(39 * b) * (5 / 4 * M)) := by
    calc (Real.exp 1 * ε ^ 2 / (q * (cg / M))) ^ q ≤ Real.exp (q * -(39 * b)) := pow_le_exp_mul hbase0 hbase q
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hnet : (1 + 2 / Real.exp (-(22 * b))) ^ (2 * M) ≤ Real.exp (2 * M * (4 / 2 + 22 * b)) := by
    have h1 : 1 + 2 / Real.exp (-(22 * b)) ≤ 3 * Real.exp (22 * b) := by
      rw [Real.exp_neg, div_inv_eq_mul]
      linarith [Real.one_le_exp (show 0 ≤ 22 * b by linarith)]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h2 : 3 * Real.exp (22 * b) ≤ Real.exp (4 / 2 + 22 * b) := by
      rw [Real.exp_add]; norm_num; gcongr
    calc (1 + 2 / Real.exp (-(22 * b))) ^ (2 * M) ≤ Real.exp (((2 * M : ℕ) : ℝ) * (4 / 2 + 22 * b)) :=
          pow_le_exp_mul (by positivity) (h1.trans h2) _
      _ = _ := by push_cast; ring_nf
  calc _ ≤ Real.exp (2 * M * (4 / 2 + 22 * b)) * Real.exp (-(39 * b) * (5 / 4 * M)) := by gcongr
    _ = Real.exp (4 * M + 44 * M * b - 195 / 4 * M * b) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- Step 5: `16 (e^b + C_z + N² e^{2b} · 8 e^{120b})² / e^{-140b} ≤ e^{500b}` for `N ≤ b` and `b` large. -/
lemma schur_arith {Cz b N : ℝ} (hCz : 0 ≤ Cz) (hb1 : 1 ≤ b) (hN0 : 0 ≤ N) (hNb : N ≤ b)
    (hlog : Real.log (16 * (10 + Cz) ^ 2) ≤ 112 * b) :
    16 * (Real.exp b + Cz + N ^ 2 * Real.exp b ^ 2 * (8 * Real.exp (120 * b))) ^ 2 / Real.exp (-(140 * b)) ≤
      Real.exp (500 * b) := by
  have hb0 : 0 ≤ b := by linarith
  have hE : 1 ≤ Real.exp (124 * b) := Real.one_le_exp (by linarith)
  have hN2 : N ^ 2 ≤ Real.exp b ^ 2 := by
    have : N ≤ Real.exp b := hNb.trans (by linarith [Real.add_one_le_exp b])
    gcongr
  have e124 : Real.exp b ^ 2 * Real.exp b ^ 2 * Real.exp (120 * b) = Real.exp (124 * b) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hS : Real.exp b + Cz + N ^ 2 * Real.exp b ^ 2 * (8 * Real.exp (120 * b)) ≤ (10 + Cz) * Real.exp (124 * b) := by
    have h1 : Real.exp b ≤ Real.exp (124 * b) := Real.exp_le_exp.2 (by linarith)
    have h2 : N ^ 2 * Real.exp b ^ 2 * (8 * Real.exp (120 * b)) ≤ 8 * Real.exp (124 * b) := by
      rw [← e124]
      have h3 : 0 ≤ Real.exp b ^ 2 * (8 * Real.exp (120 * b)) := by positivity
      have := mul_le_mul_of_nonneg_right hN2 h3
      linarith
    nlinarith
  have hS0 : 0 ≤ Real.exp b + Cz + N ^ 2 * Real.exp b ^ 2 * (8 * Real.exp (120 * b)) := by positivity
  have hlog' : 16 * (10 + Cz) ^ 2 ≤ Real.exp (112 * b) := by
    rw [← Real.exp_log (by positivity : 0 < 16 * (10 + Cz) ^ 2)]
    exact Real.exp_le_exp.2 hlog
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc 16 * (Real.exp b + Cz + N ^ 2 * Real.exp b ^ 2 * (8 * Real.exp (120 * b))) ^ 2 ≤
        16 * ((10 + Cz) * Real.exp (124 * b)) ^ 2 := by gcongr
    _ = 16 * (10 + Cz) ^ 2 * (Real.exp (124 * b) ^ 2) := by ring
    _ ≤ Real.exp (112 * b) * (Real.exp (124 * b) ^ 2) := by gcongr
    _ = Real.exp (500 * b) * Real.exp (-(140 * b)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf

end QD.M5Directions
