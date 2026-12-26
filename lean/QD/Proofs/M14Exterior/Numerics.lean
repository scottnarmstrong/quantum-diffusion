module

public import QD.Lib.LengthLarge
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lemma 19.6: the numerics

With `x = log J` all thresholds are exponentials `e^{-a x}`. The inequalities
of Step 3 (`lam_pow_le`, `num_lt`), the failure probability of the counts (`beta_le`, `total_le`) and of the entries
(`entry_le`), and the two conditions "for large `M`" and "for large `x`" used for `log J ≥ M^{0.9}` (`ev_poly_le_exp`,
`ev_pow_le_exp`).
-/

@[expose] public section

open Filter

namespace QD.M14Exterior

/-- `λ₀^{q₁-q₂+1} T₀³ ≤ τ₁^{q₁}` for `λ₀ = e^{-ν(k+3)x}`, `T₀ = e^{νMx}`, `τ₁ = e^{-νx}`. -/
lemma lam_pow_le {k q₁ q₂ M : ℕ} {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (h : q₁ + 3 * M ≤ (k + 3) * (q₁ - q₂ + 1)) :
    Real.exp (-(ν * (k + 3) * x)) ^ (q₁ - q₂ + 1) * Real.exp (ν * M * x) ^ 3 ≤ Real.exp (-(ν * x)) ^ q₁ := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h' : (q₁ : ℝ) + 3 * M ≤ (k + 3) * ((q₁ - q₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hνx : 0 ≤ ν * x := mul_nonneg hν hx
  have := mul_le_mul_of_nonneg_left h' hνx
  push_cast at this ⊢
  nlinarith

/-- `T₀ τ^m < λ₀^{kM} ε₀²/T₀²` for `ε₀ = e^{-νMx}`, `τ = e^{-ν_e x}`. -/
lemma num_lt {K k M m : ℕ} {ν νe x : ℝ} (hx : 0 < x) (h : ν * M * (5 + (K + 3) * k) < νe * m) :
    Real.exp (ν * M * x) * Real.exp (-(νe * x)) ^ m <
      Real.exp (-(ν * (K + 3) * x)) ^ (k * M) * Real.exp (-(ν * M * x)) ^ 2 / Real.exp (ν * M * x) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_sub, Real.exp_lt_exp]
  have := mul_lt_mul_of_pos_right h hx
  push_cast
  nlinarith

/-- The failure probability of one region and one `𝒜`, with `y = νMx`. -/
lemma beta_le {C₁ C₂ W W' y q : ℝ} {k s M : ℕ} (hy : 0 ≤ y) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ (M : ℝ))
    (hW : W' ≤ W) (h₁ : C₁ * (M * W) ≤ y / 32) (h₂ : C₂ * (M * W) ≤ y / 32) (hq1 : 1 ≤ q) (hks : k ≤ s)
    (hq : q ^ (s * M) ≤ Real.exp (y / 32)) :
    2 * Real.exp (C₁ * (M * W')) / Real.exp y ^ (1 / 8 : ℝ) +
        q ^ (k * M) * (Real.exp (C₂ * (M * W')) * Real.exp (-y) ^ (1 / 4 : ℝ)) ≤ 3 * Real.exp (-(y / 16)) := by
  rw [← Real.exp_mul, ← Real.exp_mul, mul_div_assoc]
  have e1 : Real.exp (C₁ * (M * W')) / Real.exp (y * (1 / 8)) ≤ Real.exp (-(y / 16)) := by
    rw [← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    have : C₁ * (M * W') ≤ C₁ * (M * W) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hM) hC₁
    linarith
  have hqk : q ^ (k * M) ≤ q ^ (s * M) := pow_le_pow_right₀ hq1 (Nat.mul_le_mul_right M hks)
  have e2 : q ^ (k * M) * (Real.exp (C₂ * (M * W')) * Real.exp (-y * (1 / 4))) ≤ Real.exp (-(y / 16)) := by
    have : C₂ * (M * W') ≤ C₂ * (M * W) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hM) hC₂
    calc q ^ (k * M) * (Real.exp (C₂ * (M * W')) * Real.exp (-y * (1 / 4)))
        ≤ Real.exp (y / 32) * (Real.exp (y / 32) * Real.exp (-y * (1 / 4))) := by
          gcongr
          · exact hqk.trans hq
          · linarith
      _ = Real.exp (y / 32 + (y / 32 + -y * (1 / 4))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(y / 16)) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The union over the candidate sets and the sets `𝒜`. -/
lemma total_le {A₀ s x y D : ℝ} (hA : A₀ * s * 3 ≤ Real.exp x) (hy : (D + 1) * x ≤ y / 16) :
    A₀ * s * (3 * Real.exp (-(y / 16))) ≤ Real.exp (-(D * x)) := by
  calc A₀ * s * (3 * Real.exp (-(y / 16))) = A₀ * s * 3 * Real.exp (-(y / 16)) := by ring
    _ ≤ Real.exp x * Real.exp (-(y / 16)) := by gcongr
    _ = Real.exp (x + -(y / 16)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(D * x)) := Real.exp_le_exp.2 (by linarith)

/-- **The failure probability of the entries**, with `P = |Sh| M`, `n = q - 5`. -/
lemma entry_le {P M n : ℕ} {νe x D L s₀ τ : ℝ} (hP : 1 ≤ P) (hM : 1 ≤ M) (hn : 1 ≤ n) (hMn : M ≤ 2 * n)
    (hL : L = Real.exp (3 * νe * x) / (P : ℝ) ^ 2) (hs₀ : s₀ ^ 2 = 1 / (4 * M)) (hτ : τ = Real.exp (-(νe * x)))
    (h1 : 4 * Real.exp 1 * (P : ℝ) ^ 2 * M ≤ Real.exp (νe * x)) (h2 : 2 * (P : ℝ) ^ 2 ≤ Real.exp x)
    (h3 : (D + 1) * x ≤ νe * x * M / 2) :
    (P : ℝ) ^ 2 * (2 * (Real.exp 1 * (1 / L) / ((n : ℝ) * (s₀ ^ 2 * τ))) ^ n) ≤ Real.exp (-(D * x)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : Real.exp 1 * (1 / L) / ((n : ℝ) * (s₀ ^ 2 * τ)) =
      4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x)) := by
    rw [hL, hs₀, hτ]
    have e : Real.exp (-(2 * νe * x)) = 1 / (Real.exp (3 * νe * x) * Real.exp (-(νe * x))) := by
      rw [← Real.exp_add, one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [e]
    field_simp
  have hb0 : 0 ≤ 4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x)) := by positivity
  have hb1 : 4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x)) ≤ Real.exp (-(νe * x)) := by
    have h4 : 4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n ≤ Real.exp (νe * x) :=
      (div_le_self (by positivity) hn0).trans h1
    calc 4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x))
        ≤ Real.exp (νe * x) * Real.exp (-(2 * νe * x)) := by gcongr
      _ = Real.exp (-(νe * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  rw [hb]
  have hpow : (4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x))) ^ n ≤
      Real.exp (-(νe * x * M / 2)) := by
    refine (pow_le_pow_left₀ hb0 hb1 n).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hMn' : (M : ℝ) ≤ 2 * n := by exact_mod_cast hMn
    have hνx : 0 < νe * x := by
      by_contra hneg
      push Not at hneg
      have h5 := Real.exp_le_one_iff.2 hneg
      have h6 := Real.add_one_le_exp 1
      have h7 : (1 : ℝ) ≤ (P : ℝ) ^ 2 * M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hP))
        (by exact_mod_cast hM)
      nlinarith
    have hνe : 0 ≤ νe * x * M := by positivity
    nlinarith
  calc (P : ℝ) ^ 2 * (2 * (4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x))) ^ n)
      = 2 * (P : ℝ) ^ 2 * (4 * Real.exp 1 * (P : ℝ) ^ 2 * M / n * Real.exp (-(2 * νe * x))) ^ n := by ring
    _ ≤ Real.exp x * Real.exp (-(νe * x * M / 2)) := by gcongr
    _ = Real.exp (x + -(νe * x * M / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(D * x)) := Real.exp_le_exp.2 (by linarith)

/-- A polynomial in `M` is at most `exp(c M^{0.9})` for large `M`. -/
lemma ev_poly_le_exp (A : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, A * (M : ℝ) ^ p ≤ Real.exp (c * (M : ℝ) ^ (0.9 : ℝ)) := by
  set A' := max A 1 with hA'def
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 : ∀ᶠ M : ℕ in atTop, (2 * p / c) * Real.log M ≤ (M : ℝ) ^ (0.9 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow _ (by norm_num))
  have h2 : ∀ᶠ M : ℕ in atTop, 2 / c * Real.log A' ≤ (M : ℝ) ^ (0.9 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_gt_atTop 0] with M hM1 hM2 hM0
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have e : A' * (M : ℝ) ^ p = Real.exp (Real.log A' + p * Real.log M) := by
    rw [Real.exp_add, Real.exp_log hA', Real.exp_nat_mul, Real.exp_log hM]
  calc A * (M : ℝ) ^ p ≤ A' * (M : ℝ) ^ p := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := e
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hM1 hM2
      linarith

/-- A polynomial in `x` is at most `e^x` for large `x`. -/
lemma ev_pow_le_exp (A : ℝ) (n : ℕ) : ∀ᶠ x : ℝ in atTop, A * x ^ n ≤ Real.exp x := by
  have hc : 0 < 1 / (|A| + 1) := by positivity
  filter_upwards [(Real.isLittleO_pow_exp_atTop (n := n)).bound hc] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos x).le] at hx
  calc A * x ^ n ≤ |A| * ‖x ^ n‖ := by
        rw [Real.norm_eq_abs]
        exact (le_abs_self _).trans (abs_mul A (x ^ n)).le
    _ ≤ (|A| + 1) * (1 / (|A| + 1) * Real.exp x) := by gcongr; linarith [abs_nonneg A]
    _ = Real.exp x := by field_simp

end QD.M14Exterior
