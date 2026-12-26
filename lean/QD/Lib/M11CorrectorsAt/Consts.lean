module

public import QD.Defs.M11.Cube
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Library: the constants of Lemma 16.9

`k_prj = ⌊log J / log G⌋` with `G ≥ 2` the growth of the weights: `G^{k_prj} ≤ J`, `k_prj + 4 ≤ 3J` for `J ≥ 18`, and
`q^{k_prj + 1} ≤ J^{-β}`, `β = -log q / log G`. With `R ≥ J^{120}`, `R_min ≤ 3J^{101}` the bound of (16.27) is at most
`C J^{-c_st}`, `c_st = min(17, β)` (`corr_final_le`). Also `|M^{-0.40} log(eM)| ≤ 4` and the radii `≤ J^{123}`.
-/

@[expose] public section

namespace QD.Lib.M11CorrectorsAt

/-- `k_prj = ⌊log J / log G⌋`. -/
noncomputable def kPrj (G J : ℝ) : ℕ := ⌊Real.log J / Real.log G⌋₊

variable {G J : ℝ}

lemma log_G_pos (hG : 2 ≤ G) : 0 < Real.log G := Real.log_pos (by linarith)

lemma kPrj_mul_le (hG : 2 ≤ G) (hJ : 1 ≤ J) : (kPrj G J : ℝ) * Real.log G ≤ Real.log J := by
  have hl := log_G_pos hG
  have h := Nat.floor_le (div_nonneg (Real.log_nonneg hJ) hl.le)
  rw [kPrj]
  exact (le_div_iff₀ hl).1 h

lemma pow_kPrj_le (hG : 2 ≤ G) (hJ : 1 ≤ J) : G ^ kPrj G J ≤ J := by
  have hG0 : 0 < G := by linarith
  have h := kPrj_mul_le hG hJ
  rw [← Real.log_pow] at h
  calc G ^ kPrj G J = Real.exp (Real.log (G ^ kPrj G J)) := (Real.exp_log (pow_pos hG0 _)).symm
    _ ≤ Real.exp (Real.log J) := Real.exp_le_exp.2 h
    _ = J := Real.exp_log (by linarith)

lemma kPrj_add_four_le (hG : 2 ≤ G) (hJ : 18 ≤ J) : (kPrj G J : ℝ) + 4 ≤ 3 * J := by
  have hl2 : 1 - 2⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlG : Real.log 2 ≤ Real.log G := Real.log_le_log (by norm_num) hG
  have h := kPrj_mul_le hG (by linarith : 1 ≤ J)
  have hJ' := Real.log_le_sub_one_of_pos (by linarith : 0 < J)
  have hk0 : (0 : ℝ) ≤ kPrj G J := Nat.cast_nonneg _
  nlinarith

lemma pow_succ_kPrj_le (hG : 2 ≤ G) (hJ : 1 ≤ J) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q ^ (kPrj G J + 1) ≤ J ^ (-(-Real.log q / Real.log G)) := by
  have hl := log_G_pos hG
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hk : Real.log J / Real.log G < (kPrj G J : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (pow_pos hq0 _), Real.exp_le_exp, Real.log_pow]
  push_cast
  have e : Real.log J * -(-Real.log q / Real.log G) = Real.log J / Real.log G * Real.log q := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonpos_right hk.le hlq.le

lemma rpow_neg_le (hJ : 1 ≤ J) {a b : ℝ} (hab : a ≤ b) : J ^ (-b) ≤ J ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg hab)

lemma inv_pow17_eq (hJ : 1 ≤ J) : 1 / J ^ 17 = J ^ (-(17 : ℝ)) := by
  rw [Real.rpow_neg (by linarith), one_div]
  norm_cast

/-- **The constants.** -/
lemma corr_final_le (hJ : 18 ≤ J) (hG : 2 ≤ G) {g Cp q : ℝ} (hg1 : 1 ≤ g) (hgG : g ≤ G) (hCp : 0 ≤ Cp) (hq0 : 0 < q)
    (hq1 : q < 1) {R : ℕ} (hR : J ^ 120 ≤ R) {Rmin : ℝ} (hRmin0 : 0 ≤ Rmin) (hRmin : Rmin ≤ 3 * J ^ 101) {Bsc : ℝ}
    (hBsc : Bsc ≤ 5 * Cp / J ^ 17) :
    80 * ((((kPrj G J + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * g ^ (kPrj G J + 1))) + q ^ (kPrj G J + 1) * (q / (1 - q))) +
        Bsc ≤ (720 * Cp * G + 5 * Cp + 80 / (1 - q)) * J ^ (-(min 17 (-Real.log q / Real.log G))) := by
  set k := kPrj G J with hk
  set c := min 17 (-Real.log q / Real.log G) with hc
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hk4 := kPrj_add_four_le hG hJ
  have hGk := pow_kPrj_le hG hJ1
  have hq := pow_succ_kPrj_le hG hJ1 hq0 hq1
  rw [← hk] at hk4 hGk hq
  have h120 : (0 : ℝ) < J ^ 120 := by positivity
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le h120 hR
  -- the weights
  have hgk : g ^ (k + 1) ≤ G * J := by
    calc g ^ (k + 1) ≤ G ^ (k + 1) := pow_le_pow_left₀ (by linarith) hgG _
      _ = G * G ^ k := by ring
      _ ≤ G * J := mul_le_mul_of_nonneg_left hGk (by linarith)
  have hCR : Cp / R ≤ Cp / J ^ 120 := div_le_div_of_nonneg_left hCp h120 hR
  have hX : Cp / R * (Rmin * g ^ (k + 1)) ≤ 3 * Cp * G / J ^ 18 := by
    have h1 : Rmin * g ^ (k + 1) ≤ 3 * J ^ 101 * (G * J) :=
      mul_le_mul hRmin hgk (pow_nonneg (by linarith) _) (by positivity)
    calc Cp / R * (Rmin * g ^ (k + 1)) ≤ Cp / J ^ 120 * (3 * J ^ 101 * (G * J)) :=
          mul_le_mul hCR h1 (mul_nonneg hRmin0 (pow_nonneg (by linarith) _)) (by positivity)
      _ = 3 * Cp * G / J ^ 18 := by field_simp
  have hX0 : 0 ≤ Cp / R * (Rmin * g ^ (k + 1)) := by positivity
  have hn : (((k + 1 : ℕ) : ℝ) + 1) ≤ 3 * J := by push_cast; linarith
  have hnX : (((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * g ^ (k + 1))) ≤ 9 * Cp * G / J ^ 17 := by
    calc (((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * g ^ (k + 1))) ≤ 3 * J * (3 * Cp * G / J ^ 18) :=
          mul_le_mul hn hX hX0 (by positivity)
      _ = 9 * Cp * G / J ^ 17 := by field_simp; ring
  -- the tail
  have h1q : 0 < 1 - q := by linarith
  have hT : q ^ (k + 1) * (q / (1 - q)) ≤ J ^ (-(-Real.log q / Real.log G)) * (1 / (1 - q)) :=
    mul_le_mul hq (div_le_div_of_nonneg_right hq1.le h1q.le) (div_nonneg hq0.le h1q.le) (Real.rpow_nonneg hJ0.le _)
  -- the powers of `J`
  have hc17 : J ^ (-(17 : ℝ)) ≤ J ^ (-c) := rpow_neg_le hJ1 (min_le_left _ _)
  have hcb : J ^ (-(-Real.log q / Real.log G)) ≤ J ^ (-c) := rpow_neg_le hJ1 (min_le_right _ _)
  have e17 := inv_pow17_eq hJ1
  have hA : 9 * Cp * G / J ^ 17 = 9 * Cp * G * (1 / J ^ 17) := by ring
  have hB : 5 * Cp / J ^ 17 = 5 * Cp * (1 / J ^ 17) := by ring
  rw [hA, e17] at hnX
  rw [hB, e17] at hBsc
  have hG0 : 0 ≤ 9 * Cp * G := by positivity
  have hP1 := mul_le_mul_of_nonneg_left hc17 hG0
  have hP2 := mul_le_mul_of_nonneg_left hc17 (by positivity : (0 : ℝ) ≤ 5 * Cp)
  have hP3 := mul_le_mul_of_nonneg_right hcb (by positivity : (0 : ℝ) ≤ 1 / (1 - q))
  have e : (720 * Cp * G + 5 * Cp + 80 / (1 - q)) * J ^ (-c) =
      80 * (9 * Cp * G * J ^ (-c)) + 5 * Cp * J ^ (-c) + 80 * (J ^ (-c) * (1 / (1 - q))) := by ring
  rw [e]
  linarith

lemma min_rpow_le_inv17 (hJ : 1 ≤ J) {R : ℕ} (hR : J ^ 120 ≤ R) :
    min 1 ((J ^ (101 : ℝ) / R) ^ (3 / 2 : ℝ)) ≤ 1 / J ^ 17 := by
  have hJ0 : 0 < J := by linarith
  have h120 : (0 : ℝ) < J ^ 120 := by positivity
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le h120 hR
  have e101 : J ^ (101 : ℝ) = J ^ (101 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e101]
  have hx0 : 0 < J ^ 101 / (R : ℝ) := by positivity
  have hx : J ^ 101 / (R : ℝ) ≤ 1 / J ^ 19 := by
    calc J ^ 101 / (R : ℝ) ≤ J ^ 101 / J ^ 120 := div_le_div_of_nonneg_left (by positivity) h120 hR
      _ = 1 / J ^ 19 := by field_simp
  have h19 : 1 / J ^ 19 ≤ 1 / J ^ 17 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hJ (by norm_num))
  have h17 : 1 / J ^ 17 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hJ
  have hx1 : J ^ 101 / (R : ℝ) ≤ 1 := by linarith
  refine (min_le_right _ _).trans ?_
  calc (J ^ 101 / (R : ℝ)) ^ (3 / 2 : ℝ) ≤ (J ^ 101 / (R : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
    _ ≤ 1 / J ^ 17 := by rw [Real.rpow_one]; linarith

lemma massClipRadius_abs_le {M : ℕ} (hM : 1 ≤ M) : |massClipRadius M| ≤ 4 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * M) := Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])
  have hp : 0 ≤ (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_nonneg hM0.le _
  have hp1 : (M : ℝ) ^ (-(0.40 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM' (by norm_num)
  have hlog : Real.log (Real.exp 1 * M) ≤ 1 + (M : ℝ) ^ (0.40 : ℝ) / 0.40 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
    linarith [Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 0.40)]
  have e : (M : ℝ) ^ (-(0.40 : ℝ)) * (M : ℝ) ^ (0.40 : ℝ) = 1 := by
    rw [← Real.rpow_add hM0]
    norm_num
  have h0 : 0 ≤ massClipRadius M := mul_nonneg hp hlog0
  rw [abs_of_nonneg h0]
  calc massClipRadius M = (M : ℝ) ^ (-(0.40 : ℝ)) * Real.log (Real.exp 1 * M) := rfl
    _ ≤ (M : ℝ) ^ (-(0.40 : ℝ)) * (1 + (M : ℝ) ^ (0.40 : ℝ) / 0.40) := mul_le_mul_of_nonneg_left hlog hp
    _ = (M : ℝ) ^ (-(0.40 : ℝ)) + 5 / 2 * ((M : ℝ) ^ (-(0.40 : ℝ)) * (M : ℝ) ^ (0.40 : ℝ)) := by ring
    _ ≤ 4 := by rw [e]; linarith

/-- The radii: `(k + 4)(2⌈J^{101}⌉ + 4R + 4) ≤ J^{123}` and `J^{101} + 4R + 2 ≤ J^{123}` for `k + 4 ≤ 3J`,
`R ≤ J^{120} + 1`, `J ≥ 18`. -/
lemma radii_le (hJ : 18 ≤ J) {k R : ℕ} (hk : (k : ℝ) + 4 ≤ 3 * J) (hR : (R : ℝ) ≤ J ^ 120 + 1) :
    ((k : ℝ) + 4) * (2 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ) + 4 * R + 4) ≤ J ^ (123 : ℝ) ∧
      J ^ (101 : ℝ) + 4 * R + 2 ≤ J ^ (123 : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have e101 : J ^ (101 : ℝ) = J ^ (101 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have e123 : J ^ (123 : ℝ) = J ^ (123 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e101, e123]
  have hc : (⌈J ^ 101⌉₊ : ℝ) ≤ J ^ 101 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (1 : ℝ) ≤ J ^ 120 := one_le_pow₀ hJ1
  have h101 : J ^ 101 ≤ J ^ 120 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hstep : 2 * (⌈J ^ 101⌉₊ : ℝ) + 4 * R + 4 ≤ 16 * J ^ 120 := by linarith
  have e : J ^ 123 = J ^ 2 * (J * J ^ 120) := by ring
  have hJ2 : 48 ≤ J ^ 2 := by nlinarith
  have hJ120 : 0 ≤ J * J ^ 120 := by positivity
  have hmain : ((k : ℝ) + 4) * (2 * (⌈J ^ 101⌉₊ : ℝ) + 4 * R + 4) ≤ 3 * J * (16 * J ^ 120) :=
    mul_le_mul hk hstep (by positivity) (by linarith)
  have hJJ : J ^ 120 ≤ J * J ^ 120 := le_mul_of_one_le_left (by positivity) hJ1
  constructor
  · rw [e]
    nlinarith
  · rw [e]
    nlinarith

end QD.Lib.M11CorrectorsAt
