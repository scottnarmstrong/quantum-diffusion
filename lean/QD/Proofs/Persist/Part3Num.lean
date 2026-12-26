module

public import QD.Proofs.Persist.Part2Num
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Persistence, part 3 (Schatten): the numerics

Proposition 8.11 (Steps 1 and 3 for the Schatten test). `schatten_coeff_le`: at a time with
`h ≥ L/2`, `υ 𝖿^{1.05} ≤ Υ_S = 2(√|C_d| + 1) R² L^{-0.039}` (continuation: `h_d ≤ C_d J^{10⁻⁸} h`, `𝖿 = h^{10⁻⁴}`; jumps:
`L^{-0.04 + 1.05·10⁻⁴}`) and `𝖿^{-0.8} ≤ 2 L^{-8·10⁻⁵}`. `schattenCf`: the fraction `c_f = C_S q/(3|k|/4) + 2^{-3|k|/2}` of the
damping; `schattenCf_le`: `c_f ≤ 16⁻⁶/32` for `|k| ≥ 32·16⁶ (4 C_S q/3 + 2)`. `eventually_schatten_budget`: the drift error,
the deviation and the variance for large `L`.
-/

public section

open Filter

namespace QD.Persist

/-- `υ 𝖿^{1.05}` for the continuation. -/
lemma upsilonCont_mul_fCont_le {Cd L h hJ R : ℝ} (hCd : 1 ≤ Cd) (hL : 2 ≤ L) (hh : L / 2 ≤ h) (hJ0 : 0 ≤ hJ)
    (hJle : hJ ≤ h) :
    M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp L h hJ) h * M4.fCont h ^ (105 / 100 : ℝ) ≤
      2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hd0 : 0 ≤ M3.familyLength Cd M3.baseLengthExp L h hJ :=
    (mul_nonneg (by linarith) hh0.le).trans (le_familyLength hh0.le)
  have hdle : M3.familyLength Cd M3.baseLengthExp L h hJ ≤ Cd * L ^ M3.baseLengthExp * h :=
    familyLength_le hCd (by linarith) (by unfold M3.baseLengthExp; norm_num) hh0 hJ0 hJle
  set hd := M3.familyLength Cd M3.baseLengthExp L h hJ
  have hdsq : hd ^ (1 / 2 : ℝ) ≤ Real.sqrt Cd * L ^ (1 / (2 * 10 ^ 8) : ℝ) * h ^ (1 / 2 : ℝ) := by
    calc hd ^ (1 / 2 : ℝ) ≤ (Cd * L ^ M3.baseLengthExp * h) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hd0 hdle (by norm_num)
      _ = Real.sqrt Cd * L ^ (1 / (2 * 10 ^ 8) : ℝ) * h ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hh0.le, Real.mul_rpow (by linarith) (by positivity),
            ← Real.rpow_mul hL0.le, Real.sqrt_eq_rpow]
          unfold M3.baseLengthExp
          norm_num
  have hf : M4.fCont h ^ (105 / 100 : ℝ) = h ^ (105 / 10 ^ 6 : ℝ) := by
    unfold M4.fCont
    rw [← Real.rpow_mul hh0.le]
    norm_num
  have hpow : h ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (105 / 10 ^ 6 : ℝ) = h ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hh0, ← Real.rpow_add hh0]
    norm_num
  have hpow2 : h ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) ≤ (L / 2) ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hh (by norm_num)
  have hL2 : (L / 2) ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) ≤ 2 * L ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) := by
    rw [Real.div_rpow hL0.le (by norm_num), div_eq_mul_inv, mul_comm]
    gcongr
    rw [← Real.rpow_neg (by norm_num)]
    calc (2 : ℝ) ^ (-(-(1 / 2 - 105 / 10 ^ 6)) : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hLL : L ^ (1 / (2 * 10 ^ 8) : ℝ) * L ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ) ≤ L ^ (-(39 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : Real.sqrt Cd ≤ Real.sqrt |Cd| + 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  unfold M4.upsilonCont
  rw [hf]
  calc R ^ 2 * hd ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (105 / 10 ^ 6 : ℝ)
      ≤ R ^ 2 * (Real.sqrt Cd * L ^ (1 / (2 * 10 ^ 8) : ℝ) * h ^ (1 / 2 : ℝ)) * h⁻¹ * h ^ (105 / 10 ^ 6 : ℝ) := by
        gcongr
    _ = R ^ 2 * Real.sqrt Cd * L ^ (1 / (2 * 10 ^ 8) : ℝ) * (h ^ (1 / 2 : ℝ) * h⁻¹ * h ^ (105 / 10 ^ 6 : ℝ)) := by
        ring
    _ ≤ R ^ 2 * Real.sqrt Cd * L ^ (1 / (2 * 10 ^ 8) : ℝ) * (2 * L ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ)) := by
        rw [hpow]
        gcongr
        exact hpow2.trans hL2
    _ = 2 * R ^ 2 * Real.sqrt Cd * (L ^ (1 / (2 * 10 ^ 8) : ℝ) * L ^ (-(1 / 2 - 105 / 10 ^ 6) : ℝ)) := by ring
    _ ≤ 2 * R ^ 2 * Real.sqrt Cd * L ^ (-(39 / 1000 : ℝ)) := by gcongr
    _ ≤ 2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ)) := by
        have : 0 ≤ R ^ 2 * L ^ (-(39 / 1000 : ℝ)) := by positivity
        nlinarith

/-- **The coefficients of Lemma 8.18** at a time with `h ≥ L/2`, in both systems. -/
lemma schatten_coeff_le {cont : Bool} {Cd J L R h hJ : ℝ} (hL : 2 ≤ L) (hR : 1 ≤ R) (hh : L / 2 ≤ h)
    (hc : cont = true → 1 ≤ Cd ∧ L = J ∧ 0 ≤ hJ ∧ hJ ≤ h) :
    (if cont then M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J h hJ) h else M4.upsilonJump L) *
        (if cont then M4.fCont h else M4.fJump L) ^ (105 / 100 : ℝ) ≤
      2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ)) ∧
      (if cont then M4.fCont h else M4.fJump L) ^ (-(8 / 10 : ℝ)) ≤ 2 * L ^ (-(8 / 10 ^ 5 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hh0 : 0 < h := by linarith
  cases cont
  · simp only [Bool.false_eq_true, ite_false]
    unfold M4.upsilonJump M4.fJump
    rw [← Real.rpow_mul hL0.le, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    constructor
    · have h1 : L ^ (-(4 / 100) + 1 / 10 ^ 4 * (105 / 100) : ℝ) ≤ L ^ (-(39 / 1000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : 1 ≤ 2 * (Real.sqrt |Cd| + 1) * R ^ 2 := by
        have : 1 ≤ R ^ 2 := one_le_pow₀ hR
        nlinarith [Real.sqrt_nonneg |Cd|]
      have h3 : 0 ≤ L ^ (-(39 / 1000 : ℝ)) := by positivity
      nlinarith
    · have : L ^ (1 / 10 ^ 4 * -(8 / 10) : ℝ) = L ^ (-(8 / 10 ^ 5 : ℝ)) := by norm_num
      rw [this]
      have h3 : 0 ≤ L ^ (-(8 / 10 ^ 5 : ℝ)) := by positivity
      linarith
  · obtain ⟨hCd, hLJ, hJ0, hJle⟩ := hc rfl
    subst hLJ
    simp only [ite_true]
    refine ⟨upsilonCont_mul_fCont_le hCd hL hh hJ0 hJle, ?_⟩
    unfold M4.fCont
    rw [← Real.rpow_mul hh0.le]
    calc h ^ (1 / 10 ^ 4 * -(8 / 10) : ℝ) ≤ (L / 2) ^ (1 / 10 ^ 4 * -(8 / 10) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hh (by norm_num)
      _ = L ^ (-(8 / 10 ^ 5 : ℝ)) * 2 ^ (8 / 10 ^ 5 : ℝ) := by
          rw [Real.div_rpow hL0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
          norm_num
      _ ≤ L ^ (-(8 / 10 ^ 5 : ℝ)) * 2 := by
          gcongr
          calc (2 : ℝ) ^ (8 / 10 ^ 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
      _ = 2 * L ^ (-(8 / 10 ^ 5 : ℝ)) := by ring

/-- The fraction `c_f = C_S q/(3|k|/4) + 2^{-3|k|/2}` of the damping of the Schatten test. -/
@[expose] noncomputable def schattenCf (CS : ℝ) (q k : ℕ) : ℝ :=
  CS * q / (3 / 4 * k) + Real.exp (-(3 / 4 * (k : ℝ) * (2 * Real.log 2)))

lemma schattenCf_nonneg {CS : ℝ} (hCS : 0 ≤ CS) (q k : ℕ) : 0 ≤ schattenCf CS q k := by
  unfold schattenCf
  positivity

/-- **`c_f ≤ 16⁻⁶/32`** for `|k| ≥ 32·16⁶ (4 C_S q/3 + 2)`. -/
lemma schattenCf_le {CS : ℝ} (hCS : 0 ≤ CS) {q k : ℕ} (hk : 32 * 16 ^ 6 * (4 * CS * q / 3 + 2) ≤ k) :
    schattenCf CS q k ≤ 1 / (32 * 16 ^ 6) := by
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have he : Real.exp (-(3 / 4 * (k : ℝ) * (2 * Real.log 2))) ≤ (4 / 3) / k := by
    have h1 := Real.add_one_le_exp (3 / 4 * (k : ℝ) * (2 * Real.log 2))
    rw [Real.exp_neg, le_div_iff₀ hk0]
    rw [inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith
  unfold schattenCf
  have h1 : CS * q / (3 / 4 * k) = (4 * CS * q / 3) / k := by field_simp
  rw [h1]
  calc (4 * CS * q / 3) / k + Real.exp (-(3 / 4 * (k : ℝ) * (2 * Real.log 2))) ≤
        (4 * CS * q / 3) / k + (4 / 3) / k := by gcongr
    _ ≤ (4 * CS * q / 3 + 2) / k := by
        rw [← add_div]
        gcongr
        linarith
    _ ≤ 1 / (32 * 16 ^ 6) := by
        rw [div_le_div_iff₀ hk0 (by norm_num)]
        nlinarith

/-- **The budget of part 3**: drift error, deviation and variance for large `L`. -/
lemma eventually_schatten_budget (C Cd : ℝ) : ∀ᶠ L in atTop, ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
    C * M3.lengthR L ν₀ ^ 201 * (2 * (Real.sqrt |Cd| + 1) * M3.lengthR L ν₀ ^ 2 * L ^ (-(39 / 1000 : ℝ))) *
        (2 * M3.lengthR L ν₀) ≤ 1 / (64 * 16 ^ 6) ∧
      2 * budgetX L ≤ 1 / (64 * 16 ^ 6) ∧
      ∀ M : ℕ, 1 ≤ M → 2 * (C * (M : ℝ)⁻¹ * M3.lengthR L ν₀ ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) *
        M3.lengthR L ν₀ ≤ budgetV M L := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_mul_rpow_le (4 * |C| * (Real.sqrt |Cd| + 1)) (a := 205 / 10 ^ 16 - 39 / 1000) (b := 0)
      (by norm_num) (ε := 1 / (64 * 16 ^ 6)) (by norm_num),
    eventually_mul_rpow_le 2 (a := -(5 / 10 ^ 6)) (b := 0) (by norm_num) (ε := 1 / (64 * 16 ^ 6)) (by norm_num),
    eventually_mul_rpow_le (4 * |C|) (a := 7 / 10 ^ 16 - 8 / 10 ^ 5) (b := -(6 / 10 ^ 5))
      (by norm_num) (ε := 1) (by norm_num)] with L hL2 h1 h2 h3
  intro ν₀ hν0 hν
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  set R := M3.lengthR L ν₀
  have hR0 : 0 ≤ R := by linarith
  have hpowR : ∀ k : ℕ, R ^ k ≤ L ^ ((k : ℝ) / 10 ^ 16) := by
    intro k
    calc R ^ k ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ k := pow_le_pow_left₀ hR0 hR k
      _ = L ^ ((k : ℝ) / 10 ^ 16) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  refine ⟨?_, ?_, fun M hM => ?_⟩
  · have e1 : C * R ^ 201 * (2 * (Real.sqrt |Cd| + 1) * R ^ 2 * L ^ (-(39 / 1000 : ℝ))) * (2 * R) =
        4 * C * (Real.sqrt |Cd| + 1) * (R ^ 204 * L ^ (-(39 / 1000 : ℝ))) := by ring
    have e2 : R ^ 204 * L ^ (-(39 / 1000 : ℝ)) ≤ L ^ (205 / 10 ^ 16 - 39 / 1000 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
      exact (hpowR 204).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    rw [e1]
    have hc : 0 ≤ 4 * |C| * (Real.sqrt |Cd| + 1) := by positivity
    have h0 : 0 ≤ (Real.sqrt |Cd| + 1) * (R ^ 204 * L ^ (-(39 / 1000 : ℝ))) := by positivity
    calc 4 * C * (Real.sqrt |Cd| + 1) * (R ^ 204 * L ^ (-(39 / 1000 : ℝ)))
        ≤ 4 * |C| * (Real.sqrt |Cd| + 1) * (R ^ 204 * L ^ (-(39 / 1000 : ℝ))) := by nlinarith [le_abs_self C]
      _ ≤ 4 * |C| * (Real.sqrt |Cd| + 1) * L ^ (205 / 10 ^ 16 - 39 / 1000 : ℝ) := mul_le_mul_of_nonneg_left e2 hc
      _ ≤ 1 / (64 * 16 ^ 6) * L ^ (0 : ℝ) := h1
      _ = 1 / (64 * 16 ^ 6) := by rw [Real.rpow_zero, mul_one]
  · unfold budgetX
    have := h2
    rw [Real.rpow_zero, mul_one] at this
    exact this
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have e1 : 2 * (C * (M : ℝ)⁻¹ * R ^ 6 * (2 * L ^ (-(8 / 10 ^ 5 : ℝ)))) * R =
        (M : ℝ)⁻¹ * (4 * C * (R ^ 7 * L ^ (-(8 / 10 ^ 5 : ℝ)))) := by ring
    have e2 : R ^ 7 * L ^ (-(8 / 10 ^ 5 : ℝ)) ≤ L ^ (7 / 10 ^ 16 - 8 / 10 ^ 5 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]
      gcongr
      exact (hpowR 7).trans_eq (by norm_num)
    rw [e1, budgetV]
    gcongr
    have h0 : 0 ≤ R ^ 7 * L ^ (-(8 / 10 ^ 5 : ℝ)) := by positivity
    calc 4 * C * (R ^ 7 * L ^ (-(8 / 10 ^ 5 : ℝ))) ≤ 4 * |C| * (R ^ 7 * L ^ (-(8 / 10 ^ 5 : ℝ))) := by
          nlinarith [le_abs_self C]
      _ ≤ 4 * |C| * L ^ (7 / 10 ^ 16 - 8 / 10 ^ 5 : ℝ) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ 1 * L ^ (-(6 / 10 ^ 5) : ℝ) := h3
      _ = L ^ (-(6 / 10 ^ 5 : ℝ)) := by rw [one_mul]

end QD.Persist
