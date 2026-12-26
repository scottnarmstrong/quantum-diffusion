module

public import QD.Defs.M4.Tests
public import QD.Defs.M3.Columns
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Persistence: the size of the fourth-power parameter (Step 3)

Proposition 8.11 (Step 3: "`h_d ≤ C_d J^{10⁻⁸} h` gives `υ ≤ R² C_d^{1/2} J^{10⁻⁸/2} h^{-1/2}`", "With
jumps, `υ^{1/2} = L^{-0.02}`"; "Since `R = L^{ν₀}` with `ν₀ ≤ 10⁻¹⁶`"). `lengthR_bounds`: `1 ≤ R ≤ L^{10⁻¹⁶}`; `familyLength_le`,
`le_familyLength`: `C h ≤ h_d ≤ C J^a h` when `h(s_J) ≤ h`; **`upsilonCont_le`**: `υ ≤ 2 C_d L^{-2/5}` for the continuation at a
time with `h ≥ L/2` and `h(s_J) ≤ h` (`L = J`); `eventually_mul_rpow_le`: `C L^a ≤ ε L^b` for large `L` when `a < b`.
-/

public section

open Filter

namespace QD.Persist

/-- `1 ≤ R ≤ L^{10⁻¹⁶}`. -/
lemma lengthR_bounds {L ν₀ : ℝ} (hL : 1 ≤ L) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1 / 10 ^ 16) :
    1 ≤ M3.lengthR L ν₀ ∧ M3.lengthR L ν₀ ≤ L ^ (1 / 10 ^ 16 : ℝ) :=
  ⟨Real.one_le_rpow hL hν0.le, Real.rpow_le_rpow_of_exponent_le hL hν⟩

/-- `h_d ≤ C J^a h` when `h(s_J) ≤ h`. -/
lemma familyLength_le {C a J h hJ : ℝ} (hC : 1 ≤ C) (hJ1 : 1 ≤ J) (ha : 0 ≤ a) (hh : 0 < h) (hJ0 : 0 ≤ hJ)
    (hJle : hJ ≤ h) : M3.familyLength C a J h hJ ≤ C * J ^ a * h := by
  unfold M3.familyLength
  have hq0 : 0 ≤ (hJ / h) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (div_nonneg hJ0 hh.le) _
  have h1 : (hJ / h) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hJ0 hh.le) ((div_le_one hh).2 hJle) (by norm_num)
  have hJa : 1 ≤ J ^ a := Real.one_le_rpow hJ1 ha
  have hm : max C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) ≤ C * J ^ a :=
    max_le (le_mul_of_one_le_right (by linarith) hJa) (by nlinarith)
  calc h * max C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) ≤ h * (C * J ^ a) := mul_le_mul_of_nonneg_left hm hh.le
    _ = C * J ^ a * h := by ring

/-- `C h ≤ h_d`. -/
lemma le_familyLength {C a J h hJ : ℝ} (hh : 0 ≤ h) : C * h ≤ M3.familyLength C a J h hJ := by
  unfold M3.familyLength
  rw [mul_comm C h]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh

/-- **The fourth-power parameter of the continuation**: `υ ≤ 2 C_d L^{-2/5}` at a time with `h ≥ L/2`, `h(s_J) ≤ h`. -/
lemma upsilonCont_le {Cd L ν₀ h hJ : ℝ} (hCd : 1 ≤ Cd) (hL : 2 ≤ L) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1 / 10 ^ 16)
    (hh : L / 2 ≤ h) (hJ0 : 0 ≤ hJ) (hJle : hJ ≤ h) :
    M4.upsilonCont (M3.lengthR L ν₀) (M3.familyLength Cd M3.baseLengthExp L h hJ) h ≤ 2 * Cd * L ^ (-(2 / 5 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  set R := M3.lengthR L ν₀
  set hd := M3.familyLength Cd M3.baseLengthExp L h hJ
  have hd0 : 0 ≤ hd := (mul_nonneg (by linarith) hh0.le).trans (le_familyLength hh0.le)
  have hdle : hd ≤ Cd * L ^ (1 / 10 ^ 8 : ℝ) * h :=
    familyLength_le hCd hL1 (by unfold M3.baseLengthExp; norm_num) hh0 hJ0 hJle
  have hυ0 : 0 ≤ M4.upsilonCont R hd h := by
    unfold M4.upsilonCont
    have : 0 ≤ hd ^ (1 / 2 : ℝ) := Real.rpow_nonneg hd0 _
    positivity
  have hrhs0 : 0 ≤ 2 * Cd * L ^ (-(2 / 5 : ℝ)) := by positivity
  refine (pow_le_pow_iff_left₀ hυ0 hrhs0 two_ne_zero).1 ?_
  have hsq : (hd ^ (1 / 2 : ℝ)) ^ 2 = hd := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
    norm_num
  have hlhs : M4.upsilonCont R hd h ^ 2 = R ^ 4 * hd * (h ^ 2)⁻¹ := by
    unfold M4.upsilonCont
    rw [mul_pow, mul_pow, hsq, inv_pow]
    ring
  rw [hlhs]
  -- `R⁴ h_d / h² ≤ L^{4·10⁻¹⁶} C_d L^{10⁻⁸} / h ≤ 2 C_d L^{4·10⁻¹⁶ + 10⁻⁸ - 1}`
  have hR4 : R ^ 4 ≤ L ^ (4 / 10 ^ 16 : ℝ) := by
    calc R ^ 4 ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) hR 4
      _ = L ^ (4 / 10 ^ 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hhinv : h⁻¹ ≤ 2 * L⁻¹ := by
    rw [inv_le_comm₀ hh0 (by positivity), mul_inv, inv_inv]
    linarith
  have hstep : R ^ 4 * hd * (h ^ 2)⁻¹ ≤ L ^ (4 / 10 ^ 16 : ℝ) * (Cd * L ^ (1 / 10 ^ 8 : ℝ)) * (2 * L⁻¹) := by
    have e1 : R ^ 4 * hd * (h ^ 2)⁻¹ ≤ R ^ 4 * (Cd * L ^ (1 / 10 ^ 8 : ℝ) * h) * (h ^ 2)⁻¹ := by gcongr
    have e2 : R ^ 4 * (Cd * L ^ (1 / 10 ^ 8 : ℝ) * h) * (h ^ 2)⁻¹ = R ^ 4 * (Cd * L ^ (1 / 10 ^ 8 : ℝ)) * h⁻¹ := by
      field_simp
    rw [e2] at e1
    refine e1.trans ?_
    have hCL : 0 ≤ Cd * L ^ (1 / 10 ^ 8 : ℝ) := by positivity
    gcongr
  refine hstep.trans ?_
  have hpow : L ^ (4 / 10 ^ 16 : ℝ) * L ^ (1 / 10 ^ 8 : ℝ) * L⁻¹ ≤ L ^ (-(4 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hpow2 : (L ^ (-(2 / 5 : ℝ))) ^ 2 = L ^ (-(4 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hP : 0 ≤ L ^ (4 / 10 ^ 16 : ℝ) * L ^ (1 / 10 ^ 8 : ℝ) * L⁻¹ := by positivity
  calc L ^ (4 / 10 ^ 16 : ℝ) * (Cd * L ^ (1 / 10 ^ 8 : ℝ)) * (2 * L⁻¹)
        = 2 * Cd * (L ^ (4 / 10 ^ 16 : ℝ) * L ^ (1 / 10 ^ 8 : ℝ) * L⁻¹) := by ring
    _ ≤ 2 * Cd * L ^ (-(4 / 5 : ℝ)) := by gcongr
    _ ≤ (2 * Cd) ^ 2 * L ^ (-(4 / 5 : ℝ)) := by
        have : 2 * Cd ≤ (2 * Cd) ^ 2 := by nlinarith
        gcongr
    _ = (2 * Cd * L ^ (-(2 / 5 : ℝ))) ^ 2 := by rw [mul_pow (2 * Cd), hpow2]

/-- **Small powers**: `C L^a ≤ ε L^b` for large `L` when `a < b`, `ε > 0`. -/
lemma eventually_mul_rpow_le (C : ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ L in atTop, C * L ^ a ≤ ε * L ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (|C| / ε), eventually_gt_atTop 0]
    with L hL hL0
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 a
  have hb : L ^ b = L ^ (b - a) * L ^ a := by rw [← Real.rpow_add hL0]; ring_nf
  rw [hb]
  have h1 : |C| ≤ ε * L ^ (b - a) := by rwa [div_le_iff₀' hε] at hL
  calc C * L ^ a ≤ |C| * L ^ a := mul_le_mul_of_nonneg_right (le_abs_self C) hLa.le
    _ ≤ ε * L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right h1 hLa.le
    _ = ε * (L ^ (b - a) * L ^ a) := by ring

end QD.Persist
