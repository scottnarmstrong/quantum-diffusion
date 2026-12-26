module

public import QD.Proofs.Persist.Parts
public import QD.Proofs.Persist.Shared01Facts

/-!
# Persistence, the fourth-power part: Step 1 and the fourth-power parameter

Proposition 8.11 (Step 1, (8.31): "`C(ε₂ + (1 + C_w) C_d^{-2/5})/(3/8) ≤ 1/16`") and  
(Step 3: `υ^{1/2} ≤ J^{-0.2}`, `= L^{-0.02}` with jumps). `fourth_margin`: with `ε₂ ≤ 3/(256C)` and
`C_d ≥ (256C(1 + C_w)/3)^{5/2}`, the drift coefficient of `QD.Persist.fourth_ok` is at most `(1/16)(3/8)h² + C R^{155} Υ h²`
when `υ^{1/2} ≤ Υ` (`h_d/h ≥ C_d`); `upsilon_half_le`: `υ^{1/2} ≤ √D L^{-1/50}`, `D = 2|C_d| + 1`, in both systems at a time
with `h ≥ L/2` and `h(s_J) ≤ h`; `testPart_zero_iff`: part `0` of the tests is `QD.Persist.FourthAll` with `fourthThr`.
-/

public section

open scoped NNReal

namespace QD.Persist

/-- `C(1 + C_w)(h_d/h)^{-2/5} ≤ 3/256` when `h_d/h ≥ C_d ≥ (256C(1 + C_w)/3)^{5/2}`. -/
lemma fourth_cd_term {C Cw Cd hd h : ℝ} (hC : 0 < C) (hCw : 1 ≤ Cw)
    (hCd : (256 * C * (1 + Cw) / 3) ^ (5 / 2 : ℝ) ≤ Cd) (hdh : Cd * h ≤ hd) (hh : 0 < h) :
    C * (1 + Cw) * (hd / h) ^ (-(2 / 5 : ℝ)) ≤ 3 / 256 := by
  set X := 256 * C * (1 + Cw) / 3 with hX
  have hX0 : 0 < X := by positivity
  have hCd0 : 0 < Cd := lt_of_lt_of_le (by positivity) hCd
  have h1 : Cd ≤ hd / h := by rw [le_div_iff₀ hh]; exact hdh
  have h2 : (hd / h) ^ (-(2 / 5 : ℝ)) ≤ Cd ^ (-(2 / 5 : ℝ)) := Real.rpow_le_rpow_of_nonpos hCd0 h1 (by norm_num)
  have h3 : Cd ^ (-(2 / 5 : ℝ)) ≤ (X ^ (5 / 2 : ℝ)) ^ (-(2 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hCd (by norm_num)
  have h4 : (X ^ (5 / 2 : ℝ)) ^ (-(2 / 5 : ℝ)) = X⁻¹ := by
    rw [← Real.rpow_mul hX0.le]
    norm_num [Real.rpow_neg_one]
  have hc0 : 0 ≤ C * (1 + Cw) := by positivity
  calc C * (1 + Cw) * (hd / h) ^ (-(2 / 5 : ℝ)) ≤ C * (1 + Cw) * X⁻¹ := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left (h2.trans h3) hc0
    _ = 3 / 256 := by rw [hX]; field_simp

/-- **Step 1 for the fourth-power test**: the drift coefficient of `fourth_ok` is at most `(1/16)(3/8)h² + C R^{155} Υ h²`. -/
lemma fourth_margin {C ε₂ Cw Cd hd h R υ Υ : ℝ} (cont : Bool) (hC : 0 < C) (hε : ε₂ ≤ 3 / (256 * C))
    (hCw : 1 ≤ Cw) (hCd : cont = true → (256 * C * (1 + Cw) / 3) ^ (5 / 2 : ℝ) ≤ Cd)
    (hdh : cont = true → Cd * h ≤ hd) (hh : 0 < h) (hR : 0 ≤ R) (hυ : υ ^ (1 / 2 : ℝ) ≤ Υ) :
    C * ε₂ * h ^ 2 + (if cont then C * (1 + Cw) * (hd / h) ^ (-(2 / 5 : ℝ)) * h ^ 2 else 0) +
        C * R ^ 155 * υ ^ (1 / 2 : ℝ) * h ^ 2 ≤ 1 / 16 * (3 / 8 * h ^ 2) + C * R ^ 155 * Υ * h ^ 2 := by
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have e1 : C * ε₂ ≤ 3 / 256 := by
    rw [le_div_iff₀ (by positivity)] at hε
    linarith
  have e2 : (if cont then C * (1 + Cw) * (hd / h) ^ (-(2 / 5 : ℝ)) * h ^ 2 else 0) ≤ 3 / 256 * h ^ 2 := by
    cases cont
    · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_right (fourth_cd_term hC hCw (hCd rfl) (hdh rfl) hh) hh2
  have e3 : C * R ^ 155 * υ ^ (1 / 2 : ℝ) * h ^ 2 ≤ C * R ^ 155 * Υ * h ^ 2 := by
    have : 0 ≤ C * R ^ 155 := by positivity
    gcongr
  have e4 : C * ε₂ * h ^ 2 ≤ 3 / 256 * h ^ 2 := mul_le_mul_of_nonneg_right e1 hh2
  linarith

/-- **The fourth-power parameter**: `υ ≥ 0` and `υ^{1/2} ≤ √D L^{-1/50}`, `D = 2|C_d| + 1`, in both systems. -/
lemma upsilon_half_le {cont : Bool} {Cd L J ν₀ h hJ : ℝ} (hL : 2 ≤ L) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1 / 10 ^ 16)
    (hLJ : cont = true → L = J) (hCd : cont = true → 1 ≤ Cd) (hh : L / 2 ≤ h) (hJ0 : cont = true → 0 ≤ hJ)
    (hJle : cont = true → hJ ≤ h) :
    let υ := if cont then M4.upsilonCont (M3.lengthR L ν₀) (M3.familyLength Cd M3.baseLengthExp J h hJ) h
      else M4.upsilonJump L
    0 ≤ υ ∧ υ ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * |Cd| + 1) * L ^ (-(1 / 50 : ℝ)) := by
  intro υ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hD : 0 ≤ 2 * |Cd| + 1 := by positivity
  have hb := upsilon_le_budget (Cd := Cd) hL1
  have hgoal : ∀ y : ℝ, 0 ≤ y → y ≤ (2 * |Cd| + 1) * L ^ (-(1 / 25 : ℝ)) →
      y ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * |Cd| + 1) * L ^ (-(1 / 50 : ℝ)) := fun y hy0 hy => by
    rw [← sqrt_rpow_budget hD hL0]
    exact Real.rpow_le_rpow hy0 hy (by norm_num)
  cases cont
  · have e : υ = L ^ (-(1 / 25 : ℝ)) := by
      simp only [υ, Bool.false_eq_true, ↓reduceIte, M4.upsilonJump]
      norm_num
    rw [e]
    have h0 : 0 ≤ L ^ (-(1 / 25 : ℝ)) := by positivity
    exact ⟨h0, hgoal _ h0 hb.2⟩
  · obtain rfl := hLJ rfl
    have hh0 : 0 < h := by linarith
    have hd0 : 0 ≤ M3.familyLength Cd M3.baseLengthExp L h hJ :=
      (mul_nonneg (by linarith [hCd rfl]) hh0.le).trans (le_familyLength hh0.le)
    have h0 : 0 ≤ υ := by
      simp only [υ, ↓reduceIte, M4.upsilonCont]
      have := Real.rpow_nonneg hd0 (1 / 2 : ℝ)
      positivity
    have h1 : υ ≤ 2 * Cd * L ^ (-(2 / 5 : ℝ)) := upsilonCont_le (hCd rfl) hL hν0 hν hh (hJ0 rfl) (hJle rfl)
    exact ⟨h0, hgoal _ h0 (h1.trans hb.1)⟩

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Part `0` of the tests** is the fourth-power part with the threshold `fourthThr`. -/
lemma testPart_zero_iff {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} :
    TestPart 0 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm ↔
      FourthAll θ (fourthThr cont L (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - t) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - t) η)) G₀ G := by
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ↓reduceIte, fourthThr_false]
  · simp only [TestPart, OrbPart, ↓reduceIte, fourthThr_true]

end QD.Persist
