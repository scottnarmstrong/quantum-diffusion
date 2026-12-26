module

public import QD.Proofs.Persist.Shared01Facts
public import QD.Proofs.Persist.FourthGood

/-!
# Persistence, the column part: Step 1 and the rates of Step 3

Proposition 8.11 (Step 1, (8.31): "`C(1 + C_w)²/(3|k|/4) ≤ 1/16`") and (Step 3:
"`υ𝖿^{1.05} + 𝖻𝖿 ≤ J^{-0.4}`"; with jumps `υ𝖿^{1.05} ≤ L^{-0.03}`, `𝖻𝖿 ≤ L^{-0.0099}`). `col_rates`: in both systems, at a time
with `h ≥ L/2` (and `h(s_J) ≤ h`, `L = J`, `C_d ≥ 1` for the continuation), `υ𝖿 ≤ (2√|C_d| + 2) L^{-1/50}` and
`𝖻𝖿 ≤ 2 L^{-0.0099}`; `column_margin`, `column_var_le`: the drift and bracket coefficients of `QD.Persist.column_ok` are at
most `(1/16)((3/4)|k| h̃² + h²) + C_max R^{201} Υ h²` and `C_max M⁻¹ R^{10} Υ' h²`; `eventually_col_var`: the variance budget;
`testU_pos_of_ok`: `U(ψ) ≥ R⁻¹ > 0` where the bounds hold.
-/

public section

open Filter
open scoped NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- `h^{-a} ≤ 2 L^{-a}` for `h ≥ L/2`, `0 ≤ a ≤ 1`. -/
lemma rpow_neg_le_of_half {L h a : ℝ} (hL : 0 < L) (hh : L / 2 ≤ h) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    h ^ (-a) ≤ 2 * L ^ (-a) := by
  have h1 : h ^ (-a) ≤ (L / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos (by positivity) hh (by linarith)
  have h2 : (L / 2) ^ (-a) = L ^ (-a) * (2 : ℝ) ^ a := by
    rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have h3 : (2 : ℝ) ^ a ≤ 2 := by
    calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ L ^ (-a) := by positivity
  rw [h2] at h1
  nlinarith

/-- `h^{1/2} h⁻¹ h^{10⁻⁴} = h^{-0.4999}` and `h^{-1/2} h^{10⁻⁴} = h^{-0.4999}`. -/
lemma hpow_combine {h : ℝ} (hh : 0 < h) :
    h ^ (1 / 2 : ℝ) * (h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ)) = h ^ (-(4999 / 10 ^ 4 : ℝ)) ∧
      h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 10 ^ 4 : ℝ) = h ^ (-(4999 / 10 ^ 4 : ℝ)) := by
  constructor
  · rw [← Real.rpow_neg_one, ← Real.rpow_add hh, ← Real.rpow_add hh]
    norm_num
  · rw [← Real.rpow_add hh]
    norm_num

/-- The continuation: `υ 𝖿 ≤ 2 √C_d L^{-1/50}` and `𝖻 𝖿 ≤ 2 L^{-0.0099}`. -/
lemma col_rates_cont {Cd L ν₀ h hJ : ℝ} (hL : 2 ≤ L) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1 / 10 ^ 16) (hCd : 1 ≤ Cd)
    (hh : L / 2 ≤ h) (hJ0 : 0 ≤ hJ) (hJle : hJ ≤ h) :
    M4.upsilonCont (M3.lengthR L ν₀) (M3.familyLength Cd M3.baseLengthExp L h hJ) h * M4.fCont h ≤
        2 * Real.sqrt Cd * L ^ (-(1 / 50 : ℝ)) ∧
      M4.bCont L h * M4.fCont h ≤ 2 * L ^ (-(99 / 10 ^ 4 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  set R := M3.lengthR L ν₀
  set hd := M3.familyLength Cd M3.baseLengthExp L h hJ
  have hd0 : 0 ≤ hd := (mul_nonneg (by linarith) hh0.le).trans (le_familyLength hh0.le)
  have hdle : hd ≤ Cd * L ^ (1 / 10 ^ 8 : ℝ) * h :=
    familyLength_le hCd hL1 (by unfold M3.baseLengthExp; norm_num) hh0 hJ0 hJle
  have hneg := rpow_neg_le_of_half (a := 4999 / 10 ^ 4) hL0 hh (by norm_num) (by norm_num)
  obtain ⟨hc1, hc2⟩ := hpow_combine hh0
  refine ⟨?_, ?_⟩
  · have hsq : hd ^ (1 / 2 : ℝ) ≤ Real.sqrt Cd * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) * h ^ (1 / 2 : ℝ) := by
      calc hd ^ (1 / 2 : ℝ) ≤ (Cd * L ^ (1 / 10 ^ 8 : ℝ) * h) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hd0 hdle (by norm_num)
        _ = Real.sqrt Cd * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) * h ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) hh0.le, Real.mul_rpow (by linarith) (by positivity),
              ← Real.rpow_mul hL0.le, Real.sqrt_eq_rpow]
    have hR2 : R ^ 2 ≤ L ^ (2 / 10 ^ 16 : ℝ) := by
      calc R ^ 2 ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hR 2
        _ = L ^ (2 / 10 ^ 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have hexp : L ^ (2 / 10 ^ 16 : ℝ) * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) * L ^ (-(4999 / 10 ^ 4 : ℝ)) ≤
        L ^ (-(1 / 50 : ℝ)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hs0 : 0 ≤ Real.sqrt Cd := Real.sqrt_nonneg _
    have hfac : 0 ≤ h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ) := by positivity
    calc M4.upsilonCont R hd h * M4.fCont h = R ^ 2 * hd ^ (1 / 2 : ℝ) * (h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ)) := by
          unfold M4.upsilonCont M4.fCont; ring
      _ ≤ R ^ 2 * (Real.sqrt Cd * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) * h ^ (1 / 2 : ℝ)) *
          (h⁻¹ * h ^ (1 / 10 ^ 4 : ℝ)) := by gcongr
      _ = R ^ 2 * Real.sqrt Cd * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) * h ^ (-(4999 / 10 ^ 4 : ℝ)) := by
          rw [← hc1]; ring
      _ ≤ L ^ (2 / 10 ^ 16 : ℝ) * Real.sqrt Cd * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) *
          (2 * L ^ (-(4999 / 10 ^ 4 : ℝ))) := by gcongr
      _ = 2 * Real.sqrt Cd * (L ^ (2 / 10 ^ 16 : ℝ) * L ^ ((1 / 10 ^ 8 : ℝ) * (1 / 2)) *
          L ^ (-(4999 / 10 ^ 4 : ℝ))) := by ring
      _ ≤ 2 * Real.sqrt Cd * L ^ (-(1 / 50 : ℝ)) := by gcongr
  · have hexp : L ^ (1 / 10 ^ 4 : ℝ) * L ^ (-(4999 / 10 ^ 4 : ℝ)) ≤ L ^ (-(99 / 10 ^ 4 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc M4.bCont L h * M4.fCont h = L ^ (1 / 10 ^ 4 : ℝ) * (h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 10 ^ 4 : ℝ)) := by
          unfold M4.bCont M4.fCont; ring
      _ = L ^ (1 / 10 ^ 4 : ℝ) * h ^ (-(4999 / 10 ^ 4 : ℝ)) := by rw [hc2]
      _ ≤ L ^ (1 / 10 ^ 4 : ℝ) * (2 * L ^ (-(4999 / 10 ^ 4 : ℝ))) := by gcongr
      _ = 2 * (L ^ (1 / 10 ^ 4 : ℝ) * L ^ (-(4999 / 10 ^ 4 : ℝ))) := by ring
      _ ≤ 2 * L ^ (-(99 / 10 ^ 4 : ℝ)) := by gcongr

/-- **The rates of Step 3** in both systems. -/
lemma col_rates {cont : Bool} {Cd L J ν₀ h hJ : ℝ} (hL : 2 ≤ L) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 1 / 10 ^ 16)
    (hLJ : cont = true → L = J) (hCd : cont = true → 1 ≤ Cd) (hh : L / 2 ≤ h) (hJ0 : cont = true → 0 ≤ hJ)
    (hJle : cont = true → hJ ≤ h) :
    let υ := if cont then M4.upsilonCont (M3.lengthR L ν₀) (M3.familyLength Cd M3.baseLengthExp J h hJ) h
      else M4.upsilonJump L
    let fF := if cont then M4.fCont h else M4.fJump L
    let bb := if cont then M4.bCont J h else M4.bJump L
    0 ≤ υ * fF ∧ υ * fF ≤ (2 * Real.sqrt |Cd| + 2) * L ^ (-(1 / 50 : ℝ)) ∧ 0 ≤ bb * fF ∧
      bb * fF ≤ 2 * L ^ (-(99 / 10 ^ 4 : ℝ)) := by
  intro υ fF bb
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh0 : 0 < h := by linarith
  have hp : 0 ≤ L ^ (-(1 / 50 : ℝ)) := by positivity
  cases cont
  · simp only [υ, fF, bb, Bool.false_eq_true, ↓reduceIte, M4.upsilonJump, M4.fJump, M4.bJump]
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · calc L ^ (-(4 / 100 : ℝ) + 1 / 10 ^ 4) ≤ L ^ (-(1 / 50 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ ≤ (2 * Real.sqrt |Cd| + 2) * L ^ (-(1 / 50 : ℝ)) :=
            le_mul_of_one_le_left hp (by linarith [Real.sqrt_nonneg |Cd|])
    · calc L ^ (-(1 / 100 : ℝ) + 1 / 10 ^ 4) = L ^ (-(99 / 10 ^ 4 : ℝ)) := by norm_num
        _ ≤ 2 * L ^ (-(99 / 10 ^ 4 : ℝ)) := le_mul_of_one_le_left (by positivity) (by norm_num)
  · obtain rfl := hLJ rfl
    have hCd1 := hCd rfl
    obtain ⟨r1, r2⟩ := col_rates_cont hL hν0 hν hCd1 hh (hJ0 rfl) (hJle rfl)
    have hd0 : 0 ≤ M3.familyLength Cd M3.baseLengthExp L h hJ :=
      (mul_nonneg (by linarith) hh0.le).trans (le_familyLength hh0.le)
    simp only [υ, fF, bb, ↓reduceIte]
    refine ⟨?_, ?_, ?_, r2⟩
    · unfold M4.upsilonCont M4.fCont
      have := Real.rpow_nonneg hd0 (1 / 2 : ℝ)
      positivity
    · refine r1.trans ?_
      rw [abs_of_pos (by linarith)]
      gcongr
      linarith
    · unfold M4.bCont M4.fCont
      positivity

/-- **Step 1 for the column test**: the drift coefficient of `column_ok`. -/
lemma column_margin {C Cw q Cq Cmax R υ fF Υ htf h : ℝ} (hq : 64 * C * (1 + Cw) ^ 2 / 3 ≤ q)
    (hCq0 : 0 ≤ Cq) (hCq : Cq ≤ Cmax) (hR : 0 ≤ R) (h0 : 0 ≤ υ * fF) (h1 : υ * fF ≤ Υ) :
    C * (1 + Cw) ^ 2 * htf ^ 2 + Cq * R ^ 201 * υ * fF * h ^ 2 ≤
      1 / 16 * (3 / 4 * q * htf ^ 2 + h ^ 2) + Cmax * R ^ 201 * Υ * h ^ 2 := by
  have e1 : C * (1 + Cw) ^ 2 ≤ 1 / 16 * (3 / 4 * q) := by linarith
  have e1' : C * (1 + Cw) ^ 2 * htf ^ 2 ≤ 1 / 16 * (3 / 4 * q) * htf ^ 2 :=
    mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
  have hΥ : 0 ≤ Υ := h0.trans h1
  have e2 : Cq * R ^ 201 * υ * fF * h ^ 2 ≤ Cmax * R ^ 201 * Υ * h ^ 2 := by
    rw [show Cq * R ^ 201 * υ * fF * h ^ 2 = Cq * R ^ 201 * (υ * fF) * h ^ 2 by ring]
    gcongr
    exact mul_nonneg (hCq0.trans hCq) (pow_nonneg hR _)
  nlinarith [sq_nonneg h]

/-- The bracket coefficient of `column_ok`. -/
lemma column_var_le {Cq Cmax Mi R bb fF Υ h : ℝ} (hCq0 : 0 ≤ Cq) (hCq : Cq ≤ Cmax) (hMi : 0 ≤ Mi) (hR : 0 ≤ R)
    (h0 : 0 ≤ bb * fF) (h1 : bb * fF ≤ Υ) :
    Cq * Mi * R ^ 10 * bb * fF * h ^ 2 ≤ Cmax * Mi * R ^ 10 * Υ * h ^ 2 := by
  rw [show Cq * Mi * R ^ 10 * bb * fF * h ^ 2 = Cq * Mi * R ^ 10 * (bb * fF) * h ^ 2 by ring]
  have hΥ : 0 ≤ Υ := h0.trans h1
  gcongr
  exact mul_nonneg (mul_nonneg (hCq0.trans hCq) hMi) (pow_nonneg hR _)

/-- **The variance budget of the column test**: `2 (C_max M⁻¹ R^{10} · 2L^{-0.0099}) R ≤ M⁻¹ L^{-6·10⁻⁵}`. -/
lemma eventually_col_var (Cmax : ℝ) : ∀ᶠ L in atTop, ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ M : ℕ, 1 ≤ M →
    2 * (Cmax * (M : ℝ)⁻¹ * M3.lengthR L ν₀ ^ 10 * (2 * L ^ (-(99 / 10 ^ 4 : ℝ)))) * M3.lengthR L ν₀ ≤
      budgetV M L := by
  filter_upwards [eventually_ge_atTop 1, eventually_mul_rpow_le (4 * |Cmax|) (a := 11 / 10 ^ 16 - 99 / 10 ^ 4)
    (b := -(6 / 10 ^ 5)) (by norm_num) (ε := 1) one_pos] with L hL1 hb ν₀ hν0 hν M hM
  have hL0 : 0 < L := by linarith
  obtain ⟨hR1, hR⟩ := lengthR_bounds hL1 hν0 hν
  set R := M3.lengthR L ν₀
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hR11 : R ^ 11 ≤ L ^ (11 / 10 ^ 16 : ℝ) := by
    calc R ^ 11 ≤ (L ^ (1 / 10 ^ 16 : ℝ)) ^ 11 := pow_le_pow_left₀ (by linarith) hR 11
      _ = L ^ (11 / 10 ^ 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have e1 : 2 * (Cmax * (M : ℝ)⁻¹ * R ^ 10 * (2 * L ^ (-(99 / 10 ^ 4 : ℝ)))) * R =
      (M : ℝ)⁻¹ * (4 * Cmax * (R ^ 11 * L ^ (-(99 / 10 ^ 4 : ℝ)))) := by ring
  rw [e1, budgetV]
  gcongr
  have e2 : R ^ 11 * L ^ (-(99 / 10 ^ 4 : ℝ)) ≤ L ^ (11 / 10 ^ 16 - 99 / 10 ^ 4 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hL0]
    gcongr
  have h0 : 0 ≤ R ^ 11 * L ^ (-(99 / 10 ^ 4 : ℝ)) := by positivity
  calc 4 * Cmax * (R ^ 11 * L ^ (-(99 / 10 ^ 4 : ℝ))) ≤ 4 * |Cmax| * (R ^ 11 * L ^ (-(99 / 10 ^ 4 : ℝ))) := by
        have := le_abs_self Cmax
        nlinarith
    _ ≤ 4 * |Cmax| * L ^ (11 / 10 ^ 16 - 99 / 10 ^ 4 : ℝ) := by gcongr
    _ ≤ 1 * L ^ (-(6 / 10 ^ 5) : ℝ) := hb
    _ = L ^ (-(6 / 10 ^ 5 : ℝ)) := one_mul _

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `U(ψ) ≥ R⁻¹ > 0` at a unit vector, where the bounds hold. -/
lemma testU_pos_of_ok {cont : Bool} {n : ℕ} {L R ε₂ η : ℝ} {m z : ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {sIn sFin : ℝ≥0}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ}
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ} {t : ℝ}
    (hok : okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t) (hR : 0 < R) (x₀ : Λ)
    {ψ : EuclideanSpace ℂ (Fin M)} (hψ : ‖ψ‖ = 1) : 0 < M4.testU G₀ x₀ ψ.ofLp := by
  obtain ⟨hlo, hhi, -⟩ := hok.2.1.2.2 x₀
  rw [testU_eq_quadRe]
  exact lt_of_lt_of_le (inv_pos.2 hR) ((quad_net_hyps hR hlo hhi).1 ψ hψ)

end QD.Persist
