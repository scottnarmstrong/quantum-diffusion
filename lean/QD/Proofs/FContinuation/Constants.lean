module

public import QD.Defs.M1.Shifted
public import QD.Defs.M3.Families
public import QD.Defs.M4.Tests
public import QD.Defs.Setting.Lengths
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 11.5: the numerical constants of the (Step 1) and (the final count). The deterministic bound
`υ ≤ ῡ` of
(7.15) with `ῡ = R² (max(C_d, J^{10⁻⁸}))^{1/2} h₀^{-1/2}` (the base family only), the change of a block
`C R^{200} ῡ (1 + √(w/M)) ≤ J^{0.00003}` times `h₀^{-1/2}` with `w = J^{0.00005}` (part (a)), the size bound
(11.16), and the sum of the failure probabilities `C exp(C R - c J^{0.00005}) ≤ exp(-J^{0.00004})`.
-/

@[expose] public section

open Real

namespace QD.FContinuation

/-- A positive power of a large `J` exceeds any constant. -/
lemma exists_le_rpow (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → K ≤ J ^ δ := by
  refine ⟨max 1 (|K| ^ (1 / δ)), le_max_left _ _, fun J hJ => ?_⟩
  calc K ≤ |K| := le_abs_self K
    _ = (|K| ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (abs_nonneg K), one_div_mul_cancel hδ.ne', Real.rpow_one]
    _ ≤ J ^ δ := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hJ) hδ.le

lemma ten_rpow_neg_sixteen : (10 : ℝ) ^ (-16 : ℝ) = 1 / 10 ^ 16 := by
  rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- `R^k = J^{k ν₀} ≤ J^e` for `k ν₀ ≤ e`. -/
lemma rpow_pow_le {J ν₀ e : ℝ} (hJ : 1 ≤ J) (k : ℕ) (hk : k * ν₀ ≤ e) : (J ^ ν₀) ^ k ≤ J ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)

/-- `√(J^a) = J^{a/2}`. -/
lemma sqrt_rpow {J : ℝ} (hJ : 0 ≤ J) (a : ℝ) : √(J ^ a) = J ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJ]
  ring_nf

/-- `max(C_d, J^a) ≤ (C_d + 1) J^a` for `J ≥ 1`, `a ≥ 0`. -/
lemma max_le_mul {Cd J a : ℝ} (hCd : 0 ≤ Cd) (hJ : 1 ≤ J) (ha : 0 ≤ a) : max Cd (J ^ a) ≤ (Cd + 1) * J ^ a := by
  have h1 : 1 ≤ J ^ a := Real.one_le_rpow hJ ha
  refine max_le ?_ ?_ <;> nlinarith

/-- **(7.15)**: on an interval where `h ≥ h₀ ≥ h_J > 0`, the parameter of the base family is at most
`R² (max(C_d, J^a))^{1/2} h₀^{-1/2}`. -/
lemma upsilonCont_le {R Cd a J h h₀ hJ : ℝ} (hCd : 0 ≤ Cd) (hJ0 : 0 < J) (hJpos : 0 < hJ)
    (hJh : hJ ≤ h) (h₀pos : 0 < h₀) (h₀h : h₀ ≤ h) :
    M4.upsilonCont R (M3.familyLength Cd a J h hJ) h ≤ R ^ 2 * √(max Cd (J ^ a)) * h₀ ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < h := h₀pos.trans_le h₀h
  have hq : hJ / h ≤ 1 := (div_le_one hpos).2 hJh
  have hq0 : 0 ≤ hJ / h := div_nonneg hJpos.le hpos.le
  have hJa : 0 < J ^ a := Real.rpow_pos_of_pos hJ0 a
  have hmax : max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) ≤ max Cd (J ^ a) := by
    refine max_le_max le_rfl ?_
    have : (hJ / h) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hq0 hq (by norm_num)
    nlinarith
  have hm0 : 0 ≤ max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) := le_max_of_le_left hCd
  unfold M4.upsilonCont M3.familyLength
  rw [Real.mul_rpow hpos.le hm0, ← Real.sqrt_eq_rpow (max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)))]
  have e1 : h ^ (1 / 2 : ℝ) * h⁻¹ = h ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
    norm_num
  have e2 : h ^ (-(1 / 2 : ℝ)) ≤ h₀ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h₀pos h₀h (by norm_num)
  have hs : √(max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) ≤ √(max Cd (J ^ a)) := Real.sqrt_le_sqrt hmax
  have hh : 0 ≤ h ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
  calc R ^ 2 * (h ^ (1 / 2 : ℝ) * √(max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)))) * h⁻¹
      = R ^ 2 * √(max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) * (h ^ (1 / 2 : ℝ) * h⁻¹) := by ring
    _ = R ^ 2 * √(max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) * h ^ (-(1 / 2 : ℝ)) := by rw [e1]
    _ ≤ R ^ 2 * √(max Cd (J ^ a)) * h₀ ^ (-(1 / 2 : ℝ)) := by
        gcongr

/-- The factor of part (a): `C R^{200} R² (max(C_d, J^{10⁻⁸}))^{1/2} (1 + √(w/M)) ≤ J^{0.00003}` for large `J`, with
`R = J^{ν₀}`, `ν₀ ≤ 10⁻¹⁶`, `w = J^{0.00005}` and `M ≥ 1`. -/
lemma block_factor {C Cd : ℝ} (hC : 0 ≤ C) (hCd : 0 ≤ Cd) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ M : ℕ, 1 ≤ M →
      C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp))) * (1 + √(J ^ (0.00005 : ℝ) / M)) ≤
        J ^ (0.00003 : ℝ) := by
  obtain ⟨J₀, hJ₀, hK⟩ := exists_le_rpow (2 * C * √(Cd + 1)) (δ := 0.00003 - (0.000025 + 5 / 10 ^ 9 + 1 / 10 ^ 13))
    (by norm_num)
  refine ⟨J₀, hJ₀, fun J hJ ν₀ hν₀ hν₁ M hM => ?_⟩
  have hJ1 : 1 ≤ J := hJ₀.trans hJ
  have hJ0 : 0 < J := by linarith
  rw [ten_rpow_neg_sixteen] at hν₁
  have hR : (J ^ ν₀) ^ 200 * (J ^ ν₀) ^ 2 ≤ J ^ (1 / 10 ^ 13 : ℝ) := by
    rw [← pow_add]
    exact rpow_pow_le hJ1 _ (by push_cast; nlinarith)
  have hb : M3.baseLengthExp = 1 / 10 ^ 8 := rfl
  have hsq : √(max Cd (J ^ M3.baseLengthExp)) ≤ √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
    calc √(max Cd (J ^ M3.baseLengthExp)) ≤ √((Cd + 1) * J ^ M3.baseLengthExp) :=
          Real.sqrt_le_sqrt (max_le_mul hCd hJ1 (by rw [hb]; norm_num))
      _ = √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
          rw [Real.sqrt_mul (by linarith), sqrt_rpow hJ0.le, hb]
          norm_num
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hw : 1 + √(J ^ (0.00005 : ℝ) / M) ≤ 2 * J ^ (0.000025 : ℝ) := by
    have h1 : √(J ^ (0.00005 : ℝ) / M) ≤ J ^ (0.000025 : ℝ) := by
      calc √(J ^ (0.00005 : ℝ) / M) ≤ √(J ^ (0.00005 : ℝ)) :=
            Real.sqrt_le_sqrt (div_le_self (Real.rpow_nonneg hJ0.le _) hMr)
        _ = J ^ (0.000025 : ℝ) := by rw [sqrt_rpow hJ0.le]; norm_num
    have h2 : 1 ≤ J ^ (0.000025 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    linarith
  have hK' := hK J hJ
  have hRn : 0 ≤ (J ^ ν₀) ^ 200 * (J ^ ν₀) ^ 2 := by positivity
  have hs0 : 0 ≤ √(max Cd (J ^ M3.baseLengthExp)) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ 1 + √(J ^ (0.00005 : ℝ) / M) := by positivity
  calc C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp))) * (1 + √(J ^ (0.00005 : ℝ) / M))
      = C * ((J ^ ν₀) ^ 200 * (J ^ ν₀) ^ 2) * √(max Cd (J ^ M3.baseLengthExp)) *
          (1 + √(J ^ (0.00005 : ℝ) / M)) := by ring
    _ ≤ C * J ^ (1 / 10 ^ 13 : ℝ) * (√(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ)) * (2 * J ^ (0.000025 : ℝ)) := by
        gcongr
    _ = (2 * C * √(Cd + 1)) * (J ^ (1 / 10 ^ 13 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ) * J ^ (0.000025 : ℝ)) := by ring
    _ ≤ J ^ (0.00003 - (0.000025 + 5 / 10 ^ 9 + 1 / 10 ^ 13) : ℝ) *
          (J ^ (1 / 10 ^ 13 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ) * J ^ (0.000025 : ℝ)) := by
        gcongr
    _ = J ^ (0.00003 : ℝ) := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
        norm_num

/-- The sum of the failure probabilities: `C exp(C x) exp(-c J^{0.00005}) ≤ exp(-J^{0.00004})` for large `J` and
`x ≤ J^{ν₀}`, `ν₀ ≤ 10⁻¹⁶` (`M, log(n + M) ≤ R`). -/
lemma failure_sum {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ x : ℝ, x ≤ J ^ ν₀ →
      C * Real.exp (C * x) * Real.exp (-(c * J ^ (0.00005 : ℝ))) ≤ Real.exp (-(J ^ (0.00004 : ℝ))) := by
  obtain ⟨J₀, hJ₀, hK⟩ := exists_le_rpow ((1 + C + |Real.log C|) / c) (δ := 0.00001) (by norm_num)
  refine ⟨J₀, hJ₀, fun J hJ ν₀ hν₀ hν₁ x hx => ?_⟩
  have hJ1 : 1 ≤ J := hJ₀.trans hJ
  have hJ0 : 0 < J := by linarith
  rw [ten_rpow_neg_sixteen] at hν₁
  have hx' : x ≤ J ^ (0.00004 : ℝ) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith))
  have hp : 1 ≤ J ^ (0.00004 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hsplit : J ^ (0.00005 : ℝ) = J ^ (0.00001 : ℝ) * J ^ (0.00004 : ℝ) := by
    rw [← Real.rpow_add hJ0]; norm_num
  have hK' : (1 + C + |Real.log C|) ≤ c * J ^ (0.00001 : ℝ) := by
    have := hK J hJ
    rw [div_le_iff₀ hc] at this
    linarith
  have hlog : Real.log C ≤ |Real.log C| := le_abs_self _
  have h1 : (1 + C + |Real.log C|) * J ^ (0.00004 : ℝ) ≤ c * J ^ (0.00001 : ℝ) * J ^ (0.00004 : ℝ) :=
    mul_le_mul_of_nonneg_right hK' (by linarith)
  have h2 : C * x ≤ C * J ^ (0.00004 : ℝ) := mul_le_mul_of_nonneg_left hx' hC.le
  have h3 : |Real.log C| ≤ |Real.log C| * J ^ (0.00004 : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hp
  have key : Real.log C + C * x + -(c * J ^ (0.00005 : ℝ)) ≤ -(J ^ (0.00004 : ℝ)) := by
    rw [hsplit]
    linarith
  calc C * Real.exp (C * x) * Real.exp (-(c * J ^ (0.00005 : ℝ)))
      = Real.exp (Real.log C + C * x + -(c * J ^ (0.00005 : ℝ))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hC]
    _ ≤ Real.exp (-(J ^ (0.00004 : ℝ))) := Real.exp_le_exp.2 key

end QD.FContinuation
