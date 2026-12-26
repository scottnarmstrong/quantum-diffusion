module

public import QD.Lib.M9TransportShared
public import QD.Lib.RpowEventually
public import QD.Lib.GridDiameter
public import QD.Defs.M6.Initial
public import QD.Defs.M2.Directions

/-!
# Lemma 14.8, the first step: the numerical conditions

For `J_- ≥ L₀ = M^b` (`b > 10³/ν₀`, so `J_-^{0.8ν₀} ≥ M^{800}`), `J_-^{90} ≤ n` and `log(n+1) ≤ M^{0.95}`: the crude constant
`J_-^{0.8ν₀}` dominates `J_-^{ν₀/2}`, `27M` and the inverse of the diagonal lower bound; the setup of Definition 10.2 at `M^b`;
the
four exceptions are at most `1/16` once `M` is large (`eventually_big`).
-/

@[expose] public section

open Filter Topology

namespace QD.M9Transport.FirstStep

/-- `C exp((3 + C)x - c x³) ≤ 1/16` for large `x`. -/
lemma eventually_exp_small (Cn : ℝ) {cn : ℝ} (hcn : 0 < cn) :
    ∀ᶠ x : ℝ in atTop, Cn * Real.exp ((3 + Cn) * x - cn * x ^ 3) ≤ 1 / 16 := by
  filter_upwards [eventually_ge_atTop (max 1 (max ((4 + |Cn|) / cn) (16 * |Cn|)))] with x hx
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h2 : (4 + |Cn|) / cn ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have h3 : 16 * |Cn| ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hC : Cn ≤ |Cn| := le_abs_self _
  have hcx : 4 + |Cn| ≤ cn * x := by rwa [div_le_iff₀ hcn, mul_comm] at h2
  have hxx : x ≤ x * x := le_mul_of_one_le_left (by linarith) h1
  have hcube : (4 + |Cn|) * x ≤ cn * x ^ 3 := by
    calc (4 + |Cn|) * x ≤ (cn * x) * (x * x) :=
          mul_le_mul hcx hxx (by linarith) (by linarith [abs_nonneg Cn])
      _ = cn * x ^ 3 := by ring
  have hg : (3 + Cn) * x - cn * x ^ 3 ≤ -x := by nlinarith
  have hexp : 16 * |Cn| ≤ Real.exp x := h3.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
  calc Cn * Real.exp ((3 + Cn) * x - cn * x ^ 3) ≤ |Cn| * Real.exp (-x) :=
        mul_le_mul hC (Real.exp_le_exp.2 hg) (Real.exp_pos _).le (abs_nonneg _)
    _ = |Cn| / Real.exp x := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith

/-- The conditions on `M` alone. -/
lemma eventually_big {bL Cerr μ₀L J₀L Cg μ₀g Cfix Cn cn : ℝ} (hb : 0 < bL) (hμL : 0 < μ₀L) (hμg : 0 < μ₀g)
    (hcn : 0 < cn) :
    ∀ᶠ M : ℕ in atTop, (27 : ℝ) ≤ M ∧ 2 * Cfix ≤ M ∧ J₀L ≤ (M : ℝ) ^ bL ∧ Cerr * (M : ℝ) ^ (-0.49 : ℝ) ≤ μ₀L ∧
      (M : ℝ) ^ (-0.47 : ℝ) ≤ μ₀g ∧ Cg * (M : ℝ) ^ (-0.47 : ℝ) ≤ (M : ℝ) ^ (-0.40 : ℝ) ∧
      16 ≤ (M : ℝ) ^ (bL * 0.00003) ∧ Cn * Real.exp ((3 + Cn) * M - cn * (M : ℝ) ^ 3) ≤ 1 / 16 := by
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow : ∀ p : ℝ, 0 < p → Tendsto (fun M : ℕ => (M : ℝ) ^ p) atTop atTop := fun p hp =>
    (tendsto_rpow_atTop hp).comp hT
  have e1 := hT.eventually (eventually_ge_atTop (27 : ℝ))
  have e2 := hT.eventually (eventually_ge_atTop (2 * Cfix))
  have e3 := (hpow bL hb).eventually (eventually_ge_atTop J₀L)
  have e4 := hT.eventually (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt Cerr (by norm_num : (-0.49 : ℝ) < 0) hμL)
  have e5 := hT.eventually (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt 1 (by norm_num : (-0.47 : ℝ) < 0) hμg)
  have e6 := hT.eventually (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow Cg
    (by norm_num : (-0.47 : ℝ) < -0.40) one_pos)
  have e7 := (hpow (bL * 0.00003) (by positivity)).eventually (eventually_ge_atTop 16)
  have e8 := hT.eventually (eventually_exp_small Cn hcn)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with M h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, h4.le, ?_, ?_, h7, h8⟩
  · simpa using h5.le
  · simpa using h6.le

/-- The consequences of `J_- ≥ M^b` used by the first step. -/
lemma numerics_at {ν₀ bL Cfix : ℝ} {M n : ℕ} {Jm : ℝ} (hν : 0 < ν₀) (hν16 : ν₀ ≤ 10 ^ (-16 : ℝ))
    (hb : 10 ^ (3 : ℕ) / ν₀ < bL) (hM : (27 : ℝ) ≤ M) (hCfix : 0 < Cfix) (h2C : 2 * Cfix ≤ M)
    (hJm : (M : ℝ) ^ bL ≤ Jm) (hn : Jm ^ (90 : ℝ) ≤ n) (hlog : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    0 < (M : ℝ) ^ bL ∧ 2 ≤ (M : ℝ) ^ bL ∧ 2 ≤ Jm ∧ 1 ≤ Jm ^ (0.8 * ν₀) ∧ Jm ^ (ν₀ / 2) ≤ Jm ^ (0.8 * ν₀) ∧
      (Jm ^ (0.8 * ν₀))⁻¹ ≤ Cfix⁻¹ - ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ)) ∧ 27 * (M : ℝ) ≤ Jm ^ (0.8 * ν₀) ∧
      M6.IsInitialSetup ν₀ ((M : ℝ) ^ bL) n M ∧ (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ Real.exp M := by
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hbν : 10 ^ (3 : ℕ) < bL * ν₀ := (div_lt_iff₀ hν).1 hb
  have hν1 : ν₀ ≤ 1 := hν16.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  have hbL : 1000 ≤ bL := by
    have : bL * ν₀ ≤ bL * 1 := by nlinarith
    norm_num at hbν
    linarith
  have hL0 : 0 < (M : ℝ) ^ bL := Real.rpow_pos_of_pos (by linarith) _
  have hML : (M : ℝ) ≤ (M : ℝ) ^ bL := by
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ bL := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hJ1 : (1 : ℝ) ≤ Jm := by linarith
  -- `M² ≤ (M^b)^e` for every exponent `e ≥ ν₀/2`... used at `e = 0.8ν₀` and `e = ν₀`
  have hsq : ∀ e : ℝ, 0.8 * ν₀ ≤ e → (M : ℝ) ^ 2 ≤ ((M : ℝ) ^ bL) ^ e := by
    intro e he
    rw [← Real.rpow_mul hM0, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
    have : bL * (0.8 * ν₀) ≤ bL * e := mul_le_mul_of_nonneg_left he (by linarith)
    push_cast
    nlinarith
  have hJR : ((M : ℝ) ^ bL) ^ (0.8 * ν₀) ≤ Jm ^ (0.8 * ν₀) := Real.rpow_le_rpow hL0.le hJm (by positivity)
  have hR2 : (M : ℝ) ^ 2 ≤ Jm ^ (0.8 * ν₀) := (hsq _ le_rfl).trans hJR
  have hMsq : 27 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hR1 : 1 ≤ Jm ^ (0.8 * ν₀) := by nlinarith
  have hRpos : 0 < Jm ^ (0.8 * ν₀) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ Jm ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    linarith
  refine ⟨hL0, by linarith, by linarith, hR1, Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith), ?_, by linarith,
    ⟨by linarith, hν, hν16, ?_, ?_⟩, hn1, ?_⟩
  · -- the diagonal margin
    have hq : ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ)⁻¹ := by
      rw [Real.rpow_neg hL0.le, ← Real.rpow_mul hM0]
      refine inv_anti₀ (by linarith) ?_
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ (bL * (1 / 4)) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hr : (Jm ^ (0.8 * ν₀))⁻¹ ≤ (M : ℝ)⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
    have hC : 2 * (M : ℝ)⁻¹ ≤ Cfix⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ hCfix]
      linarith
    linarith
  · exact (Real.rpow_le_rpow hL0.le hJm (by norm_num)).trans hn
  · refine max_le ((by nlinarith : (M : ℝ) ≤ (M : ℝ) ^ 2).trans (hsq ν₀ (by linarith))) ?_
    have hnM : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by nlinarith
    have hlogM : Real.log M ≤ M := Real.log_le_self hM0
    have h95 : (M : ℝ) ^ (0.95 : ℝ) ≤ M := by
      calc (M : ℝ) ^ (0.95 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M := Real.rpow_one _
    have hlog2 : Real.log ((n : ℝ) + M) ≤ 2 * M := by
      calc Real.log ((n : ℝ) + M) ≤ Real.log (((n : ℝ) + 1) * M) := Real.log_le_log (by linarith) hnM
        _ = Real.log ((n : ℝ) + 1) + Real.log M := Real.log_mul (by linarith) (by linarith)
        _ ≤ 2 * M := by linarith
    have := hsq ν₀ (by linarith)
    nlinarith
  · calc (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      _ = Real.exp (Real.log ((n : ℝ) + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.2 (hlog.trans (by
          calc (M : ℝ) ^ (0.95 : ℝ) ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
            _ = M := Real.rpow_one _))

/-- Four exceptions of probability at most `1/16` each. No measurability is needed. -/
lemma four_union {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {p q1 q2 q3 q4 : Ω → Prop}
    (h1 : P {ω | q1 ω} ≤ ENNReal.ofReal (1 / 16)) (h2 : P {ω | q2 ω} ≤ ENNReal.ofReal (1 / 16))
    (h3 : P {ω | q3 ω} ≤ ENNReal.ofReal (1 / 16)) (h4 : P {ω | q4 ω} ≤ ENNReal.ofReal (1 / 16))
    (himp : ∀ ω, ¬ q1 ω → ¬ q2 ω → ¬ q3 ω → ¬ q4 ω → p ω) : P {ω | ¬ p ω} ≤ ENNReal.ofReal (1 / 4) := by
  have hsub : {ω | ¬ p ω} ⊆ ({ω | q1 ω} ∪ {ω | q2 ω}) ∪ ({ω | q3 ω} ∪ {ω | q4 ω}) := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
    exact hω (himp ω h.1.1 h.1.2 h.2.1 h.2.2)
  calc P {ω | ¬ p ω} ≤ P (({ω | q1 ω} ∪ {ω | q2 ω}) ∪ ({ω | q3 ω} ∪ {ω | q4 ω})) := MeasureTheory.measure_mono hsub
    _ ≤ (P {ω | q1 ω} + P {ω | q2 ω}) + (P {ω | q3 ω} + P {ω | q4 ω}) :=
        (MeasureTheory.measure_union_le _ _).trans
          (add_le_add (MeasureTheory.measure_union_le _ _) (MeasureTheory.measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16)) + (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16)) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- The times `s_{L₀} ≤ s_J` in `(0, 1]` for `2 ≤ L₀ ≤ J`. -/
lemma time_facts {L₀ J : ℝ} (hL : 2 ≤ L₀) (hLJ : L₀ ≤ J) :
    0 < timeOf L₀ ∧ timeOf L₀ ≤ timeOf J ∧ 0 < timeOf J ∧ timeOf J ≤ 1 := by
  have hp : ∀ x : ℝ, 2 ≤ x → 0 < timeOf x ∧ timeOf x ≤ 1 := by
    intro x hx
    have h1 : x ^ (-2 : ℝ) ≤ 2 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    have h3 : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [h2] at h1
    unfold timeOf
    constructor <;> linarith
  refine ⟨(hp L₀ hL).1, ?_, (hp J (hL.trans hLJ)).1, (hp J (hL.trans hLJ)).2⟩
  unfold timeOf
  have := Real.rpow_le_rpow_of_nonpos (by linarith) hLJ (by norm_num : (-2 : ℝ) ≤ 0)
  linarith

end QD.M9Transport.FirstStep
