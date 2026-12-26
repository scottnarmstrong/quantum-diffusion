module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QD.Lib.BulkInterval

/-!
# Library: conditions "for large `M`" on the lengths `J_j`, and `I ⊆ I_j`

§3.1: every length satisfies `J_j ≥ J₀ = exp(M^{0.9})`, so a condition which holds for all
large `J`, or for all large `M` through `J₀`, holds at every level once `M` is large; and the bulk interval `I` lies in every `I_j`.
-/

@[expose] public section

open Filter

namespace QD.Lib.LengthLarge

/-- A property of all large reals holds at every length `J_j`, `B ≥ 1`, once `M` is large. -/
lemma eventually_forall_lengthJ {B : ℝ} (hB : 1 ≤ B) {P : ℝ → Prop} (h : ∀ᶠ J : ℝ in atTop, P J) :
    ∀ᶠ M : ℕ in atTop, ∀ j, P (lengthJ M B j) := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 h
  have hx : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hx.eventually_ge_atTop J₀] with M hM j
  exact hJ₀ _ (hM.trans (QD.Lib.BulkInterval.lengthJ_zero_le hB j))

/-- `a log x ≤ x^b` for all large `x`, when `b > 0`. -/
lemma eventually_const_mul_log_le_rpow (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, a * Real.log x ≤ x ^ b := by
  filter_upwards [((isLittleO_log_rpow_atTop hb).const_mul_left a).bound one_pos, eventually_ge_atTop 0] with x hx hx0
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  exact (Real.le_norm_self _).trans hx

/-- `M ≤ J_j^ν` at every level, `ν > 0` and `B ≥ 1`, once `M` is large. -/
lemma eventually_natCast_le_lengthJ_rpow {B ν : ℝ} (hB : 1 ≤ B) (hν : 0 < ν) :
    ∀ᶠ M : ℕ in atTop, ∀ j, (M : ℝ) ≤ lengthJ M B j ^ ν := by
  have hlog : ∀ᶠ x : ℝ in atTop, ν⁻¹ * Real.log x ≤ x ^ (0.9 : ℝ) :=
    eventually_const_mul_log_le_rpow ν⁻¹ (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_gt_atTop 0] with M hM hM0 j
  have hM0' : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have h0 : (M : ℝ) ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ ν := by
    rw [← Real.exp_mul]
    refine (Real.log_le_iff_le_exp hM0').1 ?_
    rwa [inv_mul_le_iff₀ hν, mul_comm] at hM
  refine h0.trans (Real.rpow_le_rpow (Real.exp_pos _).le ?_ hν.le)
  exact QD.Lib.BulkInterval.lengthJ_zero_le hB j

/-- The bulk interval `I = [a, b] ⊂ (-2, 2)` lies in `I_j`, for `C_bulk ≥ 0`. -/
lemma mem_intervalJ_of_mem_Icc {a b E B Cbulk : ℝ} (ha : -2 < a) (hb : b < 2) (hC : 0 ≤ Cbulk) (M j : ℕ)
    (hE : E ∈ Set.Icc a b) : E ∈ intervalJ (Set.Icc a b) M B Cbulk j := by
  have h2 : ∀ x ∈ (fun y : ℝ => |y|) '' Set.Icc a b, x ≤ 2 := by
    rintro x ⟨y, hy, rfl⟩
    exact abs_le.2 ⟨(ha.trans_le hy.1).le, (hy.2.trans_lt hb).le⟩
  have hsup : sSup ((fun y : ℝ => |y|) '' Set.Icc a b) ≤ 2 := csSup_le ⟨_, E, hE, rfl⟩ h2
  have hmem : |E| ≤ sSup ((fun y : ℝ => |y|) '' Set.Icc a b) := le_csSup ⟨2, h2⟩ ⟨E, hE, rfl⟩
  have henl : 0 ≤ bulkEnlargement M B Cbulk j := by
    refine mul_nonneg hC (tsum_nonneg fun i => Real.rpow_nonneg ?_ _)
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  have h : |E| ≤ bBulk (Set.Icc a b) + bulkEnlargement M B Cbulk j := by
    unfold bBulk
    linarith only [hmem, hsup, henl]
  obtain ⟨h1, h3⟩ := abs_le.1 h
  exact ⟨by linarith only [h1], h3⟩

end QD.Lib.LengthLarge
