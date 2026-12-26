module

public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Shifted
public import QD.Lib.DoublingScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Library: the deterministic times

The length `h(t) = (1 - t + η)^{-1/2}` grows in time. Hence the range condition `h ≤ L` is `t ≤ 1 + η - L^{-2}` (the deterministic
end `T`), the far interval of a pair is an initial interval `t ≤ T_f` (`isFarTime_iff`), and the profile `f_{h(t)}` grows in
time (`sqProfile_mono`).
-/

@[expose] public section

namespace QD.Lib.BlockRun

lemma heightLength_eq (τ η : ℝ) (hb : 0 < τ + η) : heightLength τ η = (√(τ + η))⁻¹ := by
  unfold heightLength
  rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]

lemma heightLength_pos (τ η : ℝ) (hb : 0 < τ + η) : 0 < heightLength τ η := by
  rw [heightLength_eq τ η hb]
  exact inv_pos.2 (Real.sqrt_pos.2 hb)

/-- The range condition `h ≤ L` is `L^{-2} ≤ τ + η`. -/
lemma heightLength_le_iff {τ η L : ℝ} (hb : 0 < τ + η) (hL : 0 < L) : heightLength τ η ≤ L ↔ (L ^ 2)⁻¹ ≤ τ + η := by
  rw [heightLength_eq τ η hb, inv_le_comm₀ (Real.sqrt_pos.2 hb) hL, Real.le_sqrt (inv_nonneg.2 hL.le) hb.le, inv_pow]

/-- The end of the far interval of a pair at distance `d`: `1 + η - (C_pr q²/d)²` (none if `d = 0`). -/
noncomputable def farEnd (Cpr q η : ℝ) (x y : Fin 3 → ℤ) : ℝ :=
  if supDist x y = 0 then -1 else 1 + η - (Cpr * q ^ 2 / (supDist x y : ℝ)) ^ 2

/-- The far interval is `t ≤ T_f`. -/
lemma isFarTime_iff {Cpr q η t : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q ^ 2) (ht : 0 ≤ t)
    (hb : 0 < 1 - t + η) : M6.IsFarTime Cpr q η x y t ↔ t ≤ farEnd Cpr q η x y := by
  unfold M6.IsFarTime farEnd
  have hh := heightLength_pos (1 - t) η hb
  split_ifs with hd
  · rw [hd, Nat.cast_zero]
    constructor
    · intro h
      nlinarith [mul_pos hCq hh]
    · intro h
      linarith
  · have hd0 : (0 : ℝ) < supDist x y := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    rw [heightLength_eq (1 - t) η hb, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hb), ← div_le_iff₀' hd0,
      Real.le_sqrt (div_nonneg hCq.le hd0.le) hb.le]
    constructor <;> intro h <;> linarith

/-- The profile grows with the length. -/
lemma sqProfile_mono {Cpr q h h' : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (hq : 0 ≤ q) (hh : 0 < h)
    (hhh : h ≤ h') : M6.sqProfile Cpr q h x y ≤ M6.sqProfile Cpr q h' x y := by
  unfold M6.sqProfile
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have h1 : 0 < Cpr * q * h := mul_pos hCq hh
  have h2 : Cpr * q * h ≤ Cpr * q * h' := mul_le_mul_of_nonneg_left hhh hCq.le
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  have h3 : 0 < 1 + (supDist x y : ℝ) / (Cpr * q * h') :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (h1.trans_le h2).le)
  refine Real.rpow_le_rpow_of_nonpos h3 ?_ (by linarith)
  linarith [div_le_div_of_nonneg_left hd h1 h2]

end QD.Lib.BlockRun
