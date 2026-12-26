module

public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Library: the profile `t ↦ f_{h(t)}(x, y)` along the length `h(t) = (1 - t + η)^{-1/2}`, positive and `C²` in time
-/

public section

namespace QD.Lib.BlockRun

/-- The profile `t ↦ f_{h(t)}(x, y)` along the length `h(t) = (1 - t + η)^{-1/2}`. -/
@[expose] noncomputable def profAt (Cpr q η : ℝ) (x y : Fin 3 → ℤ) (t : ℝ) : ℝ :=
  M6.sqProfile Cpr q (heightLength (1 - t) η) x y

lemma heightLength_pos' {t η : ℝ} (ht : 0 < 1 - t + η) : 0 < heightLength (1 - t) η :=
  Real.rpow_pos_of_pos ht _

lemma contDiffAt_heightLength {t η : ℝ} (ht : 0 < 1 - t + η) :
    ContDiffAt ℝ 2 (fun s : ℝ => heightLength (1 - s) η) t := by
  have h : ContDiffAt ℝ 2 (fun s : ℝ => 1 - s + η) t :=
    (contDiffAt_const.sub contDiffAt_id).add contDiffAt_const
  exact h.rpow_const_of_ne ht.ne'

lemma profAt_pos {Cpr q η t : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) :
    0 < profAt Cpr q η x y t := by
  have hh := heightLength_pos' ht
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have hb : 0 < 1 + (supDist x y : ℝ) / (Cpr * q * heightLength (1 - t) η) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (mul_pos hCq hh).le)
  exact mul_pos (inv_pos.2 (by linarith)) (Real.rpow_pos_of_pos hb _)

lemma contDiffAt_profAt {Cpr q η t : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) :
    ContDiffAt ℝ 2 (profAt Cpr q η x y) t := by
  have hh := heightLength_pos' ht
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have hden : ContDiffAt ℝ 2 (fun s : ℝ => Cpr * q * heightLength (1 - s) η) t :=
    contDiffAt_const.mul (contDiffAt_heightLength ht)
  have hq : ContDiffAt ℝ 2 (fun s : ℝ => (supDist x y : ℝ) / (Cpr * q * heightLength (1 - s) η)) t :=
    contDiffAt_const.div hden (mul_pos hCq hh).ne'
  have hb : 0 < 1 + (supDist x y : ℝ) / (Cpr * q * heightLength (1 - t) η) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (mul_pos hCq hh).le)
  exact contDiffAt_const.mul ((contDiffAt_const.add hq).rpow_const_of_ne hb.ne')

end QD.Lib.BlockRun
