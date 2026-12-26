module

public import QD.Lib.BlockRunProfAt
public import QD.Lib.Profile
public import QD.Lib.SchattenNorm
public import QD.Defs.M6.Profiles
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 10.10, Step 2: the inverse profile `c = 1/p` along the path

`c(t) = exp(-½ log f_t)` with `f_t = f_{h(t)}(x, y)` (`cInv`): it is `C²` where `1 - t + η > 0` (`contDiffAt_cInv`), its derivative
is `-d c` with `d = ½ (log f)'` (`hasDerivAt_cInv`), `c p = 1` and `c² f = 1` for the profile `p` with `p² = f`
(`cInv_mul_profile`, `cInv_sq_mul`). The moment bound `M^{-1/8}‖G_{xy}‖₁₆² ≤ C_mom f` of the stopping time gives
`‖c G_{xy}‖₁₆¹⁶ ≤ M C_mom⁸` (`moment_scaled`).
-/

@[expose] public section

open QD.Lib.BlockRun

namespace QD.M6Pole

/-- The inverse profile `c(t) = f_t^{-1/2}` along the path. -/
noncomputable def cInv (Cpr q η : ℝ) (x y : Fin 3 → ℤ) (t : ℝ) : ℝ :=
  Real.exp (-(1 / 2) * Real.log (profAt Cpr q η x y t))

variable {Cpr q η : ℝ} {x y : Fin 3 → ℤ}

lemma cInv_pos (t : ℝ) : 0 < cInv Cpr q η x y t := Real.exp_pos _

lemma contDiffAt_cInv {t : ℝ} (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) : ContDiffAt ℝ 2 (cInv Cpr q η x y) t := by
  have h1 := (contDiffAt_profAt x y hCq ht).log (profAt_pos x y hCq ht).ne'
  exact Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul h1)

lemma hasDerivAt_cInv {t d : ℝ} (h : HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d t) :
    HasDerivAt (cInv Cpr q η x y) (-(d / 2 * cInv Cpr q η x y t)) t := by
  have h1 := (h.const_mul (-(1 / 2) : ℝ)).exp
  convert h1 using 1
  unfold cInv
  ring
  · unfold cInv
    ring

lemma cInv_sq_mul {t : ℝ} (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) :
    cInv Cpr q η x y t ^ 2 * profAt Cpr q η x y t = 1 := by
  have hf := profAt_pos x y hCq ht (η := η)
  unfold cInv
  rw [← Real.exp_nat_mul, ← Real.exp_log hf, Real.log_exp, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

lemma cInv_mul_profile {t : ℝ} (hCpr : 0 < Cpr) (hq : 40 ≤ q) (ht : 0 < 1 - t + η) :
    cInv Cpr q η x y t * profile Cpr q (heightLength (1 - t) η) x y = 1 := by
  have hCq : 0 < Cpr * q := mul_pos hCpr (by linarith)
  have hh := heightLength_pos' ht
  have hp : 0 < profile Cpr q (heightLength (1 - t) η) x y := by
    unfold profile
    have h1 : (0 : ℝ) < 1 + (supDist x y : ℝ) := by positivity
    have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * heightLength (1 - t) η) := by positivity
    positivity
  have e := QD.Lib.Profile.profile_mul_self hCpr hq hh x y
  have hc := cInv_sq_mul (x := x) (y := y) hCq ht
  unfold profAt at hc
  rw [← e] at hc
  have h0 := cInv_pos (Cpr := Cpr) (q := q) (η := η) (x := x) (y := y) t
  nlinarith [mul_pos h0 hp]

open scoped Matrix in
/-- **The scaled moment**: `M^{-1/8}‖Q‖₁₆² ≤ C_mom f` and `c² f = 1` give `‖c Q‖₁₆¹⁶ ≤ M C_mom⁸`. -/
lemma moment_scaled {M : ℕ} (hM : 0 < M) {c f Cm : ℝ} (hc : 0 ≤ c) (hcf : c ^ 2 * f = 1)
    (Q : Matrix (Fin M) (Fin M) ℂ) (hmom : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 Q ^ 2 ≤ Cm * f) :
    schattenNorm 16 (c • Q) ^ (16 : ℕ) ≤ M * Cm ^ 8 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs : schattenNorm 16 (c • Q) = c * schattenNorm 16 Q := by
    rw [show c • Q = (c : ℂ) • Q from (Complex.coe_smul c Q).symm, QD.Lib.SchattenNorm.schattenNorm_smul (by norm_num),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hm8 : (M : ℝ) ^ (1 / 8 : ℝ) > 0 := Real.rpow_pos_of_pos hMr _
  have hinv : (M : ℝ) ^ (-(1 / 8 : ℝ)) = ((M : ℝ) ^ (1 / 8 : ℝ))⁻¹ := Real.rpow_neg hMr.le _
  have h2 : schattenNorm 16 (c • Q) ^ 2 ≤ Cm * (M : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hs, mul_pow]
    rw [hinv, inv_mul_le_iff₀ hm8] at hmom
    have := mul_le_mul_of_nonneg_left hmom (sq_nonneg c)
    calc c ^ 2 * schattenNorm 16 Q ^ 2 ≤ c ^ 2 * ((M : ℝ) ^ (1 / 8 : ℝ) * (Cm * f)) := this
      _ = Cm * (M : ℝ) ^ (1 / 8 : ℝ) * (c ^ 2 * f) := by ring
      _ = Cm * (M : ℝ) ^ (1 / 8 : ℝ) := by rw [hcf, mul_one]
  have h0 : 0 ≤ schattenNorm 16 (c • Q) ^ 2 := sq_nonneg _
  have h8 := pow_le_pow_left₀ h0 h2 8
  have e8 : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le]
    norm_num
  calc schattenNorm 16 (c • Q) ^ (16 : ℕ) = (schattenNorm 16 (c • Q) ^ 2) ^ 8 := by rw [← pow_mul]
    _ ≤ (Cm * (M : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := h8
    _ = M * Cm ^ 8 := by rw [mul_pow, e8, mul_comm]

end QD.M6Pole
