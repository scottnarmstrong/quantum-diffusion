module

public import QD.Proofs.M6Moment.Calculus
public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QD.Lib.BlockRunProfAt
public import QD.Lib.BlockRunTransition

/-!
# Lemma 10.9: smoothness of the transition of the ratio

Itô's formula is applied on the far interval to `φ = ψ ∘ R` with `R(t, Z) = c(t) F(Z)`, `c(t) = k / f_{h(t)}(x, y)`. This file
proves that `φ` is `C²` wherever `c` is: where `Z ≠ 0` by composition, and at `Z = 0` because `R < 1/32` nearby, where `ψ`
vanishes. It also proves that `c` is `C²` for `1 - t + η > 0` and that `c' = -c · (log f)'`, the form in which (10.7)
(Lemma 10.4) gives the growth of the profile.
-/

public section

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `ψ ∘ R` is `C²` at every point where `c` is `C²`, if `F` is continuous, vanishes at zero and is `C²` away from zero. -/
theorem contDiffAt_trans_ratio {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hc : ContDiffAt ℝ 2 c p.1)
    (hFc : Continuous F) (hF0 : F 0 = 0) (hF : p.2 ≠ 0 → ContDiffAt ℝ 2 F p.2) :
    ContDiffAt ℝ 2 (Lib.BlockRun.trans ∘ ratio c F) p := by
  by_cases hp : p.2 = 0
  · have hR : ContinuousAt (ratio c F) p :=
      (hc.continuousAt.comp continuousAt_fst).mul (hFc.continuousAt.comp continuousAt_snd)
    have h0 : ratio c F p < 1 / 32 := by
      simp only [ratio, hp, hF0, mul_zero]
      norm_num
    have hev : ∀ᶠ q in nhds p, ratio c F q < 1 / 32 := hR.eventually_lt continuousAt_const h0
    have heq : (Lib.BlockRun.trans ∘ ratio c F) =ᶠ[nhds p] fun _ => (0 : ℝ) := by
      filter_upwards [hev] with q hq
      exact trans_of_le hq.le
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact contDiff_trans.contDiffAt.comp p ((hc.comp p contDiffAt_fst).mul ((hF hp).comp p contDiffAt_snd))

/-- `ψ ∘ R` is `C²` on an open set on which `c` is `C²` at the time coordinate. -/
theorem contDiffOn_trans_ratio {c : ℝ → ℝ} {F : V → ℝ} {U : Set (ℝ × V)} (hc : ∀ p ∈ U, ContDiffAt ℝ 2 c p.1)
    (hFc : Continuous F) (hF0 : F 0 = 0) (hF : ∀ Z : V, Z ≠ 0 → ContDiffAt ℝ 2 F Z) :
    ContDiffOn ℝ 2 (Lib.BlockRun.trans ∘ ratio c F) U := fun p hp =>
  (contDiffAt_trans_ratio (hc p hp) hFc hF0 (hF p.2)).contDiffWithinAt

/-- The factor `c(t) = k / f_{h(t)}(x, y)` of the ratio. -/
@[expose] noncomputable def coef (k Cpr q η : ℝ) (x y : Fin 3 → ℤ) (t : ℝ) : ℝ :=
  k / profAt Cpr q η x y t

lemma contDiffAt_coef {k Cpr q η t : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) :
    ContDiffAt ℝ 2 (coef k Cpr q η x y) t :=
  contDiffAt_const.div (contDiffAt_profAt x y hCq ht) (profAt_pos x y hCq ht).ne'

lemma coef_nonneg {k Cpr q η t : ℝ} (x y : Fin 3 → ℤ) (hk : 0 ≤ k) (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η) :
    0 ≤ coef k Cpr q η x y t :=
  div_nonneg hk (profAt_pos x y hCq ht).le

/-- `c' = -c · d` if `d` is the derivative of `log f` (the form of (10.7)). -/
theorem hasDerivAt_coef {k Cpr q η t d : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (ht : 0 < 1 - t + η)
    (hd : HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d t) :
    HasDerivAt (coef k Cpr q η x y) (-(coef k Cpr q η x y t * d)) t := by
  have hpos := profAt_pos x y hCq ht
  have hf : HasDerivAt (profAt Cpr q η x y) (deriv (profAt Cpr q η x y) t) t :=
    ((contDiffAt_profAt x y hCq ht).differentiableAt (by norm_num)).hasDerivAt
  have hlog := hf.log hpos.ne'
  have e : d = deriv (profAt Cpr q η x y) t / profAt Cpr q η x y t := hd.unique hlog
  have h := (hasDerivAt_const t k).div hf hpos.ne'
  convert h using 1
  · funext s
    simp [coef]
  · rw [e, coef]
    field_simp
    ring

end QD.M6Moment
