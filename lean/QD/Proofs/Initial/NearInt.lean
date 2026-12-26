module

public import QD.Defs.M1.Shifted
public import QD.Lib.BlockRunTimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 10.3, Step 1: the two time integrals

With `h(u) = (1 - u + η)^{-1/2}` (`ds = 2h^{-3} dh`):
* "For `a > 2`, its integral over `h' ≥ (1+ℓ)/a` is at most `o_M(1) 2a/(1+ℓ)`": `∫_c^s h(u) du ≤ 2 (1 - c + η)^{1/2} = 2/h(c)`;
* "For `h' < (1+ℓ)/a` … the integral of the second bound": `∫₀^c (1 - u + η)^{-(q+2)/2} du ≤ (2/q)(1 - c + η)^{-q/2}`, i.e.
  `∫₀^c h^{q+2} ≤ (2/q) h(c)^q`, which with `f_h(x,y) ≤ (1+ℓ)^{-1} (C_pr q h/ℓ)^q` replaces the substitution `r = ℓ/h'`.
-/

@[expose] public section

namespace QD.Initial

open MeasureTheory Set

/-- `∫_c^s h(u) du ≤ 2 √(1 - c + η)`. -/
lemma integral_heightLength_le {η c s : ℝ} (hcs : c ≤ s) (hs : 0 < 1 - s + η) :
    IntervalIntegrable (fun u => heightLength (1 - u) η) volume c s ∧
      ∫ u in c..s, heightLength (1 - u) η ≤ 2 * √(1 - c + η) := by
  have hb : ∀ u ∈ Icc c s, 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  have hcont : ContinuousOn (fun u => heightLength (1 - u) η) (Icc c s) := fun u hu => by
    have : ContinuousAt (fun u : ℝ => (1 - u + η) ^ (-(1 / 2 : ℝ))) u :=
      ((continuous_const.sub continuous_id).add continuous_const).continuousAt.rpow_const (Or.inl (hb u hu).ne')
    exact this.continuousWithinAt
  have hint : IntervalIntegrable (fun u => heightLength (1 - u) η) volume c s :=
    (hcont.mono (by rw [uIcc_of_le hcs])).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hder : ∀ u ∈ Ioo c s, HasDerivAt (fun u => -2 * √(1 - u + η)) (heightLength (1 - u) η) u := by
    intro u hu
    have hpos := hb u (Ioo_subset_Icc_self hu)
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + η) (-1) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).add_const η
    have h2 := (h1.sqrt hpos.ne').const_mul (-2)
    convert h2 using 1
    rw [QD.Lib.BlockRun.heightLength_eq _ _ (by linarith)]
    have := Real.sqrt_pos.2 hpos
    field_simp
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun u => -2 * √(1 - u + η))
    (g' := fun u => heightLength (1 - u) η) hcs
    (by fun_prop) (fun u hu => (hder u hu).hasDerivWithinAt) hcont.integrableOn_Icc (fun u _ => le_rfl)
  refine key.trans ?_
  have := Real.sqrt_nonneg (1 - s + η)
  linarith

/-- `∫₀^c (1 - u + η)^{-(q+2)/2} du ≤ (2/q)(1 - c + η)^{-q/2}`. -/
lemma integral_pow_base_le {η c q : ℝ} (hq : 0 < q) (hc0 : 0 ≤ c) (hc : 0 < 1 - c + η) :
    IntervalIntegrable (fun u => (1 - u + η) ^ (-((q + 2) / 2))) volume 0 c ∧
      ∫ u in (0 : ℝ)..c, (1 - u + η) ^ (-((q + 2) / 2)) ≤ 2 / q * (1 - c + η) ^ (-(q / 2)) := by
  have hb : ∀ u ∈ Icc 0 c, 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  have hcont : ContinuousOn (fun u : ℝ => (1 - u + η) ^ (-((q + 2) / 2))) (Icc 0 c) := fun u hu =>
    (((continuous_const.sub continuous_id).add continuous_const).continuousAt.rpow_const
      (Or.inl (hb u hu).ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun u : ℝ => (1 - u + η) ^ (-((q + 2) / 2))) volume 0 c :=
    (hcont.mono (by rw [uIcc_of_le hc0])).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hder : ∀ u ∈ Ioo 0 c, HasDerivAt (fun u : ℝ => 2 / q * (1 - u + η) ^ (-(q / 2)))
      ((1 - u + η) ^ (-((q + 2) / 2))) u := by
    intro u hu
    have hpos := hb u (Ioo_subset_Icc_self hu)
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + η) (-1) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).add_const η
    have h2 := (h1.rpow_const (p := -(q / 2)) (Or.inl hpos.ne')).const_mul (2 / q)
    convert h2 using 1
    have e : -(q / 2) - 1 = -((q + 2) / 2) := by ring
    rw [e]
    field_simp
  have hcontG : ContinuousOn (fun u : ℝ => 2 / q * (1 - u + η) ^ (-(q / 2))) (Icc 0 c) := fun u hu =>
    (continuousAt_const.mul (((continuous_const.sub continuous_id).add continuous_const).continuousAt.rpow_const
      (Or.inl (hb u hu).ne'))).continuousWithinAt
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hc0 hcontG
    (fun u hu => (hder u hu).hasDerivWithinAt) hcont.integrableOn_Icc (fun u _ => le_rfl)
  refine key.trans ?_
  have : 0 ≤ 2 / q * (1 - 0 + η) ^ (-(q / 2)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hb 0 ⟨le_rfl, hc0⟩]) _)
  linarith

end QD.Initial
