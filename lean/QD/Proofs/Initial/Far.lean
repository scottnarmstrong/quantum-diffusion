module

public import QD.Statements.M6.M6Profiles
public import QD.Lib.BlockRunProfAt
public import QD.Lib.BlockRunTimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proposition 10.3, Step 2: the growth of the profile in the far interval

"If `ℓ ≥ C_pr q² h`, the entry is off the diagonal and all earlier times are in the far interval. … the bound (10.7) …
gives `(X⁺ S X⁺)_{xy} ≤ C C_pos² h'² f_{h'}(x,y) ≤ (4 C C_pos²/q) ∂_u f_{h'}(x,y)`." The scalar part: along the length
`h(u) = (1 - u + η)^{-1/2}`, in the far interval, `∂_u log f_{h(u)} ≥ q h(u)²/4` ((10.7), Lemma 10.4), hence
`∫₀ˢ h² f_{h(u)} du ≤ (4/q) f_{h(s)}`.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set

lemma base_pos_of_le {η s u : ℝ} (hs : 0 < 1 - s + η) (hu : u ≤ s) : 0 < 1 - u + η := by linarith

/-- The time derivative of the profile in the far interval: `∂_u f ≥ (q h²/4) f`. -/
lemma hasDerivAt_profAt_far (hProf : QD.M6Profiles.Stmt) {Cpr q η u : ℝ} (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q)
    (hη : 0 ≤ η) (hu : 0 < 1 - u + η) (x y : Fin 3 → ℤ) (hfar : M6.IsFarTime Cpr q η x y u) :
    HasDerivAt (profAt Cpr q η x y) (deriv (profAt Cpr q η x y) u) u ∧
      q * heightLength (1 - u) η ^ 2 / 4 * profAt Cpr q η x y u ≤ deriv (profAt Cpr q η x y) u := by
  obtain ⟨C, -, hP⟩ := hProf Cpr hCpr
  obtain ⟨Cq, -, -, hd⟩ := hP q hq
  obtain ⟨d, hd1, hd2⟩ := hd η u x y hη hu hfar
  have hCq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hpos := profAt_pos (Cpr := Cpr) (q := q) x y hCq hu
  have hev : (fun s => Real.exp (Real.log (M6.sqProfile Cpr q (heightLength (1 - s) η) x y))) =ᶠ[nhds u]
      profAt Cpr q η x y := by
    have hc : Continuous fun s : ℝ => 1 - s + η := by fun_prop
    have hopen : ∀ᶠ s in nhds u, 0 < 1 - s + η :=
      continuousAt_const.eventually_lt hc.continuousAt hu
    filter_upwards [hopen] with s hs
    exact Real.exp_log (profAt_pos x y hCq hs)
  have hF : HasDerivAt (profAt Cpr q η x y) (Real.exp (Real.log (profAt Cpr q η x y u)) * d) u :=
    (hd1.exp).congr_of_eventuallyEq hev.symm
  rw [Real.exp_log hpos] at hF
  refine ⟨hF.differentiableAt.hasDerivAt, ?_⟩
  rw [hF.deriv]
  nlinarith

/-- Step 2, scalar part: `∫₀ˢ h(u)² f_{h(u)}(x,y) du ≤ (4/q) f_{h(s)}(x,y)` if `s` is in the far interval of `(x, y)`. -/
lemma integral_far_le (hProf : QD.M6Profiles.Stmt) {Cpr q η s : ℝ} (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (x y : Fin 3 → ℤ) (hfar : M6.IsFarTime Cpr q η x y s) :
    IntervalIntegrable (fun u => heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u ≤ 4 / q * profAt Cpr q η x y s := by
  have hCq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hCq2 : 0 < Cpr * q ^ 2 := mul_pos (by linarith) (by positivity)
  have hq0 : 0 < q := by linarith
  have hb : ∀ u ∈ Icc 0 s, 0 < 1 - u + η := fun u hu => base_pos_of_le hs hu.2
  have hfarU : ∀ u ∈ Icc 0 s, M6.IsFarTime Cpr q η x y u := fun u hu => by
    have h1 := (isFarTime_iff x y hCq2 hs0 hs).1 hfar
    exact (isFarTime_iff x y hCq2 hu.1 (hb u hu)).2 (hu.2.trans h1)
  have hcontP : ContinuousOn (profAt Cpr q η x y) (Icc 0 s) := fun u hu =>
    (contDiffAt_profAt x y hCq (hb u hu)).continuousAt.continuousWithinAt
  have hcontH : ContinuousOn (fun u => heightLength (1 - u) η ^ 2) (Icc 0 s) := fun u hu =>
    ((contDiffAt_heightLength (hb u hu)).continuousAt.pow 2).continuousWithinAt
  have hcont : ContinuousOn (fun u => heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u) (Icc 0 s) :=
    hcontH.mul hcontP
  have hint : IntervalIntegrable (fun u => heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u) volume 0 s :=
    (hcont.mono (by rw [uIcc_of_le hs0])).intervalIntegrable
  refine ⟨hint, ?_⟩
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun u => 4 / q * profAt Cpr q η x y u)
    (g' := fun u => 4 / q * deriv (profAt Cpr q η x y) u)
    (φ := fun u => heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u) hs0
    (continuousOn_const.mul hcontP)
    (fun u hu => ((hasDerivAt_profAt_far hProf hCpr hq hη (hb u (Ioo_subset_Icc_self hu)) x y
      (hfarU u (Ioo_subset_Icc_self hu))).1.const_mul (4 / q)).hasDerivWithinAt)
    (hcont.integrableOn_Icc)
    (fun u hu => by
      have h2 := (hasDerivAt_profAt_far hProf hCpr hq hη (hb u (Ioo_subset_Icc_self hu)) x y
        (hfarU u (Ioo_subset_Icc_self hu))).2
      have e : heightLength (1 - u) η ^ 2 * profAt Cpr q η x y u =
          4 / q * (q * heightLength (1 - u) η ^ 2 / 4 * profAt Cpr q η x y u) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have h0 : 0 ≤ profAt Cpr q η x y 0 := (profAt_pos x y hCq (hb 0 ⟨le_rfl, hs0⟩)).le
  have : 4 / q * profAt Cpr q η x y s - 4 / q * profAt Cpr q η x y 0 ≤ 4 / q * profAt Cpr q η x y s := by
    have : 0 ≤ 4 / q * profAt Cpr q η x y 0 := mul_nonneg (by positivity) h0
    linarith
  exact key.trans this

end QD.Initial
