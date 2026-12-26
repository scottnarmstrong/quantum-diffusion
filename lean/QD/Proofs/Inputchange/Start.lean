module

public import QD.Proofs.Inputchange.Persist
public import QD.Defs.M6.Initial
public import QD.Lib.SiteFacts
public import QD.Lib.WalkKernelSame

/-!
# Proposition 12.3: the strict bounds at the initial estimate (Step 0)

"Initially all bounds are strict. Indeed the matrix Ward identity gives `‖G‖ ≤ RJ²`, and the bulk bound for `K⁺⁺` and the initial
distance give `‖τX⁺⁺S‖ ≤ CJ^{-2} + μ₀`."

* `setup_numbers`: under `M6.IsInitialSetup`, `R = J^{ν₀} ∈ [1, J/2]` and `|Λ| = n³ ≤ e^{3J}`.
* The bulk bound `‖K⁺⁺‖ ≤ 8/(4 - A²)` at a real energy is `QD.Lib.WalkKernelReal.norm_walkKernel_real_le`.
* `strict_of_crude`: the crude bounds with constant `R ≤ J/2`, the same-sign distance `τ‖X⁺⁺ - K⁺⁺‖ ≤ μ ≤ 1/8` and
  `τ‖K⁺⁺‖ ≤ 1/8` give the strict bounds `Strict` (`‖H‖ ≤ J/2`, `Im g ≥ J⁻¹` from `R⁻¹ ⪯ Im G_{xx}`, `‖τX⁺⁺S‖ ≤ 1/4`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The numbers of the setting: `1 ≤ R ≤ J/2`, `M ≤ J`, `|Λ| ≤ e^{3J}`. -/
lemma setup_numbers {ν₀ J : ℝ} {n : ℕ} (hset : M6.IsInitialSetup ν₀ J n M) (hJ : 4 ≤ J) (hΛ : IsCubeOfSide Λ n) :
    1 ≤ J ^ ν₀ ∧ J ^ ν₀ ≤ J / 2 ∧ (M : ℝ) ≤ J ∧ (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) := by
  obtain ⟨-, hν0, hν1, -, hmax⟩ := hset
  have hJ1 : 1 ≤ J := by linarith
  have hν12 : ν₀ ≤ 1 / 2 := hν1.trans (by
    rw [Real.rpow_neg (by norm_num)]
    norm_num)
  have hR1 : 1 ≤ J ^ ν₀ := Real.one_le_rpow hJ1 hν0.le
  have hRs : J ^ ν₀ ≤ J ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hν12
  have hs : J ^ (1 / 2 : ℝ) ≤ J / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]
    nlinarith
  have hRJ : J ^ ν₀ ≤ J / 2 := hRs.trans hs
  have hM : (M : ℝ) ≤ J ^ ν₀ := (le_max_left _ _).trans hmax
  have hlog : Real.log (n + M) ≤ J := ((le_max_right _ _).trans hmax).trans (by linarith)
  refine ⟨hR1, hRJ, hM.trans (by linarith), ?_⟩
  rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    norm_num
    positivity
  have hn' : (n : ℝ) ≤ Real.exp J := by
    have h1 : (0 : ℝ) < n + M := by positivity
    have h2 : (n : ℝ) ≤ n + M := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact h2.trans ((Real.log_le_iff_le_exp h1).1 hlog)
  push_cast
  calc (n : ℝ) ^ 3 ≤ Real.exp J ^ 3 := pow_le_pow_left₀ (by positivity) hn' 3
    _ = Real.exp (3 * J) := by rw [← Real.exp_nat_mul]; norm_num

/-- **The strict bounds from the crude bounds and the same-sign distance.** -/
theorem strict_of_crude (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ}
    {g : Λ → ℂ} (hS : WalkFacts S) (hH : H.IsHermitian) (hr : IsRangeOne H) (hsol : SolvesShifted H S (timeOf J) z g)
    (hz : 0 ≤ z.im) {Cpr q R : ℝ} (hcrude : CrudeBoundsCore Cpr q J R H (shiftedResolvent H S (timeOf J) z g))
    (hR1 : 1 ≤ R) (hRJ : R ≤ J / 2) {K : Matrix Λ Λ ℂ} {μ : ℝ}
    (hdist : tauOf J * ‖twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g) - K‖ ≤ μ)
    (hμ : μ ≤ 1 / 8) (hK : tauOf J * ‖K‖ ≤ 1 / 8) : Strict H S J z g := by
  have hJ0 : 0 < J := by linarith
  have hnH : ‖H‖ ≤ J / 2 := hcrude.1.trans hRJ
  have him : ∀ x, J⁻¹ ≤ (g x).im := fun x =>
    (inv_anti₀ (by linarith) (by linarith)).trans (QD.Lib.SiteFacts.im_g_bounds hM hsol.2 hcrude.2.1 x).1
  set X := twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)
  have hjac : ‖((1 - timeOf J : ℝ) : ℂ) • (X * cplx S)‖ ≤ 1 / 4 := by
    rw [one_sub_timeOf, norm_smul, Complex.norm_real, Real.norm_of_nonneg (tauOf_pos hJ0).le]
    have h1 : ‖X * cplx S‖ ≤ ‖K‖ + ‖X - K‖ :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS.norm).trans (norm_le_insert' X K))
    have h2 := mul_le_mul_of_nonneg_left h1 (tauOf_pos hJ0).le
    linarith
  refine ⟨⟨hH, hr, by linarith, hsol, hz, fun x => (le_trans ?_ (him x)), by linarith⟩, hnH, him, hjac⟩
  exact inv_anti₀ hJ0 (by linarith)

end QD.Inputchange
