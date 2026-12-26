module

public import QD.Lib.M9FullCore.Asym
public import QD.Lib.M9FullCore.SubChange
public import QD.Lib.LengthLarge
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.BulkInterval
public import QD.Lib.RpowEventually

/-!
# Lemma 14.20: the numerical conditions of Step 1 for large `M`

Source: ("for `M` large"). `sub_eventually` collects, at every level `j ≥ 1` with `J = J_j`,
`J₋ = J_{j-1}`, the conditions used on the subcubes: `J ≥ max(2, h₀)`, `J^{-1/2+γ₁} ≤ ε`, the same-sign bound
`C_cor((J₋/J)² + J₋^{-0.1}) + J^{-1/2+γ₁} ≤ ε`, `𝖺_{j-1} + C_tl(J₋^{-0.1} + J^{-0.0001}) ≤ ε`, `κ = J^{-10}/K ≤ 1/2`,
`τ(J^{-5} + 32κτ^{-2}) ≤ ε`, `J^{-7} + κ ≤ ε`, `τ·512/(4 - A²) ≤ 1/4`, the smallness of `J^{γ₁}` for Lemma 14.2
(`Asym`), and the bulk enlargement `≤ e₀`.
-/

@[expose] public section

open Filter

namespace QD.Lib.M9FullCore

/-- `C·J^a < ε` eventually, for `a < 0`. -/
lemma ev_small (C : ℝ) {a ε : ℝ} (ha : a < 0) (hε : 0 < ε) : ∀ᶠ J : ℝ in atTop, C * J ^ a < ε :=
  QD.Lib.RpowEventually.eventually_const_mul_rpow_lt C ha hε

/-- The conditions on one length `J`. -/
lemma sub_eventually_J {B γ₁ Ctl ε h₀ A : ℝ} (hB : 0 ≤ B) (hγ0 : 0 ≤ γ₁) (hγ : γ₁ < 0.0005) (hε : 0 < ε)
    (hA : A < 2) (hA0 : 0 ≤ A) :
    ∀ᶠ J : ℝ in atTop, 2 ≤ J ∧ h₀ ≤ J ∧ J ^ (-1 / 2 + γ₁) ≤ ε ∧
      J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2 ∧
      tauOf J * (J ^ (-5 : ℝ) + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ ε ∧
      J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ ε ∧
      tauOf J * (2 * (256 / (4 - A ^ 2))) ≤ 1 / 4 ∧ 1 ≤ J ^ γ₁ ∧ J ^ γ₁ < J ^ (0.001 : ℝ) ∧
      (∀ n : ℕ, (n : ℝ) ≤ J ^ (B ^ 3) →
        1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ γ₁) ^ 2 < J ^ (0.001 : ℝ)) ∧
      |Ctl| * J ^ (-0.1 : ℝ) ≤ ε / 4 ∧ |Ctl| * J ^ (-0.0001 : ℝ) ≤ ε / 4 := by
  set K := 2 * √((4 - A ^ 2) / 64) with hK
  have hK0 : 0 < K := by
    have : 0 < 4 - A ^ 2 := by nlinarith
    positivity
  have h1 := ev_small 1 (show (-1 / 2 + γ₁ : ℝ) < 0 by linarith) hε
  have h2 := ev_small K⁻¹ (show (-10 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
  have h3 := ev_small 1 (show (-7 : ℝ) < 0 by norm_num) (half_pos hε)
  have h4 := ev_small (32 * K⁻¹) (show (-6 : ℝ) < 0 by norm_num) (half_pos hε)
  have h5 := ev_small K⁻¹ (show (-10 : ℝ) < 0 by norm_num) (half_pos hε)
  have h6 := ev_small (2 * (256 / (4 - A ^ 2))) (show (-2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)
  have h8 := eventually_endnorm_factor_lt (pow_nonneg hB 3) 1 hγ0 (show 2 * γ₁ < 0.001 by linarith)
  have h9 := ev_small |Ctl| (show (-0.1 : ℝ) < 0 by norm_num) (show 0 < ε / 4 by positivity)
  have h10 := ev_small |Ctl| (show (-0.0001 : ℝ) < 0 by norm_num) (show 0 < ε / 4 by positivity)
  filter_upwards [h1, h2, h3, h4, h5, h6, h8, h9, h10, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop h₀]
    with J h1 h2 h3 h4 h5 h6 h8 h9 h10 hJ2 hJh
  have hJ0 : 0 < J := by linarith
  have hτ : tauOf J = J ^ (-2 : ℝ) := rfl
  have hτi : (tauOf J)⁻¹ = J ^ (2 : ℝ) := by rw [hτ, Real.rpow_neg hJ0.le, inv_inv]
  have hκ : J ^ (-10 : ℝ) / K = K⁻¹ * J ^ (-10 : ℝ) := by ring
  refine ⟨hJ2, hJh, by linarith, by rw [hκ]; linarith, ?_, ?_, by rw [hτ]; linarith, Real.one_le_rpow (by linarith) hγ0,
    ?_, fun n hn => ?_, h9.le, h10.le⟩
  · rw [hτi, hτ, hκ, ← Real.rpow_natCast (J ^ (2 : ℝ)) 2, ← Real.rpow_mul hJ0.le, mul_add]
    have a1 : J ^ (-2 : ℝ) * J ^ (-5 : ℝ) = J ^ (-7 : ℝ) := by rw [← Real.rpow_add hJ0]; norm_num
    have a3 : J ^ (-2 : ℝ) * J ^ (-10 : ℝ) * J ^ ((2 : ℝ) * ((2 : ℕ) : ℝ)) = J ^ (-8 : ℝ) := by
      rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]; norm_num
    have a2 : J ^ (-2 : ℝ) * (32 * (K⁻¹ * J ^ (-10 : ℝ)) * J ^ ((2 : ℝ) * ((2 : ℕ) : ℝ))) =
        32 * K⁻¹ * J ^ (-8 : ℝ) := by
      rw [← a3]; ring
    have a4 : J ^ (-8 : ℝ) ≤ J ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have a5 : 0 ≤ 32 * K⁻¹ := by positivity
    rw [a1, a2]
    nlinarith
  · rw [hκ]; linarith
  · exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  · simpa using h8 n hn

/-- The bulk enlargement tends to zero uniformly in the level. -/
lemma eventually_bulk_le {B Cbulk e₀ : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (he₀ : 0 < e₀) :
    ∀ᶠ M : ℕ in atTop, ∀ j, bulkEnlargement M B Cbulk j ≤ e₀ := by
  have ht := (QD.Lib.ErrorBoundSmall.tendsto_exp_neg_length (show (0 : ℝ) < 2 by norm_num)).const_mul (Cbulk * 2)
  rw [mul_zero] at ht
  have h1 := ht.eventually (gt_mem_nhds he₀)
  have h2 := (QD.Lib.ErrorBoundSmall.tendsto_exp_neg_length (show (0 : ℝ) < 2 by norm_num)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h1, h2] with M h1 h2 j
  have e : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) = Real.exp (-(2 * (M : ℝ) ^ (0.9 : ℝ))) := by
    rw [← Real.exp_mul]; unfold Numbers.lengthExp; ring_nf
  have hb := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC j (by rw [e]; exact h2)
  rw [e] at hb
  linarith

/-- **The numerical conditions of Step 1**, at every level `j ≥ 1`, for large `M`. -/
lemma sub_eventually {B γ₁ Ccor Ctl Ca Cbulk ε h₀ A e₀ : ℝ} (hB : 2 ≤ B) (hγ0 : 0 ≤ γ₁) (hγ : γ₁ < 0.0005)
    (hε : 0 < ε) (hA : A < 2) (hA0 : 0 ≤ A) (hC : 0 ≤ Cbulk) (he₀ : 0 < e₀) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      (let J := lengthJ M B j
      2 ≤ J ∧ h₀ ≤ J ∧ J ^ (-1 / 2 + γ₁) ≤ ε ∧
      J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2 ∧
      tauOf J * (J ^ (-5 : ℝ) + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ ε ∧
      J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ ε ∧
      tauOf J * (2 * (256 / (4 - A ^ 2))) ≤ 1 / 4 ∧ 1 ≤ J ^ γ₁ ∧ J ^ γ₁ < J ^ (0.001 : ℝ) ∧
      (∀ n : ℕ, (n : ℝ) ≤ J ^ (B ^ 3) →
        1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ γ₁) ^ 2 < J ^ (0.001 : ℝ))) ∧
      Ccor * ((lengthJ M B (j - 1) / lengthJ M B j) ^ 2 + lengthJ M B (j - 1) ^ (-0.1 : ℝ)) +
        lengthJ M B j ^ (-1 / 2 + γ₁) ≤ ε ∧
      errorBoundA M B Ca (j - 1) + Ctl * (lengthJ M B (j - 1) ^ (-0.1 : ℝ) + lengthJ M B j ^ (-0.0001 : ℝ)) ≤ ε ∧
      bulkEnlargement M B Cbulk j ≤ e₀ := by
  have hJ := QD.Lib.LengthLarge.eventually_forall_lengthJ (by linarith : (1 : ℝ) ≤ B)
    (sub_eventually_J (Ctl := Ctl) (h₀ := h₀) (by linarith : (0 : ℝ) ≤ B) hγ0 hγ hε hA hA0)
  filter_upwards [hJ, eventually_sameSign_small hB Ccor (show γ₁ ≤ 0.4 by linarith) hε,
    QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB Ca (half_pos hε), eventually_bulk_le hB hC he₀]
    with M hJ hs hea hbu j hj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12⟩ := hJ j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b11, -⟩ := hJ (j - 1)
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, hs j hj, ?_, hbu j⟩
  have h1 := hea (j - 1)
  have h2 : Ctl * (lengthJ M B (j - 1) ^ (-0.1 : ℝ) + lengthJ M B j ^ (-0.0001 : ℝ)) ≤
      |Ctl| * lengthJ M B (j - 1) ^ (-0.1 : ℝ) + |Ctl| * lengthJ M B j ^ (-0.0001 : ℝ) := by
    have hp1 : 0 ≤ lengthJ M B (j - 1) ^ (-0.1 : ℝ) := Real.rpow_nonneg (by
      have := Real.exp_pos ((M : ℝ) ^ Numbers.lengthExp * B ^ (j - 1))
      rw [← QD.Lib.BulkInterval.lengthJ_eq_exp] at this; exact this.le) _
    have hp2 : 0 ≤ lengthJ M B j ^ (-0.0001 : ℝ) := Real.rpow_nonneg (by
      have := Real.exp_pos ((M : ℝ) ^ Numbers.lengthExp * B ^ j)
      rw [← QD.Lib.BulkInterval.lengthJ_eq_exp] at this; exact this.le) _
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hp1) (mul_le_mul_of_nonneg_right (le_abs_self _) hp2)
  linarith

end QD.Lib.M9FullCore
