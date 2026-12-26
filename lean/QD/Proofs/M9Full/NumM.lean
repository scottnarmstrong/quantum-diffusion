module

public import QD.Proofs.M9Full.NumJ
public import QD.Lib.LengthLarge
public import QD.Lib.ErrorBoundForm
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.BulkInterval

/-!
# Lemma 14.20: the conditions on the two lengths `J₋ ≤ J = J₋^B`

`numM`: for large `M` and every level `j ≥ 1`, the repeated error at the scale `M^{-0.43}` (the corrected branch gives
`C(J₋ / J)² + C J₋^{-0.1}`, and `M ≤ J₋^{0.1}`), and the smallness of `𝖾_{j-1}`, `a_{j-1}` with the corrections.
`ord_rpow`: the exponents of (14.38).
-/

@[expose] public section

open Filter

namespace QD.M9Full

lemma lengthJ_pred (M : ℕ) (B : ℝ) {j : ℕ} (hj : 1 ≤ j) : lengthJ M B j = lengthJ M B (j - 1) ^ B := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]; rfl

lemma errorBoundE_nonneg (M : ℕ) {B Ce γ₃ : ℝ} (hB : 1 ≤ B) (hCe : 0 ≤ Ce) (j : ℕ) :
    0 ≤ errorBoundE M B Ce γ₃ j := by
  have hL : ∀ i, 1 ≤ lengthJ M B i := fun i =>
    (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB i)
  unfold errorBoundE
  refine add_nonneg (by positivity) (mul_nonneg hCe (Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_))
  · exact Real.rpow_nonneg (Real.log_nonneg (hL _)) _
  · exact Real.rpow_nonneg (by linarith [hL (i + 1)]) _

lemma lengthJ_le_succ (M : ℕ) {B : ℝ} (hB : 1 ≤ B) {j : ℕ} (hj : 1 ≤ j) : lengthJ M B (j - 1) ≤ lengthJ M B j := by
  have h1 : 1 ≤ lengthJ M B (j - 1) :=
    (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB _)
  rw [lengthJ_pred M B hj]
  have := Real.rpow_le_rpow_of_exponent_le h1 hB
  rwa [Real.rpow_one] at this

/-- The exponents of (14.38). -/
lemma ord_rpow {J Jm B γ₂ γ₃ : ℝ} (hJm : 1 ≤ Jm) (hJ : J = Jm ^ B) (hB : 1 ≤ B) (hγ3 : 0 < γ₃)
    (h1 : 10 * γ₃ ≤ γ₂) (h2 : 10 * γ₃ ≤ 1 / (10 * B)) (h3 : 10 * γ₃ ≤ 0.1) :
    J ^ (-1 : ℝ) ≤ J ^ (-(4 * γ₃)) ∧ J ^ (-0.35 : ℝ) ≤ J ^ (-(4 * γ₃)) ∧
      J ^ (-γ₂) ≤ J ^ (-(4 * γ₃)) ∧ Jm ^ (-0.1 : ℝ) ≤ J ^ (-(4 * γ₃)) := by
  have hJ1 : 1 ≤ J := hJ ▸ Real.one_le_rpow hJm (by linarith)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith), Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith), ?_⟩
  rw [hJ, ← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hJm ?_
  have hB0 : 0 < 10 * B := by linarith
  have : 100 * B * γ₃ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h2 hB0.le
    rw [mul_one_div_cancel hB0.ne'] at h
    linarith
  nlinarith

/-- The algebra of the repeated error. -/
lemma pp_alg {τ a b k e s27 y Cc D : ℝ} (hτ : 0 < τ) (h27 : s27 ≤ 6) (h270 : 0 ≤ s27) (ha : τ * a ≤ y)
    (hb : b ≤ (1 + 2 * Cc) * y) (hk : τ * (32 * k * τ⁻¹ ^ 2) ≤ D * y) (he : τ * e ≤ e * y) (hy : 0 ≤ y)
    (hCc : 0 ≤ Cc) (hD : 0 ≤ D) (he0 : 0 ≤ e) :
    τ * (a + s27 * ((a + b / τ + 32 * k * τ⁻¹ ^ 2) + e) + 32 * k * τ⁻¹ ^ 2) ≤
      (1 + 6 * (1 + (1 + 2 * Cc) + D + e) + D) * y := by
  have e1 : τ * (a + s27 * ((a + b / τ + 32 * k * τ⁻¹ ^ 2) + e) + 32 * k * τ⁻¹ ^ 2) =
      τ * a + s27 * (τ * a + τ * (b / τ) + τ * (32 * k * τ⁻¹ ^ 2) + τ * e) + τ * (32 * k * τ⁻¹ ^ 2) := by ring
  rw [e1, mul_div_cancel₀ b hτ.ne']
  have hU : τ * a + b + τ * (32 * k * τ⁻¹ ^ 2) + τ * e ≤ y + (1 + 2 * Cc) * y + D * y + e * y := by linarith
  have hU0 : 0 ≤ y + (1 + 2 * Cc) * y + D * y + e * y := by positivity
  have h1 := mul_le_mul_of_nonneg_left hU h270
  have h2 := mul_le_mul_of_nonneg_right h27 hU0
  nlinarith

/-- The powers in the repeated error, at `J = x^B`. -/
lemma pp_rpow {x B γ₁ cA Ccor e : ℝ} (hx : 1 ≤ x) (hB : 2 ≤ B) (hγ : -1 / 2 + γ₁ ≤ -0.1) (hcA : 0 < cA)
    (he : 0 ≤ e) :
    tauOf (x ^ B) * (x ^ B) ^ (-5 : ℝ) ≤ x ^ (-0.1 : ℝ) ∧
      (x ^ B) ^ (-1 / 2 + γ₁) + Ccor * ((x / x ^ B) ^ 2 + x ^ (-0.1 : ℝ)) ≤ (1 + 2 * |Ccor|) * x ^ (-0.1 : ℝ) ∧
      tauOf (x ^ B) * (32 * ((x ^ B) ^ (-10 : ℝ) / cA) * (tauOf (x ^ B))⁻¹ ^ 2) ≤ 32 / cA * x ^ (-0.1 : ℝ) ∧
      tauOf (x ^ B) * e ≤ e * x ^ (-0.1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set J := x ^ B with hJdef
  have hJx : x ≤ J := by
    have := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ B by linarith)
    rwa [Real.rpow_one] at this
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have low : ∀ c : ℝ, c ≤ -0.1 → J ^ c ≤ x ^ (-0.1 : ℝ) := fun c hc =>
    (Real.rpow_le_rpow_of_exponent_le hJ1 hc).trans (Real.rpow_le_rpow_of_nonpos hx0 hJx (by norm_num))
  have hτ : tauOf J = J ^ (-2 : ℝ) := rfl
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hy0 : 0 ≤ x ^ (-0.1 : ℝ) := Real.rpow_nonneg hx0.le _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg hJ0.le _) hτ1).trans (low _ (by norm_num))
  · have hq : x / J ≤ x ^ (-0.1 : ℝ) := by
      have e1 : x / J = x ^ (1 - B) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hq0 : 0 ≤ x / J := by positivity
    have hq1 : x / J ≤ 1 := (div_le_one hJ0).2 hJx
    have hsq : (x / J) ^ 2 ≤ x / J := pow_le_of_le_one hq0 hq1 (by norm_num)
    have hs : (x / J) ^ 2 + x ^ (-0.1 : ℝ) ≤ 2 * x ^ (-0.1 : ℝ) := by linarith
    have hs0 : 0 ≤ (x / J) ^ 2 + x ^ (-0.1 : ℝ) := by positivity
    have hC := mul_le_mul (le_abs_self Ccor) hs hs0 (abs_nonneg _)
    have h1 := low (-1 / 2 + γ₁) hγ
    nlinarith
  · have einv : (tauOf J)⁻¹ = J ^ (2 : ℝ) := by rw [hτ, Real.rpow_neg hJ0.le, inv_inv]
    have e2 : tauOf J * (32 * (J ^ (-10 : ℝ) / cA) * (tauOf J)⁻¹ ^ 2) = 32 / cA * J ^ (-8 : ℝ) := by
      have : tauOf J * (tauOf J)⁻¹ ^ 2 = (tauOf J)⁻¹ := by field_simp
      calc tauOf J * (32 * (J ^ (-10 : ℝ) / cA) * (tauOf J)⁻¹ ^ 2)
          = 32 / cA * J ^ (-10 : ℝ) * (tauOf J * (tauOf J)⁻¹ ^ 2) := by ring
        _ = 32 / cA * J ^ (-8 : ℝ) := by
          rw [this, einv, mul_assoc, ← Real.rpow_add hJ0]; norm_num
    rw [e2]
    exact mul_le_mul_of_nonneg_left (low _ (by norm_num)) (by positivity)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (low _ (by norm_num)) he

/-- **The conditions on the two lengths.** -/
lemma numM {B γ₁ γ₃ Ccor Ce Ca e v₀ cA : ℝ} (hB : 2 ≤ B) (hγ : -1 / 2 + γ₁ ≤ -0.1) (hγ3 : 0 < γ₃)
    (he : 0 ≤ e) (hv₀ : 0 < v₀) (hcA : 0 < cA) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      tauOf (lengthJ M B j) * (lengthJ M B j ^ (-5 : ℝ) + √27 * ((lengthJ M B j ^ (-5 : ℝ) +
        (lengthJ M B j ^ (-1 / 2 + γ₁) + Ccor * ((lengthJ M B (j - 1) / lengthJ M B j) ^ 2 +
          lengthJ M B (j - 1) ^ (-0.1 : ℝ))) / tauOf (lengthJ M B j) +
        32 * (lengthJ M B j ^ (-10 : ℝ) / cA) * (tauOf (lengthJ M B j))⁻¹ ^ 2) + e) +
        32 * (lengthJ M B j ^ (-10 : ℝ) / cA) * (tauOf (lengthJ M B j))⁻¹ ^ 2) ≤ (M : ℝ) ^ (-Numbers.sameSignExp) ∧
      errorBoundE M B Ce γ₃ (j - 1) + |Ccor| * (lengthJ M B (j - 1) ^ (-0.1 : ℝ) + lengthJ M B j ^ (-0.4 : ℝ)) ≤ 1 ∧
      errorBoundA M B Ca (j - 1) + Ccor * lengthJ M B (j - 1) ^ (-0.1 : ℝ) ≤ v₀ := by
  set CP := 1 + 6 * (1 + (1 + 2 * |Ccor|) + 32 / cA + e) + 32 / cA with hCP
  have hB1 : 1 ≤ B := by linarith
  have hx : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ CP ≤ x ^ (0.057 : ℝ) ∧ 2 * |Ccor| * x ^ (-0.1 : ℝ) ≤ 1 / 2 ∧
      |Ccor| * x ^ (-0.1 : ℝ) ≤ v₀ / 2 := by
    have t1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.1 by norm_num)).const_mul (2 * |Ccor|)
    have t2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.1 by norm_num)).const_mul (|Ccor|)
    rw [mul_zero] at t1 t2
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.057 by norm_num)).eventually_ge_atTop CP,
      t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), t2.eventually (ge_mem_nhds (half_pos hv₀))]
      with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hx,
    QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 (show (0 : ℝ) < 0.1 by norm_num),
    QD.Lib.ErrorBoundForm.eventually_errorBoundE_le (by linarith : (1 : ℝ) < B) hγ3 Ce,
    QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB Ca (half_pos hv₀),
    (QD.Lib.ErrorBoundForm.tendsto_natCast_rpow_neg (show (0 : ℝ) < 0.41 by norm_num)).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 1] with M hX hMx hE hA hM41 hM1 j hj
  obtain ⟨hx1, hCPx, hx2, hx3⟩ := hX (j - 1)
  have hMx' := hMx (j - 1)
  have hE' := hE (j - 1)
  have hA' := hA (j - 1)
  rw [lengthJ_pred M B hj]
  set x := lengthJ M B (j - 1) with hxdef
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ x ^ (-0.1 : ℝ) := Real.rpow_nonneg hx0.le _
  obtain ⟨r1, r2, r3, r4⟩ := pp_rpow (Ccor := Ccor) hx1 hB hγ hcA he
  have hJx : x ≤ x ^ B := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hB1
    rwa [Real.rpow_one] at this
  refine ⟨?_, ?_, ?_⟩
  · have hP := pp_alg (Real.rpow_pos_of_pos (lt_of_lt_of_le hx0 hJx) _) QD.Lib.M9FullCore.sqrt27_le (Real.sqrt_nonneg _) r1 r2 r3 r4
      hy0 (abs_nonneg _) (by positivity) he
    refine hP.trans ?_
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have h1 : CP * x ^ (-0.1 : ℝ) ≤ x ^ (0.057 : ℝ) * x ^ (-0.1 : ℝ) := mul_le_mul_of_nonneg_right hCPx hy0
    have h2 : x ^ (0.057 : ℝ) * x ^ (-0.1 : ℝ) = (x ^ (0.1 : ℝ)) ^ (-0.43 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]; norm_num
    have h3 : (x ^ (0.1 : ℝ)) ^ (-0.43 : ℝ) ≤ (M : ℝ) ^ (-0.43 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hM0 hMx' (by norm_num)
    unfold Numbers.sameSignExp
    linarith
  · have h4 : (x ^ B) ^ (-0.4 : ℝ) ≤ x ^ (-0.1 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (hx1.trans hJx) (by norm_num)).trans
        (Real.rpow_le_rpow_of_nonpos hx0 hJx (by norm_num))
    have h5 : |Ccor| * (x ^ (-0.1 : ℝ) + (x ^ B) ^ (-0.4 : ℝ)) ≤ 2 * |Ccor| * x ^ (-0.1 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h4 (abs_nonneg Ccor)
      nlinarith
    linarith
  · have h5 : Ccor * x ^ (-0.1 : ℝ) ≤ |Ccor| * x ^ (-0.1 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith

end QD.M9Full
