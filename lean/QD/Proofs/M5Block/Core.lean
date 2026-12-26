module

public import QD.Proofs.M5Block.Shift
public import QD.Proofs.M5Block.Noise
public import QD.Proofs.M5Block.Harmonic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Step 2 of Lemma 9.8: from the real axis to `w = i`, and `ε ↓ 0`

Paper. For `0 < ε` and `Im w ≥ 0` let
`𝓛_ε(w) = det(Ψ + H - wΦ - i(1+ε)) / det(Ψ + H - wΦ - iε)`. It is holomorphic in `w`, bounded by `(1 + 1/ε)^M`, and without
zeros. A bound for `E|𝓛_ε(t)|^{1/8}` uniform in real `t` passes to `w = i` by the mean value inequality on the disk
(`rpow_norm_le_boundary`) and Tonelli; Fatou's lemma as `ε ↓ 0` gives the bound of (9.20).
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Matrix ENNReal ComplexOrder

namespace QD.M5Block

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The denominator matrix `Ψ + H - wΦ - iε`. -/
noncomputable def denM (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) (g : n × n → ℝ) (w : ℂ) : Matrix n n ℂ :=
  Ψ + gue s g - w • Φ - (I * ε : ℂ) • (1 : Matrix n n ℂ)

/-- The quotient `𝓛_ε(w)`. -/
noncomputable def Lq (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) (g : n × n → ℝ) (w : ℂ) : ℂ :=
  (denM Ψ Φ s ε g w - I • (1 : Matrix n n ℂ)).det / (denM Ψ Φ s ε g w).det

lemma differentiable_det_sub_smul (X B : Matrix n n ℂ) : Differentiable ℂ fun w : ℂ => (X - w • B).det := by
  have h : ∀ w : ℂ, (X - w • B).det =
      Polynomial.eval w (X.map Polynomial.C - (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det := by
    intro w
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  simp_rw [h]
  exact Polynomial.differentiable _

omit [Fintype n] in
lemma denM_eq (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) (g : n × n → ℝ) (w : ℂ) :
    denM Ψ Φ s ε g w = (Ψ + gue s g - w.re • Φ) - I • (w.im • Φ) - (I * ε : ℂ) • (1 : Matrix n n ℂ) := by
  have hw : w • Φ = w.re • Φ + I • (w.im • Φ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im w]
    ring
  rw [denM, hw]
  abel

omit [Fintype n] in
lemma denM_eq_sub (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) (g : n × n → ℝ) (w : ℂ) :
    denM Ψ Φ s ε g w = (Ψ + gue s g - (I * ε : ℂ) • (1 : Matrix n n ℂ)) - w • Φ := by
  rw [denM]
  abel

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_real_smul {Φ : Matrix n n ℂ} (hΦ : Φ.IsHermitian) (r : ℝ) : (r • Φ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hΦ.eq, star_trivial]

section Props

variable {Ψ Φ : Matrix n n ℂ} (s : ℝ) {ε : ℝ} (g : n × n → ℝ)

omit [Fintype n] [DecidableEq n] in
lemma herm_part (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (w : ℂ) : (Ψ + gue s g - w.re • Φ).IsHermitian :=
  (hΨ.add (gue_isHermitian s g)).sub (isHermitian_real_smul hΦ.isHermitian _)

omit [Fintype n] [DecidableEq n] in
lemma psd_part (hΦ : Φ.PosSemidef) {w : ℂ} (hw : 0 ≤ w.im) : (w.im • Φ).PosSemidef := hΦ.smul hw

lemma det_denM_ne_zero (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (hε : 0 < ε) {w : ℂ} (hw : 0 ≤ w.im) : (denM Ψ Φ s ε g w).det ≠ 0 := by
  rw [denM_eq]
  exact det_shift_ne_zero (herm_part s g hΨ hΦ w) (psd_part hΦ hw) hε

lemma det_numM_ne_zero (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (hε : 0 < ε) {w : ℂ} (hw : 0 ≤ w.im) : (denM Ψ Φ s ε g w - I • (1 : Matrix n n ℂ)).det ≠ 0 := by
  have h : denM Ψ Φ s ε g w - I • (1 : Matrix n n ℂ) =
      (Ψ + gue s g - w.re • Φ) - I • (w.im • Φ) - (I * ((ε + 1 : ℝ)) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [denM_eq, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  rw [h]
  exact det_shift_ne_zero (herm_part s g hΨ hΦ w) (psd_part hΦ hw) (by linarith)

lemma norm_Lq_le (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (hε : 0 < ε) {w : ℂ} (hw : 0 ≤ w.im) : ‖Lq Ψ Φ s ε g w‖ ≤ (1 + 1 / ε) ^ Fintype.card n := by
  rw [Lq, denM_eq]
  exact norm_det_div_shift_le (herm_part s g hΨ hΦ w) (psd_part hΦ hw) hε

lemma differentiable_det_denM : Differentiable ℂ fun w => (denM Ψ Φ s ε g w).det := by
  simp_rw [denM_eq_sub]
  exact differentiable_det_sub_smul _ _

lemma differentiable_det_numM : Differentiable ℂ fun w => (denM Ψ Φ s ε g w - I • (1 : Matrix n n ℂ)).det := by
  have h : ∀ w, denM Ψ Φ s ε g w - I • (1 : Matrix n n ℂ) =
      (Ψ + gue s g - (I * ε : ℂ) • (1 : Matrix n n ℂ) - I • (1 : Matrix n n ℂ)) - w • Φ := by
    intro w
    rw [denM_eq_sub]
    abel
  simp_rw [h]
  exact differentiable_det_sub_smul _ _

/-- The mean value inequality for `𝓛_ε` at `w = i`. -/
lemma rpow_norm_Lq_le (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (hε : 0 < ε) :
    ‖Lq Ψ Φ s ε g I‖ ^ (1 / 8 : ℝ) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0)..(2 * Real.pi), ‖Lq Ψ Φ s ε g (cay (circleMap 0 1 θ))‖ ^ (1 / 8 : ℝ) := by
  have hden := differentiable_det_denM (Ψ := Ψ) (Φ := Φ) s (ε := ε) g
  have hnum := differentiable_det_numM (Ψ := Ψ) (Φ := Φ) s (ε := ε) g
  refine rpow_norm_le_boundary (K := (1 + 1 / ε) ^ Fintype.card n) (by norm_num) ?_ ?_ ?_ ?_
  · intro w hw
    exact (hnum w).differentiableWithinAt.div (hden w).differentiableWithinAt
      (det_denM_ne_zero s g hΨ hΦ hε (le_of_lt hw))
  · intro w hw
    exact (hnum w).continuousAt.continuousWithinAt.div (hden w).continuousAt.continuousWithinAt
      (det_denM_ne_zero s g hΨ hΦ hε hw)
  · intro w hw
    exact div_ne_zero (det_numM_ne_zero s g hΨ hΦ hε hw.le) (det_denM_ne_zero s g hΨ hΦ hε hw.le)
  · intro w hw
    exact norm_Lq_le s g hΨ hΦ hε hw

end Props

lemma continuous_det_denM_joint (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) :
    Continuous fun q : (n × n → ℝ) × ℂ => (denM Ψ Φ s ε q.1 q.2).det := by
  unfold denM
  have hg : Continuous fun q : (n × n → ℝ) × ℂ => gue s q.1 := (continuous_gue (n := n) s).comp continuous_fst
  refine Continuous.matrix_det ?_
  fun_prop

lemma continuous_det_numM_joint (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) :
    Continuous fun q : (n × n → ℝ) × ℂ => (denM Ψ Φ s ε q.1 q.2 - I • (1 : Matrix n n ℂ)).det := by
  unfold denM
  have hg : Continuous fun q : (n × n → ℝ) × ℂ => gue s q.1 := (continuous_gue (n := n) s).comp continuous_fst
  refine Continuous.matrix_det ?_
  fun_prop

lemma measurable_Lq_joint (Ψ Φ : Matrix n n ℂ) (s ε : ℝ) :
    Measurable fun q : (n × n → ℝ) × ℂ => Lq Ψ Φ s ε q.1 q.2 :=
  (continuous_det_numM_joint Ψ Φ s ε).measurable.div (continuous_det_denM_joint Ψ Φ s ε).measurable

lemma im_cay_circleMap (θ : ℝ) : (cay (circleMap 0 1 θ)).im = 0 := by
  rw [im_cay_of_ne, norm_circleMap_zero, abs_one]
  norm_num

/-- From the real axis to `w = i`, for fixed `ε`. -/
theorem lintegral_Lq_I_le {Ψ Φ : Matrix n n ℂ} (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    {KA : ℝ≥0∞} (hA : ∀ t : ℝ, ∫⁻ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g t‖ ^ (1 / 8 : ℝ)) ∂noise n ≤ KA) :
    ∫⁻ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g I‖ ^ (1 / 8 : ℝ)) ∂noise n ≤ KA := by
  set h : (n × n → ℝ) → ℝ → ℝ := fun g θ => ‖Lq Ψ Φ s ε g (cay (circleMap 0 1 θ))‖ ^ (1 / 8 : ℝ) with hh
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmeas : Measurable (Function.uncurry h) := by
    have hc : Measurable fun q : (n × n → ℝ) × ℝ => (q.1, cay (circleMap 0 1 q.2)) := by
      refine measurable_fst.prodMk ?_
      have : Measurable cay := by
        unfold cay
        exact (measurable_const.mul (measurable_const.add measurable_id)).div (measurable_const.sub measurable_id)
      exact this.comp ((continuous_circleMap 0 1).measurable.comp measurable_snd)
    exact ((measurable_Lq_joint Ψ Φ s ε).comp hc).norm.pow_const _
  have hbound : ∀ g θ, h g θ ≤ ((1 + 1 / ε) ^ Fintype.card n) ^ (1 / 8 : ℝ) := fun g θ =>
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_Lq_le s g hΨ hΦ hε (by rw [im_cay_circleMap])) (by norm_num)
  have hstep : ∀ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g I‖ ^ (1 / 8 : ℝ)) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (h g θ) := by
    intro g
    refine (ENNReal.ofReal_le_ofReal (rpow_norm_Lq_le s g hΨ hΦ hε)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hpi.le]
    congr 1
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun θ => by positivity)
    refine Measure.integrableOn_of_bounded (M := ((1 + 1 / ε) ^ Fintype.card n) ^ (1 / 8 : ℝ))
      measure_Ioc_lt_top.ne ?_ (Eventually.of_forall fun θ => ?_)
    · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound g θ
  refine (lintegral_mono hstep).trans ?_
  rw [lintegral_const_mul _ ?_]
  swap
  · exact (hmeas.ennreal_ofReal.lintegral_prod_right')
  rw [lintegral_lintegral_swap (hmeas.ennreal_ofReal.aemeasurable)]
  have hin : ∀ θ, ∫⁻ g, ENNReal.ofReal (h g θ) ∂noise n ≤ KA := by
    intro θ
    have e : cay (circleMap 0 1 θ) = ((cay (circleMap 0 1 θ)).re : ℂ) := by
      apply Complex.ext <;> simp [im_cay_circleMap]
    simp only [hh]
    rw [e]
    exact hA _
  calc ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ g, ENNReal.ofReal (h g θ) ∂noise n
      ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ _θ in Set.Ioc 0 (2 * Real.pi), KA :=
        mul_le_mul' le_rfl (lintegral_mono hin)
    _ = KA := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
          sub_zero, mul_comm KA, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one, one_mul]

lemma enorm_div_rpow_eq {a b : ℂ} (hb : b ≠ 0) (p : ℝ) (hp : 0 ≤ p) :
    (‖a‖ₑ / ‖b‖ₑ) ^ p = ENNReal.ofReal (‖a / b‖ ^ p) := by
  rw [norm_div, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ENNReal.ofReal_div_of_pos (norm_pos_iff.2 hb), ofReal_norm, ofReal_norm]

/-- Step 2 of Lemma 9.8: a bound on the real axis, uniform in `0 < ε < 1`, gives the bound of (9.20). -/
theorem lintegral_block_le {Ψ Φ : Matrix n n ℂ} (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) (s : ℝ) {KA : ℝ≥0∞}
    (hA : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
      ∫⁻ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g t‖ ^ (1 / 8 : ℝ)) ∂noise n ≤ KA)
    (hD0 : ∀ᵐ g ∂noise n, (Ψ + gue s g - I • Φ).det ≠ 0) :
    ∫⁻ g, (‖(Ψ + gue s g - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + gue s g - I • Φ).det‖ₑ) ^ (1 / 8 : ℝ)
      ∂noise n ≤ KA := by
  set εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) / 2 with hεk
  have hpos : ∀ k, 0 < εk k := fun k => by positivity
  have hlt : ∀ k, εk k < 1 := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [hεk]
    linarith
  have hεt : Tendsto εk atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    rwa [zero_div] at this
  set f : ℕ → (n × n → ℝ) → ℝ≥0∞ := fun k g => ENNReal.ofReal (‖Lq Ψ Φ s (εk k) g I‖ ^ (1 / 8 : ℝ)) with hf
  have hI : ∀ k, ∫⁻ g, f k g ∂noise n ≤ KA := fun k =>
    lintegral_Lq_I_le hΨ hΦ s (hpos k) (hA _ (hpos k) (hlt k))
  have hmeas : ∀ k, Measurable (f k) := fun k =>
    (((measurable_Lq_joint Ψ Φ s (εk k)).comp (measurable_id.prodMk measurable_const)).norm.pow_const
      _).ennreal_ofReal
  have hlim : ∀ g, (Ψ + gue s g - I • Φ).det ≠ 0 → Tendsto (fun k => f k g) atTop
      (𝓝 ((‖(Ψ + gue s g - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + gue s g - I • Φ).det‖ₑ) ^ (1 / 8 : ℝ))) := by
    intro g hg
    have hden : Continuous fun ε : ℝ => (denM Ψ Φ s ε g I).det := by
      unfold denM
      exact Continuous.matrix_det (by fun_prop)
    have hnum : Continuous fun ε : ℝ => (denM Ψ Φ s ε g I - I • (1 : Matrix n n ℂ)).det := by
      unfold denM
      exact Continuous.matrix_det (by fun_prop)
    have h0 : denM Ψ Φ s 0 g I = Ψ + gue s g - I • Φ := by simp [denM]
    have hden0 : (denM Ψ Φ s 0 g I).det ≠ 0 := by rwa [h0]
    have hL : Tendsto (fun ε : ℝ => Lq Ψ Φ s ε g I) (𝓝 0) (𝓝 (Lq Ψ Φ s 0 g I)) :=
      (hnum.continuousAt.div hden.continuousAt hden0).tendsto
    have hc : Continuous fun x : ℂ => ENNReal.ofReal (‖x‖ ^ (1 / 8 : ℝ)) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))
    have := (hc.tendsto _).comp (hL.comp hεt)
    rw [enorm_div_rpow_eq hg _ (by norm_num)]
    have e : Lq Ψ Φ s 0 g I = (Ψ + gue s g - I • Φ - I • (1 : Matrix n n ℂ)).det / (Ψ + gue s g - I • Φ).det := by
      unfold Lq
      rw [h0]
    rw [e] at this
    exact this
  calc ∫⁻ g, (‖(Ψ + gue s g - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + gue s g - I • Φ).det‖ₑ) ^ (1 / 8 : ℝ)
        ∂noise n = ∫⁻ g, liminf (fun k => f k g) atTop ∂noise n :=
        lintegral_congr_ae (hD0.mono fun g hg => ((hlim g hg).liminf_eq).symm)
    _ ≤ liminf (fun k => ∫⁻ g, f k g ∂noise n) atTop := lintegral_liminf_le hmeas
    _ ≤ KA := liminf_le_of_frequently_le' (Frequently.of_forall hI)

end QD.M5Block
