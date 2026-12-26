module

public import QD.Proofs.M5Groups.Moments
public import QD.Statements.Background.CarberyWright
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One group: the inverse moment of a complex polynomial of degree at most two

From Carbery–Wright (a hypothesis) for the real or imaginary part of larger second moment, and the layer-cake formula:
`𝔼|P|^{-a} ≤ K₁ (𝔼|P|²)^{-a/2}` for `0 < a < 1/2` and `deg P ≤ 2`, with `K₁` depending only on `a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Set

namespace QD.M5Groups

variable {κ : Type} [Fintype κ]

/-- The second moment `𝔼|p|²`. -/
noncomputable def m2 (p : MvPolynomial κ ℂ) : ℝ := ∫ x, ‖evalR p x‖ ^ 2 ∂stdGaussianVec κ

lemma m2_nonneg (p : MvPolynomial κ ℂ) : 0 ≤ m2 p := integral_nonneg fun _ => by positivity

omit [Fintype κ] in
lemma enorm_rpow_neg (z : ℂ) (a : ℝ) : ‖z‖ₑ ^ (-a) = ENNReal.ofReal (‖z‖ ^ 2) ^ (-(a / 2)) := by
  rw [← enorm_rpow_two, ← ENNReal.rpow_mul]
  congr 1
  ring

/-- The Carbery–Wright constant. -/
noncomputable def cwConst (h : QD.CarberyWright.Stmt) : ℝ := h.choose

/-- Small balls of `P`, from Carbery–Wright for a real polynomial `R` with `|R| ≤ |P|` carrying half of `𝔼|P|²`. -/
lemma small_ball_of_real (h : QD.CarberyWright.Stmt) (P : MvPolynomial κ ℂ) (R : MvPolynomial κ ℝ)
    (hdeg : R.totalDegree ≤ 2) (hle : ∀ x, |eval x R| ≤ ‖evalR P x‖)
    (hhalf : m2 P ≤ 2 * ∫ x, (eval x R) ^ 2 ∂stdGaussianVec κ) (hpos : 0 < m2 P) {ε : ℝ} (hε : 0 < ε) :
    stdGaussianVec κ {x | ‖evalR P x‖ ≤ ε * √(m2 P / 2)} ≤
      ENNReal.ofReal (|cwConst h| * ε ^ (1 / 2 : ℝ)) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  set σ2 := ∫ x, (eval x R) ^ 2 ∂stdGaussianVec κ
  have hint : Integrable (fun x => (eval x R) ^ 2) (stdGaussianVec κ) := by
    refine (integrable_norm_evalR_sq P).mono' ((MvPolynomial.continuous_eval R).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle x) 2
  have hσ : m2 P / 2 ≤ σ2 := by linarith
  have hR : R ≠ 0 := by
    rintro rfl
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, σ2] at hσ
    linarith
  have hlin : ∫⁻ y, ‖eval y R‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ = ENNReal.ofReal σ2 := by
    have : ∀ y, ‖eval y R‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((eval y R) ^ 2) := fun y => by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← sq_abs]
      norm_cast
    simp_rw [this]
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hsq : (ENNReal.ofReal σ2) ^ (1 / 2 : ℝ) = ENNReal.ofReal √σ2 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [m2_nonneg P]) (by norm_num), Real.sqrt_eq_rpow]
  have hC := h.choose_spec κ R hdeg hR ε hε
  rw [hlin, hsq] at hC
  refine le_trans (measure_mono fun x hx => ?_) (hC.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq] at hx ⊢
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hε.le]
    refine ENNReal.ofReal_le_ofReal ((hle x).trans (hx.trans ?_))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσ) hε.le
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- Small balls of a nonzero complex polynomial of degree at most two. -/
lemma small_ball (h : QD.CarberyWright.Stmt) (P : MvPolynomial κ ℂ) (hdeg : P.totalDegree ≤ 2) (hpos : 0 < m2 P)
    {ε : ℝ} (hε : 0 < ε) :
    stdGaussianVec κ {x | ‖evalR P x‖ ≤ ε * √(m2 P / 2)} ≤
      ENNReal.ofReal (|cwConst h| * ε ^ (1 / 2 : ℝ)) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  have hre : Integrable (fun x => (evalR P x).re ^ 2) (stdGaussianVec κ) :=
    (integrable_norm_evalR_sq P).mono' (((Complex.continuous_re.comp (continuous_evalR P)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have him : Integrable (fun x => (evalR P x).im ^ 2) (stdGaussianVec κ) :=
    (integrable_norm_evalR_sq P).mono' (((Complex.continuous_im.comp (continuous_evalR P)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
  have hsum : m2 P = (∫ x, (evalR P x).re ^ 2 ∂stdGaussianVec κ) + ∫ x, (evalR P x).im ^ 2 ∂stdGaussianVec κ := by
    rw [m2, ← integral_add hre him]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  by_cases hc : m2 P ≤ 2 * ∫ x, (evalR P x).re ^ 2 ∂stdGaussianVec κ
  · refine small_ball_of_real h P (reP P) ((totalDegree_reP_le P).trans hdeg) (fun x => ?_) ?_ hpos hε
    · rw [eval_reP]; exact Complex.abs_re_le_norm _
    · simp_rw [eval_reP]; exact hc
  · refine small_ball_of_real h P (imP P) ((totalDegree_imP_le P).trans hdeg) (fun x => ?_) ?_ hpos hε
    · rw [eval_imP]; exact Complex.abs_im_le_norm _
    · simp_rw [eval_imP]; linarith

/-- The polynomial vanishes only on a null set. -/
lemma ae_ne_zero (h : QD.CarberyWright.Stmt) (P : MvPolynomial κ ℂ) (hdeg : P.totalDegree ≤ 2) (hpos : 0 < m2 P) :
    ∀ᵐ x ∂stdGaussianVec κ, evalR P x ≠ 0 := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  set e : ℝ := ((δ : ℝ) / (|cwConst h| + 1)) ^ 2
  have he : 0 < e := by positivity
  refine (measure_mono fun x hx => ?_).trans ((small_ball h P hdeg hpos he).trans ?_)
  · simp only [ne_eq, not_not, mem_ofPred_eq] at hx ⊢
    rw [hx, norm_zero]
    positivity
  · rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have : e ^ (1 / 2 : ℝ) = (δ : ℝ) / (|cwConst h| + 1) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [NNReal.coe_nonneg δ]

/-- The tail integral `∫_1^∞ C t^{-1/(2a)} dt`. -/
lemma lintegral_tail_le {a c : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (c * t ^ (-(1 / (2 * a)))) ≤ ENNReal.ofReal (c / (1 - 2 * a)) := by
  have he : -(1 / (2 * a)) < -1 := by
    rw [neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    linarith
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-(1 / (2 * a)))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he one_pos).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have : (0 : ℝ) < t := lt_trans one_pos ht
      positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he one_pos, Real.one_rpow]
  have h1 : -(1 / (2 * a)) + 1 = -((1 - 2 * a) / (2 * a)) := by field_simp; ring
  rw [h1, neg_div_neg_eq, one_div_div]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith)

/-- The constant of one group. -/
noncomputable def oneConst (h : QD.CarberyWright.Stmt) (a : ℝ) : ℝ := 2 * (1 + |cwConst h| / (1 - 2 * a))

lemma one_le_oneConst (h : QD.CarberyWright.Stmt) {a : ℝ} (ha : a < 1 / 2) : 1 ≤ oneConst h a := by
  have : 0 ≤ |cwConst h| / (1 - 2 * a) := div_nonneg (abs_nonneg _) (by linarith)
  rw [oneConst]
  linarith

/-- **One group.** `𝔼|P|^{-a} ≤ K₁ (𝔼|P|²)^{-a/2}` for `deg P ≤ 2`; the right side is `∞` when `P = 0`. -/
theorem lintegral_rpow_neg_le_one (h : QD.CarberyWright.Stmt) {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (P : MvPolynomial κ ℂ) (hdeg : P.totalDegree ≤ 2) :
    ∫⁻ x, ‖evalR P x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
      ENNReal.ofReal (oneConst h a) * ENNReal.ofReal (m2 P) ^ (-(a / 2)) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  have hK : 0 < oneConst h a := lt_of_lt_of_le one_pos (one_le_oneConst h ha)
  rcases (m2_nonneg P).eq_or_lt with hm | hpos
  · rw [← hm, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  set τ := √(m2 P / 2) with hτ
  have hτpos : 0 < τ := Real.sqrt_pos.2 (by linarith)
  set f : (κ → ℝ) → ℝ := fun x => (‖evalR P x‖ / τ) ^ (-a)
  have hf : Measurable f := ((measurable_evalR P).norm.div_const τ).pow_const _
  have hae : ∀ᵐ x ∂stdGaussianVec κ, ‖evalR P x‖ₑ ^ (-a) = ENNReal.ofReal (τ ^ (-a)) * ENNReal.ofReal (f x) := by
    filter_upwards [ae_ne_zero h P hdeg hpos] with x hx
    have hn : 0 < ‖evalR P x‖ := norm_pos_iff.2 hx
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.mul_rpow hτpos.le (by positivity)]
    congr 1
    field_simp
  have htail : ∀ t > (0 : ℝ), stdGaussianVec κ {x | t < f x} ≤
      ENNReal.ofReal (|cwConst h| * t ^ (-(1 / (2 * a)))) := by
    intro t ht
    refine (measure_mono fun x hx => ?_).trans
      ((small_ball h P hdeg hpos (Real.rpow_pos_of_pos ht (-(1 / a)))).trans (le_of_eq ?_))
    · simp only [mem_ofPred_eq, f] at hx ⊢
      set u := ‖evalR P x‖ / τ with hu_def
      have hu : 0 < u := by
        by_contra hu0
        have hu0' : u = 0 := le_antisymm (not_lt.1 hu0) (by positivity)
        rw [hu0', Real.zero_rpow (by linarith)] at hx
        linarith
      have hlt := Real.rpow_lt_rpow_of_neg ht hx (show -(1 / a) < 0 by
        have : 0 < 1 / a := by positivity
        linarith)
      rw [← Real.rpow_mul hu.le, show -a * -(1 / a) = 1 by field_simp, Real.rpow_one, hu_def,
        div_lt_iff₀ hτpos] at hlt
      exact hlt.le
    · congr 2
      rw [← Real.rpow_mul ht.le]
      congr 1
      field_simp
  have hsplit : ∫⁻ t in Ioi 0, stdGaussianVec κ {x | t < f x} ≤
      ENNReal.ofReal (1 + |cwConst h| / (1 - 2 * a)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      ENNReal.ofReal_add zero_le_one (div_nonneg (abs_nonneg _) (by linarith)), ENNReal.ofReal_one]
    gcongr
    · calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ENNReal) := lintegral_mono fun _ => prob_le_one
        _ = 1 := by rw [setLIntegral_const, Real.volume_Ioc, one_mul, sub_zero, ENNReal.ofReal_one]
    · exact (setLIntegral_mono' measurableSet_Ioi fun t ht => htail t (lt_trans one_pos ht)).trans
        (lintegral_tail_le ha0 ha (abs_nonneg _))
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun x => by positivity) hf.aemeasurable] at *
  have hX : 0 ≤ |cwConst h| / (1 - 2 * a) := div_nonneg (abs_nonneg _) (by linarith)
  calc ENNReal.ofReal (τ ^ (-a)) * ∫⁻ x, ENNReal.ofReal (f x) ∂stdGaussianVec κ
      ≤ ENNReal.ofReal (τ ^ (-a)) * ENNReal.ofReal (1 + |cwConst h| / (1 - 2 * a)) := by gcongr
    _ = ENNReal.ofReal (τ ^ (-a) * (1 + |cwConst h| / (1 - 2 * a))) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (oneConst h a * m2 P ^ (-(a / 2))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : τ ^ (-a) = m2 P ^ (-(a / 2)) * (2 : ℝ) ^ (a / 2) := by
        rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.div_rpow hpos.le (by norm_num),
          show 1 / 2 * -a = -(a / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      have h2 : (2 : ℝ) ^ (a / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (a / 2) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h3 : 0 ≤ m2 P ^ (-(a / 2)) := by positivity
      rw [h1, oneConst]
      calc m2 P ^ (-(a / 2)) * 2 ^ (a / 2) * (1 + |cwConst h| / (1 - 2 * a))
          ≤ m2 P ^ (-(a / 2)) * 2 * (1 + |cwConst h| / (1 - 2 * a)) := by gcongr
        _ = _ := by ring
    _ = ENNReal.ofReal (oneConst h a) * ENNReal.ofReal (m2 P) ^ (-(a / 2)) := by
      rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_rpow_of_pos hpos]

end QD.M5Groups
