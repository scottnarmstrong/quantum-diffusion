module

public import QD.Defs.Observables.Laws

/-!
# Library: tests controlled by the bounded-Lipschitz distance, and fourth moments through a cutoff

proof of Proposition 22.2 (Step 6 of the proof of Proposition 22.2 and Proposition 22.3): a test bounded by `S` with
Lipschitz constant `S` has integrals against two probability measures differing by at most `S d_BL`. The fourth moment is cut
at radius `A ≥ 1`: `min(|x|, A)⁴` is bounded by `A⁴` with Lipschitz constant `4A³`, so the fourth moments differ by at most
`4A⁴ d_BL` plus the two tails `∫_{|x| > A} |x|⁴`. (The paper multiplies `|x|⁴` by a smooth cutoff; the minimum does the same.)
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.MomentCutoff

variable {X : Type*} [MeasurableSpace X]

/-- `|∫ f dμ - ∫ f dν| ≤ 2` for a test bounded by one. -/
lemma abs_integral_sub_le_two {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 := by
  have h1 : ∀ m : Measure X, IsProbabilityMeasure m → |∫ x, f x ∂m| ≤ 1 := by
    intro m hm
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact hf x
    · simp
  have := h1 μ inferInstance
  have := h1 ν inferInstance
  have := abs_sub (∫ x, f x ∂μ) (∫ x, f x ∂ν)
  linarith

/-- A test bounded by `S` with Lipschitz constant `S` is controlled by `S d_BL`. -/
theorem abs_integral_sub_le_dBL [PseudoMetricSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ} {S : ℝ}
    (hS : 0 < S) (hf : ∀ x, |f x| ≤ S) (hL : ∀ x y, |f x - f y| ≤ S * dist x y) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ S * dBL μ ν := by
  set g : X → ℝ := fun x => S⁻¹ * f x with hg
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    rw [hg, abs_mul, abs_inv, abs_of_pos hS, inv_mul_le_iff₀ hS, mul_one]
    exact hf x
  have hgL : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hg, ← mul_sub, abs_mul, abs_inv, abs_of_pos hS, NNReal.coe_one, one_mul, inv_mul_le_iff₀ hS]
    exact hL x y
  have hbdd : BddAbove (Set.range fun f : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f} =>
      |∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν|) := ⟨2, by
    rintro _ ⟨f, rfl⟩
    exact abs_integral_sub_le_two f.2.1⟩
  have hle : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ dBL μ ν :=
    le_ciSup hbdd (⟨g, hg1, hgL⟩ : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f})
  have he : ∀ m : Measure X, ∫ x, f x ∂m = S * ∫ x, g x ∂m := by
    intro m
    rw [hg, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  rw [he μ, he ν, ← mul_sub, abs_mul, abs_of_pos hS]
  exact mul_le_mul_of_nonneg_left hle hS.le

variable {E : Type*} [NormedAddCommGroup E]

/-- The cut fourth power `min(|x|, A)⁴`. -/
noncomputable def cutFourth (A : ℝ) (x : E) : ℝ :=
  min ‖x‖ A ^ 4

lemma continuous_cutFourth (A : ℝ) : Continuous (cutFourth (E := E) A) := by
  unfold cutFourth
  fun_prop

lemma abs_cutFourth_le {A : ℝ} (hA : 0 ≤ A) (x : E) : |cutFourth A x| ≤ 4 * A ^ 4 := by
  have h0 : 0 ≤ min ‖x‖ A := le_min (norm_nonneg _) hA
  have h1 : min ‖x‖ A ≤ A := min_le_right _ _
  rw [cutFourth, abs_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ h0 h1 4
  nlinarith [pow_nonneg hA 4]

lemma abs_cutFourth_sub_le {A : ℝ} (hA : 1 ≤ A) (x y : E) :
    |cutFourth A x - cutFourth A y| ≤ 4 * A ^ 4 * dist x y := by
  set a := min ‖x‖ A
  set b := min ‖y‖ A
  have ha0 : 0 ≤ a := le_min (norm_nonneg _) (by linarith)
  have hb0 : 0 ≤ b := le_min (norm_nonneg _) (by linarith)
  have ha1 : a ≤ A := min_le_right _ _
  have hb1 : b ≤ A := min_le_right _ _
  have hab : |a - b| ≤ dist x y := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  have hfac : cutFourth A x - cutFourth A y = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    simp only [cutFourth, a, b]
    ring
  have hs0 : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  have hs1 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * A ^ 4 := by
    have h3 : a ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ ha0 ha1 3
    have h3' : b ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hb0 hb1 3
    have h21 : a ^ 2 * b ≤ A ^ 3 := by
      have := pow_le_pow_left₀ ha0 ha1 2
      calc a ^ 2 * b ≤ A ^ 2 * A := mul_le_mul this hb1 hb0 (by positivity)
        _ = A ^ 3 := by ring
    have h12 : a * b ^ 2 ≤ A ^ 3 := by
      have := pow_le_pow_left₀ hb0 hb1 2
      calc a * b ^ 2 ≤ A * A ^ 2 := mul_le_mul ha1 this (by positivity) (by linarith)
        _ = A ^ 3 := by ring
    have hA3 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ hA (by norm_num)
    linarith
  rw [hfac, abs_mul, abs_of_nonneg hs0]
  calc |a - b| * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ≤ dist x y * (4 * A ^ 4) :=
        mul_le_mul hab hs1 hs0 dist_nonneg
    _ = 4 * A ^ 4 * dist x y := by ring

/-- `0 ≤ |x|⁴ - min(|x|, A)⁴ ≤ 1_{|x| > A} |x|⁴`. -/
lemma pow_four_sub_cutFourth_le {A : ℝ} (hA : 0 ≤ A) (x : E) :
    0 ≤ ‖x‖ ^ 4 - cutFourth A x ∧ ‖x‖ ^ 4 - cutFourth A x ≤ {y : E | A < ‖y‖}.indicator (fun y => ‖y‖ ^ 4) x := by
  by_cases h : A < ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {y : E | A < ‖y‖} from h), cutFourth, min_eq_right h.le]
    exact ⟨by linarith [pow_le_pow_left₀ hA h.le 4], by linarith [pow_nonneg hA 4]⟩
  · push Not at h
    rw [Set.indicator_of_notMem (show x ∉ {y : E | A < ‖y‖} from not_lt.2 h), cutFourth, min_eq_left h]
    simp

/-- **The fourth moments through the cutoff**: for probability measures with finite fourth moments and `A ≥ 1`,
`|∫|x|⁴ dμ - ∫|x|⁴ dν| ≤ 4A⁴ d_BL(μ, ν) + ∫_{|x| > A} |x|⁴ dμ + ∫_{|x| > A} |x|⁴ dν`. -/
theorem abs_integral_pow_four_sub_le [MeasurableSpace E] [OpensMeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ}
    (hA : 1 ≤ A) (hμ : Integrable (fun x => ‖x‖ ^ 4) μ) (hν : Integrable (fun x => ‖x‖ ^ 4) ν) :
    |∫ x, ‖x‖ ^ 4 ∂μ - ∫ x, ‖x‖ ^ 4 ∂ν| ≤
      4 * A ^ 4 * dBL μ ν + ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂μ + ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂ν := by
  have hS : 0 < 4 * A ^ 4 := by positivity
  have hg : ∀ m : Measure E, IsProbabilityMeasure m → Integrable (cutFourth A) m := fun m _ =>
    Integrable.of_bound (continuous_cutFourth A).aestronglyMeasurable (4 * A ^ 4)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cutFourth_le (by linarith) x)
  have hmeas : MeasurableSet {y : E | A < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have htail : ∀ m : Measure E, IsProbabilityMeasure m → Integrable (fun x => ‖x‖ ^ 4) m →
      0 ≤ ∫ x, ‖x‖ ^ 4 ∂m - ∫ x, cutFourth A x ∂m ∧
        ∫ x, ‖x‖ ^ 4 ∂m - ∫ x, cutFourth A x ∂m ≤ ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂m := by
    intro m hm hint
    rw [← integral_sub hint (hg m hm), ← integral_indicator hmeas]
    refine ⟨integral_nonneg fun x => (pow_four_sub_cutFourth_le (by linarith) x).1, integral_mono (hint.sub (hg m hm))
      ((integrable_indicator_iff hmeas).2 hint.integrableOn) fun x => (pow_four_sub_cutFourth_le (by linarith) x).2⟩
  have h1 := abs_integral_sub_le_dBL (μ := μ) (ν := ν) hS (abs_cutFourth_le (by linarith))
    (abs_cutFourth_sub_le hA)
  obtain ⟨hμ0, hμ1⟩ := htail μ inferInstance hμ
  obtain ⟨hν0, hν1⟩ := htail ν inferInstance hν
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **Markov**: `μ(|x| > A) ≤ A^{-p} ∫ |x|^p` for a finite measure. -/
theorem measure_norm_gt_le [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {p A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hint : Integrable (fun x => ‖x‖ ^ p) μ) :
    (μ {x | A < ‖x‖}).toReal ≤ (∫ x, ‖x‖ ^ p ∂μ) / A ^ p := by
  have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) p)
    hint (A ^ p)
  rw [le_div_iff₀ hAp, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hAp.le) h
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
  exact Real.rpow_le_rpow hA.le (le_of_lt hx) hp.le

/-- The fourth-power tail: `∫_{|x| > A} |x|⁴ ≤ A^{4-p} ∫ |x|^p` for `p ≥ 4`. -/
theorem setIntegral_pow_four_le [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {p A : ℝ} (hp : 4 ≤ p)
    (hA : 0 < A) (hint : Integrable (fun x => ‖x‖ ^ p) μ) :
    ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂μ ≤ A ^ (4 - p) * ∫ x, ‖x‖ ^ p ∂μ := by
  have hmeas : MeasurableSet {y : E | A < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have hpt : ∀ x ∈ {y : E | A < ‖y‖}, ‖x‖ ^ 4 ≤ A ^ (4 - p) * ‖x‖ ^ p := by
    intro x hx
    have hx0 : 0 < ‖x‖ := hA.trans hx
    have h1 : ‖x‖ ^ (4 - p) ≤ A ^ (4 - p) := Real.rpow_le_rpow_of_nonpos hA (le_of_lt hx) (by linarith)
    have h2 : ‖x‖ ^ 4 = ‖x‖ ^ (4 - p) * ‖x‖ ^ p := by
      rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
      norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le p)
  have hint2 : IntegrableOn (fun x => A ^ (4 - p) * ‖x‖ ^ p) {y : E | A < ‖y‖} μ := (hint.const_mul _).integrableOn
  calc ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂μ ≤ ∫ x in {y : E | A < ‖y‖}, A ^ (4 - p) * ‖x‖ ^ p ∂μ := by
        refine setIntegral_mono_on ?_ hint2 hmeas hpt
        refine Integrable.mono' hint2 (by fun_prop) ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun x hx => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt x hx
    _ ≤ ∫ x, A ^ (4 - p) * ‖x‖ ^ p ∂μ :=
        setIntegral_le_integral (hint.const_mul _) (Filter.Eventually.of_forall fun x =>
          mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (norm_nonneg x) p))
    _ = A ^ (4 - p) * ∫ x, ‖x‖ ^ p ∂μ := integral_const_mul _ _

end QD.Lib.MomentCutoff
