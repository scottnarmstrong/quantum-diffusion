module

public import QD.Proofs.PDecay.Symbol
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Proposition 16.2: inverse transforms of rapidly decaying multipliers

`response M x = ∫ e^{2πi v·x} M(v) dv`: smoothness, the decay `(1+|x|)^{-10}` (proof of Proposition 16.2, "integration
by parts ten
times"), differentiation in `x` and in a parameter of the symbol, and the bounds on the transform of the test
.
-/

@[expose] public section

open scoped ContDiff Matrix Nat FourierTransform Topology
open MeasureTheory Real

namespace QD.PDecay

/-- The inverse transform `x ↦ ∫ e^{2πi v·x} M(v) dv`. -/
noncomputable def response (M : E3 → ℂ) (x : E3) : ℂ :=
  ∫ v, (Real.fourierChar (inner ℝ v x) : ℂ) * M v

/-- A multiplier whose derivatives through order ten are at most `Z (1+|v|)^{-10}`. -/
structure Good (M : E3 → ℂ) (Z : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ M
  nonneg : 0 ≤ Z
  bound : ∀ q ≤ 10, ∀ v : E3, ‖iteratedFDeriv ℝ q M v‖ ≤ Z * ((1 + ‖v‖) ^ 10)⁻¹

lemma integrable_weight : Integrable (fun v : E3 => ((1 + ‖v‖) ^ 6)⁻¹) := by
  have h := integrable_one_add_norm (E := E3) (μ := volume) (r := 6) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  change (1 + ‖v‖) ^ (-(6 : ℝ)) = _
  rw [rpow_neg (by positivity)]
  norm_cast

/-- The integral of `(1+|v|)^{-6}` over `ℝ³`. -/
noncomputable def weightMass : ℝ := ∫ v : E3, ((1 + ‖v‖) ^ 6)⁻¹

lemma weightMass_nonneg : 0 ≤ weightMass := integral_nonneg fun _ => by positivity

lemma pow_mul_weight_le {p : ℕ} (hp : p ≤ 4) (v : E3) :
    ‖v‖ ^ p * ((1 + ‖v‖) ^ 10)⁻¹ ≤ ((1 + ‖v‖) ^ 6)⁻¹ := by
  have h1 : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : ‖v‖ ^ p ≤ (1 + ‖v‖) ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) p).trans (pow_le_pow_right₀ h1 hp)
  rw [show (10 : ℕ) = 4 + 6 from rfl, pow_add, mul_inv, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ h2 (by positivity)

variable {M : E3 → ℂ} {Z : ℝ}

lemma Good.pow_mul_le (h : Good M Z) {p q : ℕ} (hp : p ≤ 4) (hq : q ≤ 10) (v : E3) :
    ‖v‖ ^ p * ‖iteratedFDeriv ℝ q M v‖ ≤ Z * ((1 + ‖v‖) ^ 6)⁻¹ := by
  calc ‖v‖ ^ p * ‖iteratedFDeriv ℝ q M v‖ ≤ ‖v‖ ^ p * (Z * ((1 + ‖v‖) ^ 10)⁻¹) := by
        gcongr
        exact h.bound q hq v
    _ = Z * (‖v‖ ^ p * ((1 + ‖v‖) ^ 10)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_weight_le hp v) h.nonneg

lemma Good.integrable (h : Good M Z) {p q : ℕ} (hp : p ≤ 4) (hq : q ≤ 10) :
    Integrable (fun v => ‖v‖ ^ p * ‖iteratedFDeriv ℝ q M v‖) := by
  refine (integrable_weight.const_mul Z).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · have := (h.smooth.of_le (m := q) (by exact_mod_cast le_top)).continuous_iteratedFDeriv le_rfl
    exact ((continuous_norm.pow p).mul this.norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact h.pow_mul_le hp hq v

lemma Good.integrable_pow (h : Good M Z) {p : ℕ} (hp : p ≤ 4) : Integrable (fun v => ‖v‖ ^ p * ‖M v‖) := by
  simpa only [norm_iteratedFDeriv_zero] using h.integrable hp (Nat.zero_le 10)

lemma Good.integrable_self (h : Good M Z) : Integrable M := by
  refine (integrable_norm_iff h.smooth.continuous.aestronglyMeasurable).mp ?_
  simpa only [pow_zero, one_mul] using h.integrable_pow (Nat.zero_le 4)

lemma response_eq_fourier (M : E3 → ℂ) (x : E3) : response M x = 𝓕 M (-x) := by
  rw [response, Real.fourier_eq]
  simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul]

lemma response_fun_eq (M : E3 → ℂ) : response M = 𝓕 M ∘ (LinearIsometryEquiv.neg ℝ (E := E3)) := by
  funext x
  exact response_eq_fourier M x

lemma integrable_char_mul (hM : Integrable M) (x : E3) : Integrable (fun v => (Real.fourierChar (inner ℝ v x) : ℂ) * M v) := by
  refine hM.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun v => (Circle.norm_coe _).le)
  exact (continuous_subtype_val.comp (continuous_fourierChar.comp
    (continuous_id.inner continuous_const))).aestronglyMeasurable

lemma response_const_mul (c : ℂ) (M : E3 → ℂ) (x : E3) :
    response (fun v => c * M v) x = c * response M x := by
  rw [response, response, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)

lemma response_sum {ι : Type*} (s : Finset ι) {N : ι → E3 → ℂ} (hN : ∀ i ∈ s, Integrable (N i)) (x : E3) :
    response (fun v => ∑ i ∈ s, N i v) x = ∑ i ∈ s, response (N i) x := by
  simp only [response, Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_char_mul (hN i hi) x

lemma response_add {N : E3 → ℂ} (hM : Integrable M) (hN : Integrable N) (x : E3) :
    response (fun v => M v + N v) x = response M x + response N x := by
  simp only [response, mul_add]
  exact integral_add (integrable_char_mul hM x) (integrable_char_mul hN x)

lemma response_neg (M : E3 → ℂ) (x : E3) : response (fun v => -M v) x = -response M x := by
  simpa only [neg_one_mul] using response_const_mul (-1) M x

lemma Good.contDiff_response (h : Good M Z) : ContDiff ℝ 4 (response M) := by
  rw [response_fun_eq]
  refine ContDiff.comp ?_ (LinearIsometryEquiv.neg ℝ (E := E3)).toContinuousLinearEquiv.contDiff
  exact Real.contDiff_fourier (N := 4) fun n hn => h.integrable_pow (by exact_mod_cast hn)

/-- The absolute constant of the decay estimate. -/
noncomputable def decayConst : ℝ := 2 ^ 11 * ((2 * π) ^ 4 * 10 ^ 10 * 55) * weightMass

lemma decayConst_nonneg : 0 ≤ decayConst :=
  mul_nonneg (by positivity) weightMass_nonneg

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ (n + 1) ≤ 2 ^ n * (1 + t ^ (n + 1)) := by
  simpa only [one_pow, Nat.add_sub_cancel] using add_pow_le zero_le_one ht (n + 1)

lemma Good.norm_iteratedFDeriv_response_le (h : Good M Z) {m : ℕ} (hm : m ≤ 4) (x : E3) :
    ‖iteratedFDeriv ℝ m (response M) x‖ ≤ decayConst * Z * ((1 + ‖x‖) ^ 10)⁻¹ := by
  have hZ := h.nonneg
  have hW := weightMass_nonneg
  have h1 : ‖iteratedFDeriv ℝ m (response M) x‖ = ‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖ := by
    rw [response_fun_eq]
    exact (LinearIsometryEquiv.neg ℝ (E := E3)).norm_iteratedFDeriv_comp_right (𝓕 M) x m
  have key : ∀ n ≤ 10, ‖x‖ ^ n * ‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖ ≤
      (2 * π) ^ 4 * 10 ^ 10 * 55 * (Z * weightMass) := by
    intro n hn
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := M) (K := 4) (N := 10) (k := m) (n := n)
      (h.smooth.of_le (by exact_mod_cast le_top))
      (fun k q hk hq => h.integrable (by exact_mod_cast hk) (by exact_mod_cast hq))
      (by exact_mod_cast hm) (by exact_mod_cast hn) (-x)
    rw [norm_neg] at this
    refine this.trans ?_
    have h2 : ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 M v‖ ≤ 55 * (Z * weightMass) := by
      have h3 : ∀ p ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1),
          ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 M v‖ ≤ Z * weightMass := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [weightMass, ← integral_const_mul]
        exact integral_mono (h.integrable (by omega) (by omega)) (integrable_weight.const_mul Z)
          fun v => h.pow_mul_le (by omega) (by omega) v
      refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
      gcongr
      exact_mod_cast Nat.mul_le_mul (show m + 1 ≤ 5 by omega) (show n + 1 ≤ 11 by omega)
    have h4 : (2 * π) ^ m ≤ (2 * π) ^ 4 := pow_le_pow_right₀ (by linarith only [pi_gt_three]) hm
    have h5 : (2 * (m : ℝ) + 2) ^ n ≤ 10 ^ 10 := by
      have : (2 * (m : ℝ) + 2) ≤ 10 := by
        have : (m : ℝ) ≤ 4 := by exact_mod_cast hm
        linarith only [this]
      exact (pow_le_pow_left₀ (by positivity) this n).trans (pow_le_pow_right₀ (by norm_num) hn)
    calc _ ≤ (2 * π) ^ 4 * 10 ^ 10 * (55 * (Z * weightMass)) := by gcongr
      _ = _ := by ring
  have h0 := key 0 (by norm_num)
  have h10 := key 10 le_rfl
  rw [pow_zero, one_mul] at h0
  rw [h1, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖ * (1 + ‖x‖) ^ 10
      ≤ ‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖ * (2 ^ 9 * (1 + ‖x‖ ^ 10)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le _ (norm_nonneg _) 9) (norm_nonneg _)
    _ = 2 ^ 9 * (‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖ + ‖x‖ ^ 10 * ‖iteratedFDeriv ℝ m (𝓕 M) (-x)‖) := by ring
    _ ≤ 2 ^ 9 * ((2 * π) ^ 4 * 10 ^ 10 * 55 * (Z * weightMass) +
          (2 * π) ^ 4 * 10 ^ 10 * 55 * (Z * weightMass)) := by gcongr
    _ ≤ decayConst * Z := by
        rw [decayConst]
        have : 0 ≤ (2 * π) ^ 4 * 10 ^ 10 * 55 * (Z * weightMass) := by positivity
        linarith only [this]

lemma Good.tendsto_response (h : Good M Z) : Filter.Tendsto (response M) (Filter.cocompact _) (𝓝 0) := by
  have h1 : Filter.Tendsto (fun x : E3 => decayConst * Z * ((1 + ‖x‖) ^ 10)⁻¹) (Filter.cocompact _) (𝓝 0) := by
    have h2 : Filter.Tendsto (fun x : E3 => (1 + ‖x‖) ^ 10) (Filter.cocompact _) Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num)).comp
        (Filter.tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop)
    have h3 := h2.inv_tendsto_atTop.const_mul (decayConst * Z)
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero_norm (fun x => ?_) h1
  have := h.norm_iteratedFDeriv_response_le (Nat.zero_le 4) x
  rwa [norm_iteratedFDeriv_zero] at this

/-- Differentiation of the inverse transform in the direction `e`. -/
lemma fderiv_response_apply (hM : Integrable M) (hvM : Integrable (fun v => ‖v‖ * ‖M v‖)) (x e : E3) :
    fderiv ℝ (response M) x e = response (fun v => 2 * π * Complex.I * (inner ℝ v e : ℝ) * M v) x := by
  have hd := (Real.hasFDerivAt_fourier hM hvM (-x)).comp x ((hasFDerivAt_id x).neg)
  have hr : response M = 𝓕 M ∘ Neg.neg := funext fun y => response_eq_fourier M y
  have hint : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) M) := by
    refine (hvM.const_mul (2 * π * ‖innerSL (E := E3) ℝ‖)).mono'
      hM.aestronglyMeasurable.fourierSMulRight (Filter.Eventually.of_forall fun v => ?_)
    refine (VectorFourier.norm_fourierSMulRight_le _ _ _).trans_eq ?_
    ring
  rw [hr, hd.fderiv, response_eq_fourier]
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, map_neg]
  rw [Real.fourier_continuousLinearMap_apply hint, Real.fourier_eq, Real.fourier_eq, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [VectorFourier.fourierSMulRight, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    Complex.real_smul, smul_eq_mul, Circle.smul_def]
  have h : (innerSL ℝ) v e = inner ℝ v e := innerSL_apply_apply ℝ v e
  rw [h]
  ring

/-- Differentiation of the inverse transform of `G/(w + s h)^{k+1}` in the parameter `s`. -/
lemma hasDerivAt_response_param {G h w : E3 → ℂ} {CG H δ r : ℝ} (hG : Continuous G) (hh : Continuous h)
    (hw : Continuous w) (hGb : ∀ v, ‖G v‖ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹) (hhb : ∀ v, ‖h v‖ ≤ H * (1 + ‖v‖) ^ 2)
    (hδ : 0 < δ) (hr : 0 < r) (hlow : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ v, δ ≤ ‖w v + s * h v‖) (k : ℕ) (x : E3) :
    HasDerivAt (fun s : ℂ => response (fun v => G v * ((w v + s * h v) ^ (k + 1))⁻¹) x)
      (-(k + 1) * response (fun v => G v * h v * (w v ^ (k + 2))⁻¹) x) 0 := by
  have hCG : 0 ≤ CG := by
    have := (norm_nonneg _).trans (hGb 0)
    simpa using this
  have hH : 0 ≤ H := by
    have := (norm_nonneg _).trans (hhb 0)
    simpa using this
  set F : ℂ → E3 → ℂ := fun s v => (Real.fourierChar (inner ℝ v x) : ℂ) * (G v * ((w v + s * h v) ^ (k + 1))⁻¹) with hF
  set F' : ℂ → E3 → ℂ := fun s v =>
    (Real.fourierChar (inner ℝ v x) : ℂ) * (G v * (-(k + 1) * h v * ((w v + s * h v) ^ (k + 2))⁻¹)) with hF'
  have hne : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ v, w v + s * h v ≠ 0 := fun s hs v =>
    norm_pos_iff.mp (hδ.trans_le (hlow s hs v))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hchar : Continuous fun v : E3 => (Real.fourierChar (inner ℝ v x) : ℂ) :=
    continuous_subtype_val.comp (continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hcont : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ n : ℕ, Continuous fun v => ((w v + s * h v) ^ n)⁻¹ :=
    fun s hs n => ((hw.add (continuous_const.mul hh)).pow n).inv₀ fun v => pow_ne_zero _ (hne s hs v)
  have hinv : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ n : ℕ, ∀ v, ‖((w v + s * h v) ^ n)⁻¹‖ ≤ (δ ^ n)⁻¹ := by
    intro s hs n v
    rw [norm_inv, norm_pow]
    gcongr
    exact hlow s hs v
  have hint : Integrable (F 0) := by
    refine ((integrable_weight.const_mul (CG * (δ ^ (k + 1))⁻¹))).mono'
      (hchar.mul (hG.mul (hcont 0 h0 _))).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have h1 := hGb v
    have h2 := pow_mul_weight_le (Nat.zero_le 4) v
    rw [pow_zero, one_mul] at h2
    rw [hF]
    simp only [norm_mul _ (G v * _), Circle.norm_coe, one_mul]
    rw [norm_mul]
    calc _ ≤ CG * ((1 + ‖v‖) ^ 6)⁻¹ * (δ ^ (k + 1))⁻¹ := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 hCG)
          · exact hinv 0 h0 _ v
      _ = _ := by ring
  have hbound : ∀ v, ∀ s ∈ Metric.ball (0 : ℂ) r,
      ‖F' s v‖ ≤ CG * ((k + 1) * H * (δ ^ (k + 2))⁻¹) * ((1 + ‖v‖) ^ 6)⁻¹ := by
    intro v s hs
    have h1 : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h2 : ((1 + ‖v‖) ^ 10)⁻¹ * (1 + ‖v‖) ^ 2 ≤ ((1 + ‖v‖) ^ 6)⁻¹ := by
      have := pow_mul_weight_le (p := 2) (by norm_num) v
      have h3 : (1 + ‖v‖) ^ 2 * ((1 + ‖v‖) ^ 10)⁻¹ = ((1 + ‖v‖) ^ 8)⁻¹ := by
        rw [show (10 : ℕ) = 2 + 8 from rfl, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
      rw [mul_comm, h3]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
    have hk : ‖(-(k + 1) : ℂ)‖ = k + 1 := by
      rw [norm_neg]
      exact_mod_cast Complex.norm_natCast (k + 1)
    rw [hF']
    simp only [norm_mul _ (G v * _), Circle.norm_coe, one_mul]
    rw [norm_mul, norm_mul, norm_mul, hk]
    calc _ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹ * ((k + 1) * (H * (1 + ‖v‖) ^ 2) * (δ ^ (k + 2))⁻¹) := by
          gcongr
          · exact hGb v
          · exact hhb v
          · exact hinv s hs _ v
      _ = CG * ((k + 1) * H * (δ ^ (k + 2))⁻¹) * (((1 + ‖v‖) ^ 10)⁻¹ * (1 + ‖v‖) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hdiff : ∀ v, ∀ s ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun s => F s v) (F' s v) s := by
    intro v s hs
    have h1 : HasDerivAt (fun s : ℂ => w v + s * h v) (h v) s := by
      simpa using ((hasDerivAt_id s).mul_const (h v)).const_add (w v)
    have h2 := (h1.fun_pow (k + 1)).fun_inv (pow_ne_zero _ (hne s hs v))
    have h3 := (h2.const_mul (G v)).const_mul (Real.fourierChar (inner ℝ v x) : ℂ)
    refine h3.congr_deriv ?_
    have hz := hne s hs v
    simp only [hF', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := (0 : ℂ))
    (s := Metric.ball (0 : ℂ) r) (bound := fun v => CG * ((k + 1) * H * (δ ^ (k + 2))⁻¹) * ((1 + ‖v‖) ^ 6)⁻¹)
    (μ := volume) (Metric.ball_mem_nhds _ hr)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
      exact (hchar.mul (hG.mul (hcont s hs _))).aestronglyMeasurable)
    hint (hchar.mul (hG.mul ((continuous_const.mul hh).mul (hcont 0 h0 _)))).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) (integrable_weight.const_mul _)
    (Filter.Eventually.of_forall hdiff)).2
  refine main.congr_deriv ?_
  rw [← response_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [hF', zero_mul, add_zero]
  ring

/-- Leibniz' rule with constant bounds. -/
lemma norm_iteratedFDeriv_mul_le_two_pow {f g : E3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {q : ℕ} {A B : ℝ} (v : E3) (hA : ∀ i ≤ q, ‖iteratedFDeriv ℝ i f v‖ ≤ A)
    (hB : ∀ i ≤ q, ‖iteratedFDeriv ℝ i g v‖ ≤ B) :
    ‖iteratedFDeriv ℝ q (fun y => f y * g y) v‖ ≤ 2 ^ q * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hf hg v (by exact_mod_cast le_top)).trans ?_
  have h2 : (2 : ℝ) ^ q = ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose q).symm
  rw [h2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  gcongr
  · exact hA i (by simpa [Nat.lt_succ_iff] using hi)
  · exact hB _ (Nat.sub_le _ _)

/-- The product of a symbol of order two, a rapidly decaying transform and a bounded factor is a good multiplier. -/
lemma good_mul {p F g : E3 → ℂ} (hp : ContDiff ℝ ∞ p) (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g) {P Q W : ℝ}
    (hpb : ∀ i ≤ 10, ∀ v, ‖iteratedFDeriv ℝ i p v‖ ≤ P * (1 + ‖v‖) ^ 2)
    (hFb : ∀ i ≤ 10, ∀ v, ‖iteratedFDeriv ℝ i F v‖ ≤ Q * ((1 + ‖v‖) ^ 12)⁻¹)
    (hgb : ∀ i ≤ 10, ∀ v, ‖iteratedFDeriv ℝ i g v‖ ≤ W) :
    Good (fun v => p v * F v * g v) (4 ^ 10 * P * Q * W) := by
  have hP : 0 ≤ P := by simpa using (norm_nonneg _).trans (hpb 0 (by norm_num) 0)
  have hQ : 0 ≤ Q := by simpa using (norm_nonneg _).trans (hFb 0 (by norm_num) 0)
  have hW : 0 ≤ W := (norm_nonneg _).trans (hgb 0 (by norm_num) 0)
  refine ⟨(hp.mul hF).mul hg, by positivity, fun q hq v => ?_⟩
  have h1 : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hpF : ∀ i ≤ 10, ‖iteratedFDeriv ℝ i (fun y => p y * F y) v‖ ≤ 2 ^ 10 * P * Q * ((1 + ‖v‖) ^ 10)⁻¹ := by
    intro i hi
    have := norm_iteratedFDeriv_mul_le_two_pow hp hF (q := i) v (fun j hj => hpb j (hj.trans hi) v)
      (fun j hj => hFb j (hj.trans hi) v)
    refine this.trans ?_
    have h2 : (1 + ‖v‖) ^ 2 * ((1 + ‖v‖) ^ 12)⁻¹ = ((1 + ‖v‖) ^ 10)⁻¹ := by
      rw [show (12 : ℕ) = 2 + 10 from rfl, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    calc (2 : ℝ) ^ i * (P * (1 + ‖v‖) ^ 2) * (Q * ((1 + ‖v‖) ^ 12)⁻¹)
        = 2 ^ i * P * Q * ((1 + ‖v‖) ^ 2 * ((1 + ‖v‖) ^ 12)⁻¹) := by ring
      _ ≤ 2 ^ 10 * P * Q * ((1 + ‖v‖) ^ 10)⁻¹ := by
          rw [h2]
          gcongr
          exact one_le_two
  have := norm_iteratedFDeriv_mul_le_two_pow (hp.mul hF) hg (q := q) v (fun j hj => hpF j (hj.trans hq))
    (fun j hj => hgb j (hj.trans hq) v)
  refine this.trans ?_
  calc (2 : ℝ) ^ q * (2 ^ 10 * P * Q * ((1 + ‖v‖) ^ 10)⁻¹) * W
      ≤ 2 ^ 10 * (2 ^ 10 * P * Q * ((1 + ‖v‖) ^ 10)⁻¹) * W := by
        gcongr
        exact one_le_two
    _ = 4 ^ 10 * P * Q * W * ((1 + ‖v‖) ^ 10)⁻¹ := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring

end QD.PDecay
