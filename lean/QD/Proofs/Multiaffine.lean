module

public import QD.Statements.M5.Multiaffine
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Proposition 9.5: fresh diagonal noise

The multiaffine estimate is proved by induction on the number of variables: `p = X₀ q + r`, so that
`p(x - iv) = p(x₀, x' - iv) - iv q(x' - iv)`, and `p(x) = q(x')(x₀ - w(x'))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal NNReal

namespace QD.Multiaffine

/-! ### The one-variable bound -/

lemma lintegral_Ioc_enorm_rpow {a σ : ℝ} (ha1 : a < 1) (hσ : 0 < σ) :
    ∫⁻ u in Set.Ioc 0 σ, ‖u‖ₑ ^ (-a) = ENNReal.ofReal (σ ^ (1 - a) / (1 - a)) := by
  have h1 : ∫⁻ u in Set.Ioc 0 σ, ‖u‖ₑ ^ (-a) = ∫⁻ u in Set.Ioc 0 σ, ENNReal.ofReal (u ^ (-a)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [Real.enorm_eq_ofReal hu.1.le, ENNReal.ofReal_rpow_of_pos hu.1]
  have hint : IntegrableOn (fun u : ℝ => u ^ (-a)) (Set.Ioc 0 σ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hσ.le,
    integral_rpow (Or.inl (by linarith))]
  · rw [show -a + 1 = 1 - a by ring, Real.zero_rpow (by linarith), sub_zero]
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => Real.rpow_nonneg hu.1.le _)

lemma lintegral_Icc_enorm_rpow_le {a σ : ℝ} (ha1 : a < 1) (hσ : 0 < σ) (t : ℝ) :
    ∫⁻ x in Set.Icc (t - σ) (t + σ), ‖x - t‖ₑ ^ (-a) ≤
      ENNReal.ofReal (σ ^ (1 - a) / (1 - a)) + ENNReal.ofReal (σ ^ (1 - a) / (1 - a)) := by
  have h0 : ∫⁻ x in Set.Icc (t - σ) (t + σ), ‖x - t‖ₑ ^ (-a) = ∫⁻ u in Set.Icc (-σ) σ, ‖u‖ₑ ^ (-a) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) t).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight t).measurableEmbedding (fun u => ‖u‖ₑ ^ (-a)) (Set.Icc (-σ) σ)
    rw [← h, Set.preimage_sub_const_Icc, neg_add_eq_sub, add_comm σ t]
  have h2 : ∫⁻ u in Set.Ico (-σ) 0, ‖u‖ₑ ^ (-a) = ∫⁻ u in Set.Ioc 0 σ, ‖u‖ₑ ^ (-a) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u => ‖u‖ₑ ^ (-a)) (Set.Ico (-σ) 0)
    rw [← h]
    have : Neg.neg ⁻¹' Set.Ico (-σ) (0 : ℝ) = Set.Ioc 0 σ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc, neg_le_neg_iff, Left.neg_neg_iff]
      exact and_comm
    simp only [this, enorm_neg]
  have h3 : ∫⁻ u in Set.Icc 0 σ, ‖u‖ₑ ^ (-a) = ∫⁻ u in Set.Ioc 0 σ, ‖u‖ₑ ^ (-a) :=
    setLIntegral_congr Ioc_ae_eq_Icc.symm
  rw [h0, ← Set.Ico_union_Icc_eq_Icc (neg_nonpos.2 hσ.le) hσ.le]
  refine (lintegral_union_le _ _ _).trans_eq ?_
  rw [h2, h3, lintegral_Ioc_enorm_rpow ha1 hσ]

lemma gaussianPDF_le {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (m x : ℝ) :
    gaussianPDF m (Real.toNNReal (s ^ 2)) x ≤ ENNReal.ofReal σ⁻¹ := by
  refine ENNReal.ofReal_le_ofReal ?_
  have hv : ((Real.toNNReal (s ^ 2) : ℝ≥0) : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  rw [gaussianPDFReal, hv]
  have h1 : Real.exp (-(x - m) ^ 2 / (2 * s ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (by positivity)
  have h2 : σ ≤ √(2 * Real.pi * s ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : σ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hσ.le hs 2
    have h4 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact h3.trans (le_mul_of_one_le_left (sq_nonneg s) h4)
  calc _ ≤ (√(2 * Real.pi * s ^ 2))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ σ⁻¹ := by
      rw [mul_one]
      exact inv_anti₀ hσ h2

lemma toNNReal_sq_ne_zero {σ s : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) : Real.toNNReal (s ^ 2) ≠ 0 := by
  have : 0 < s := hσ.trans_le hs
  exact (Real.toNNReal_pos.2 (by positivity)).ne'

lemma lintegral_gaussian_enorm_rpow_le {a σ s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hσ : 0 < σ) (hs : σ ≤ s)
    (m : ℝ) (w : ℂ) :
    ∫⁻ y, ‖(y : ℂ) - w‖ₑ ^ (-a) ∂gaussianReal m (Real.toNNReal (s ^ 2)) ≤
      ENNReal.ofReal ((1 + 2 / (1 - a)) * σ ^ (-a)) := by
  set t : ℝ := w.re
  set γ := gaussianReal m (Real.toNNReal (s ^ 2)) with hγ
  have hmono : ∀ y : ℝ, ‖(y : ℂ) - w‖ₑ ^ (-a) ≤ ‖y - t‖ₑ ^ (-a) := by
    intro y
    have h : ‖y - t‖ₑ ≤ ‖(y : ℂ) - w‖ₑ := by
      rw [enorm_le_iff_norm_le, Real.norm_eq_abs]
      simpa [t] using Complex.abs_re_le_norm ((y : ℂ) - w)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow h ha.le
  set I := Set.Icc (t - σ) (t + σ) with hI
  have hpt : ∀ y : ℝ, ‖y - t‖ₑ ^ (-a) ≤
      I.indicator (fun y => ‖y - t‖ₑ ^ (-a)) y + ENNReal.ofReal (σ ^ (-a)) := by
    intro y
    by_cases hy : y ∈ I
    · rw [Set.indicator_of_mem hy]
      exact le_self_add
    · have h : σ ≤ |y - t| := by
        by_contra hc
        push Not at hc
        rw [abs_lt] at hc
        exact hy ⟨by linarith [hc.1], by linarith [hc.2]⟩
      refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_rpow_of_pos hσ, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv,
        Real.enorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) ha.le
  have hmeas : Measurable fun y : ℝ => ‖y - t‖ₑ ^ (-a) := by fun_prop
  have hin : ∫⁻ y, I.indicator (fun y => ‖y - t‖ₑ ^ (-a)) y ∂γ ≤
      ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal (σ ^ (1 - a) / (1 - a)) + ENNReal.ofReal (σ ^ (1 - a) / (1 - a))) := by
    rw [lintegral_indicator measurableSet_Icc, hγ, gaussianReal_of_var_ne_zero m (toNNReal_sq_ne_zero hσ hs),
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) hmeas measurableSet_Icc]
    refine le_trans (lintegral_mono (g := fun y => ENNReal.ofReal σ⁻¹ * ‖y - t‖ₑ ^ (-a)) fun y => ?_) ?_
    · exact mul_le_mul_left (gaussianPDF_le hσ hs m y) _
    · rw [lintegral_const_mul _ hmeas]
      exact mul_le_mul_right (lintegral_Icc_enorm_rpow_le ha1 hσ t) _
  calc ∫⁻ y, ‖(y : ℂ) - w‖ₑ ^ (-a) ∂γ
      ≤ ∫⁻ y, I.indicator (fun y => ‖y - t‖ₑ ^ (-a)) y + ENNReal.ofReal (σ ^ (-a)) ∂γ :=
        lintegral_mono fun y => (hmono y).trans (hpt y)
    _ = (∫⁻ y, I.indicator (fun y => ‖y - t‖ₑ ^ (-a)) y ∂γ) + ENNReal.ofReal (σ ^ (-a)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal (σ ^ (1 - a) / (1 - a)) + ENNReal.ofReal (σ ^ (1 - a) / (1 - a)))
          + ENNReal.ofReal (σ ^ (-a)) := by gcongr
    _ = ENNReal.ofReal ((1 + 2 / (1 - a)) * σ ^ (-a)) := by
        have h1 : 0 < 1 - a := by linarith
        have h2 : 0 ≤ σ ^ (1 - a) / (1 - a) := div_nonneg (Real.rpow_nonneg hσ.le _) h1.le
        rw [← ENNReal.ofReal_add h2 h2, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
          ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hσ.le) (add_nonneg h2 h2)) (Real.rpow_nonneg hσ.le _)]
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add hσ, Real.rpow_one]
        field_simp
        ring

/-! ### Splitting off the first variable -/

lemma eval_cons_of_multiaffine {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ) (hp : IsMultiaffine p) :
    ∃ q r : MvPolynomial (Fin k) ℂ, IsMultiaffine q ∧ IsMultiaffine r ∧ (p ≠ 0 → q = 0 → r ≠ 0) ∧
      ∀ (y : ℂ) (z : Fin k → ℂ),
        MvPolynomial.eval (Fin.cons y z) p = y * MvPolynomial.eval z q + MvPolynomial.eval z r := by
  set P := MvPolynomial.finSuccEquiv ℂ k p with hP
  have hco : ∀ i, IsMultiaffine (P.coeff i) := by
    intro i m hm j
    rw [MvPolynomial.mem_support_iff, hP, MvPolynomial.finSuccEquiv_coeff_coeff] at hm
    have h := hp _ (MvPolynomial.mem_support_iff.2 hm) j.succ
    rwa [Finsupp.cons_succ] at h
  have hdeg : P.natDegree ≤ 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [hP, MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra h
    have h' := hp _ (MvPolynomial.mem_support_iff.2 h) 0
    rw [Finsupp.cons_zero] at h'
    omega
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨P.coeff 1, P.coeff 0, hco 1, hco 0, fun hp0 hq hr => hp0 ?_, fun y z => ?_⟩
  · have : P = 0 := by rw [hlin, hq, hr]; simp
    exact (MvPolynomial.finSuccEquiv ℂ k).injective (by rw [← hP, this, map_zero])
  · rw [MvPolynomial.eval_eq_eval_mv_eval', ← hP]
    conv_lhs => rw [hlin]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, mul_comm]

lemma isMultiaffine_C_mul_add {k : ℕ} {q r : MvPolynomial (Fin k) ℂ} (hq : IsMultiaffine q) (hr : IsMultiaffine r)
    (c : ℂ) : IsMultiaffine (MvPolynomial.C c * q + r) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul] at hm
  by_cases h : q.coeff m = 0
  · rw [h, mul_zero, zero_add] at hm
    exact hr m (MvPolynomial.mem_support_iff.2 hm) i
  · exact hq m (MvPolynomial.mem_support_iff.2 h) i

lemma ofReal_comp_cons {k : ℕ} (y : ℝ) (x : Fin k → ℝ) :
    (fun i => (((Fin.cons y x : Fin (k + 1) → ℝ) i : ℝ) : ℂ)) = Fin.cons (y : ℂ) fun i => (x i : ℂ) :=
  Fin.comp_cons (fun t : ℝ => (t : ℂ)) y x

lemma sub_comp_cons {k : ℕ} (y : ℝ) (x : Fin k → ℝ) (c : ℂ) :
    (fun i => (((Fin.cons y x : Fin (k + 1) → ℝ) i : ℝ) : ℂ) - c) = Fin.cons ((y : ℂ) - c) fun i => (x i : ℂ) - c :=
  Fin.comp_cons (fun t : ℝ => (t : ℂ) - c) y x

lemma measurePreserving_cons {k : ℕ} (μ : Fin (k + 1) → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : ℝ × (Fin k → ℝ) => (Fin.cons z.1 z.2 : Fin (k + 1) → ℝ))
      ((μ 0).prod (Measure.pi fun i => μ i.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  simp only [Fin.zero_succAbove] at h
  convert h using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

lemma measurable_eval_sub {k : ℕ} (p : MvPolynomial (Fin k) ℂ) (c : ℂ) :
    Measurable fun x : Fin k → ℝ => MvPolynomial.eval (fun i => (x i : ℂ) - c) p :=
  ((MvPolynomial.continuous_eval p).comp (by fun_prop)).measurable

lemma measurable_eval {k : ℕ} (p : MvPolynomial (Fin k) ℂ) :
    Measurable fun x : Fin k → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) p :=
  ((MvPolynomial.continuous_eval p).comp (by fun_prop)).measurable

/-! ### The induction -/

lemma main {a σ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hσ : 0 < σ) {v : ℝ} (hv : 0 ≤ v) :
    ∀ (k : ℕ) (m s : Fin k → ℝ), (∀ i, σ ≤ s i) → ∀ p : MvPolynomial (Fin k) ℂ, p ≠ 0 → IsMultiaffine p →
      (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
        MvPolynomial.eval (fun i => (x i : ℂ)) p ≠ 0) ∧
      ∫⁻ x, (‖MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
          ‖MvPolynomial.eval (fun i => (x i : ℂ)) p‖ₑ) ^ a
        ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
      ENNReal.ofReal ((1 + (1 + 2 / (1 - a)) * (v / σ) ^ a) ^ k) := by
  set Ca : ℝ := 1 + 2 / (1 - a) with hCa
  have hCa0 : 0 ≤ Ca := by
    have : 0 < 1 - a := by linarith
    positivity
  set B : ℝ := 1 + Ca * (v / σ) ^ a with hB
  have hD : 0 ≤ Ca * (v / σ) ^ a := mul_nonneg hCa0 (Real.rpow_nonneg (div_nonneg hv hσ.le) _)
  have hB1 : 1 ≤ B := le_add_of_nonneg_right hD
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  intro k
  induction k with
  | zero =>
    intro m s _ p hp _
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (R := ℂ) (Fin 0) p
    have hc : c ≠ 0 := by
      rintro rfl
      exact hp (map_zero _)
    refine ⟨ae_of_all _ fun x => by simpa using hc, ?_⟩
    have h1 : ‖c‖ₑ / ‖c‖ₑ = 1 := ENNReal.div_self (by simpa using hc) enorm_ne_top
    simp [h1]
  | succ k ih =>
    intro m s hs p hp0 hp
    set γ0 := gaussianReal (m 0) (Real.toNNReal (s 0 ^ 2)) with hγ0
    set γ' := Measure.pi fun i : Fin k => gaussianReal (m i.succ) (Real.toNNReal (s i.succ ^ 2)) with hγ'
    have hmp := measurePreserving_cons (fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2)))
    rw [← hγ0, ← hγ'] at hmp
    have : NullSingletonClass γ0 := nullSingletonClass_gaussianReal (toNNReal_sq_ne_zero hσ (hs 0))
    have ih' := ih (fun i => m i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    rw [← hγ'] at ih'
    obtain ⟨q, r, hq, hr, hqr, hev⟩ := eval_cons_of_multiaffine p hp
    have hmeasF : Measurable fun x : Fin (k + 1) → ℝ =>
        (‖MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
          ‖MvPolynomial.eval (fun i => (x i : ℂ)) p‖ₑ) ^ a :=
      ((measurable_eval_sub p _).enorm.div (measurable_eval p).enorm).pow_const a
    have hsetne : MeasurableSet {x : Fin (k + 1) → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) p ≠ 0} :=
      ((measurable_eval p) (measurableSet_singleton 0)).compl
    have htrans : ∫⁻ x, (‖MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
          ‖MvPolynomial.eval (fun i => (x i : ℂ)) p‖ₑ) ^ a
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) =
        ∫⁻ z, (‖MvPolynomial.eval (Fin.cons ((z.1 : ℂ) - Complex.I * (v : ℂ))
              (fun i => (z.2 i : ℂ) - Complex.I * (v : ℂ))) p‖ₑ /
          ‖MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p‖ₑ) ^ a ∂(γ0.prod γ') := by
      rw [← hmp.lintegral_comp hmeasF]
      simp only [ofReal_comp_cons, sub_comp_cons]
    have haetr : (∀ᵐ z ∂(γ0.prod γ'), MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p ≠ 0) →
        ∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
          MvPolynomial.eval (fun i => (x i : ℂ)) p ≠ 0 := by
      intro h
      rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hsetne]
      simpa only [ofReal_comp_cons] using h
    have hmeasne : MeasurableSet
        {z : ℝ × (Fin k → ℝ) | MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p ≠ 0} := by
      have := hmp.measurable hsetne
      simpa only [Set.preimage_ofPred_eq, ofReal_comp_cons] using this
    rw [htrans]
    by_cases hq0 : q = 0
    · have hr0 : r ≠ 0 := hqr hp0 hq0
      obtain ⟨hae, hbd⟩ := ih' r hr0 hr
      have hz : ∀ (y : ℂ) (z : Fin k → ℂ), MvPolynomial.eval (Fin.cons y z) p = MvPolynomial.eval z r := by
        intro y z
        rw [hev, hq0, map_zero, mul_zero, zero_add]
      constructor
      · refine haetr ?_
        simp only [hz] at hmeasne ⊢
        exact Measure.quasiMeasurePreserving_snd.ae hae
      · simp only [hz]
        rw [lintegral_prod_symm' _ (by
          exact (((measurable_eval_sub r _).comp measurable_snd).enorm.div
            ((measurable_eval r).comp measurable_snd).enorm).pow_const a)]
        simp only [lintegral_const, measure_univ, mul_one]
        refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
        exact pow_le_pow_right₀ hB1 (Nat.le_succ k)
    · obtain ⟨hae, hbd⟩ := ih' q hq0 hq
      have hfac : ∀ (y : ℂ) (x : Fin k → ℝ), MvPolynomial.eval (fun i => (x i : ℂ)) q ≠ 0 →
          MvPolynomial.eval (Fin.cons y (fun i => (x i : ℂ))) p = MvPolynomial.eval (fun i => (x i : ℂ)) q *
            (y - -(MvPolynomial.eval (fun i => (x i : ℂ)) r / MvPolynomial.eval (fun i => (x i : ℂ)) q)) := by
        intro y x hx
        rw [hev]
        field_simp
        ring
      have haez : ∀ᵐ z ∂(γ0.prod γ'), MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p ≠ 0 := by
        refine (Measure.ae_prod_iff_ae_ae hmeasne).2 ((Measure.ae_ae_comm hmeasne).2 ?_)
        filter_upwards [hae] with x hx
        set w := -(MvPolynomial.eval (fun i => (x i : ℂ)) r / MvPolynomial.eval (fun i => (x i : ℂ)) q)
        have hsub : Set.Subsingleton {y : ℝ | (y : ℂ) = w} := fun y hy y' hy' =>
          Complex.ofReal_injective (hy.trans hy'.symm)
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero γ0)] with y hy
        rw [hfac _ x hx]
        exact mul_ne_zero hx (sub_ne_zero.2 hy)
      refine ⟨haetr haez, ?_⟩
      set F : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun z =>
        (‖MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ) - Complex.I * (v : ℂ))) p‖ₑ /
          ‖MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p‖ₑ) ^ a with hF
      set G : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun z =>
        ENNReal.ofReal v ^ a *
          (‖MvPolynomial.eval (fun i => (z.2 i : ℂ) - Complex.I * (v : ℂ)) q‖ₑ /
            ‖MvPolynomial.eval (fun i => (z.2 i : ℂ)) q‖ₑ) ^ a *
          ‖(z.1 : ℂ) - -(MvPolynomial.eval (fun i => (z.2 i : ℂ)) r /
            MvPolynomial.eval (fun i => (z.2 i : ℂ)) q)‖ₑ ^ (-a) with hG
      have hFm : Measurable F := by
        have h1 : Measurable fun z : ℝ × (Fin k → ℝ) =>
            MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ) - Complex.I * (v : ℂ))) p :=
          ((MvPolynomial.continuous_eval p).comp (Continuous.finCons (by fun_prop) (by fun_prop))).measurable
        have h2 : Measurable fun z : ℝ × (Fin k → ℝ) =>
            MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p :=
          ((MvPolynomial.continuous_eval p).comp (Continuous.finCons (by fun_prop) (by fun_prop))).measurable
        exact (h1.enorm.div h2.enorm).pow_const a
      have hqm : Measurable fun x : Fin k → ℝ =>
          (‖MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) q‖ₑ /
            ‖MvPolynomial.eval (fun i => (x i : ℂ)) q‖ₑ) ^ a :=
        ((measurable_eval_sub q _).enorm.div (measurable_eval q).enorm).pow_const a
      have hGm : Measurable G := by
        refine (measurable_const.mul (hqm.comp measurable_snd)).mul (Measurable.pow_const ?_ _)
        refine (Measurable.sub (by fun_prop) ?_).enorm
        exact (((measurable_eval r).comp measurable_snd).div ((measurable_eval q).comp measurable_snd)).neg
      have hpt : ∀ᵐ z ∂(γ0.prod γ'),
          (‖MvPolynomial.eval (Fin.cons ((z.1 : ℂ) - Complex.I * (v : ℂ))
                (fun i => (z.2 i : ℂ) - Complex.I * (v : ℂ))) p‖ₑ /
            ‖MvPolynomial.eval (Fin.cons (z.1 : ℂ) (fun i => (z.2 i : ℂ))) p‖ₑ) ^ a ≤ F z + G z := by
        filter_upwards [haez, Measure.quasiMeasurePreserving_snd.ae hae] with z _ hzq
        set x := z.2
        set y := z.1
        set qs := MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) q with hqs
        set q0 := MvPolynomial.eval (fun i => (x i : ℂ)) q with hq0'
        set w := -(MvPolynomial.eval (fun i => (x i : ℂ)) r / q0) with hw
        have hsplit : MvPolynomial.eval (Fin.cons ((y : ℂ) - Complex.I * (v : ℂ))
              (fun i => (x i : ℂ) - Complex.I * (v : ℂ))) p =
            MvPolynomial.eval (Fin.cons (y : ℂ) (fun i => (x i : ℂ) - Complex.I * (v : ℂ))) p
              + -(Complex.I * (v : ℂ) * qs) := by
          rw [hev, hev, ← hqs]
          ring
        have hiv : ‖-(Complex.I * (v : ℂ) * qs)‖ₑ = ENNReal.ofReal v * ‖qs‖ₑ := by
          rw [enorm_neg, enorm_mul, enorm_mul, ← ofReal_norm Complex.I, Complex.norm_I, ENNReal.ofReal_one, one_mul,
            ← ofReal_norm (v : ℂ), Complex.norm_of_nonneg hv]
        have hden : ‖MvPolynomial.eval (Fin.cons (y : ℂ) (fun i => (x i : ℂ))) p‖ₑ = ‖q0‖ₑ * ‖(y : ℂ) - w‖ₑ := by
          rw [hfac _ x hzq, enorm_mul]
        have hsecond : (‖-(Complex.I * (v : ℂ) * qs)‖ₑ /
              ‖MvPolynomial.eval (Fin.cons (y : ℂ) (fun i => (x i : ℂ))) p‖ₑ) ^ a = G z := by
          have h1 : ENNReal.ofReal v * ‖qs‖ₑ / (‖q0‖ₑ * ‖(y : ℂ) - w‖ₑ) =
              ENNReal.ofReal v * (‖qs‖ₑ / ‖q0‖ₑ) * ‖(y : ℂ) - w‖ₑ⁻¹ := by
            simp only [div_eq_mul_inv]
            rw [ENNReal.mul_inv (Or.inl (enorm_ne_zero.2 hzq)) (Or.inl enorm_ne_top)]
            ring
          rw [hiv, hden, h1, ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ ha.le,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        rw [hsplit, ← hsecond]
        refine le_trans (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (enorm_add_le _ _) _) ha.le) ?_
        rw [ENNReal.add_div]
        exact ENNReal.rpow_add_le_add_rpow _ _ ha.le ha1.le
      have hFint : ∫⁻ z, F z ∂(γ0.prod γ') ≤ ENNReal.ofReal (B ^ k) := by
        rw [lintegral_prod _ hFm.aemeasurable]
        have hsub : Set.Subsingleton {y : ℝ | MvPolynomial.C (y : ℂ) * q + r = 0} := by
          intro y hy y' hy'
          have h : MvPolynomial.C ((y : ℂ) - y') * q = 0 := by
            rw [map_sub, sub_mul, sub_eq_zero]
            exact add_right_cancel (hy.trans hy'.symm)
          rcases mul_eq_zero.1 h with h | h
          · rw [MvPolynomial.C_eq_zero, sub_eq_zero] at h
            exact Complex.ofReal_injective h
          · exact absurd h hq0
        have h : ∀ᵐ y ∂γ0, ∫⁻ x, F (y, x) ∂γ' ≤ ENNReal.ofReal (B ^ k) := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero γ0)] with y hy
          have h' := (ih' _ hy (isMultiaffine_C_mul_add hq hr (y : ℂ))).2
          simpa only [hF, hev, map_add, map_mul, MvPolynomial.eval_C] using h'
        refine (lintegral_mono_ae h).trans_eq ?_
        rw [lintegral_const, measure_univ, mul_one]
      have hGint : ∫⁻ z, G z ∂(γ0.prod γ') ≤
          ENNReal.ofReal v ^ a * ENNReal.ofReal (Ca * σ ^ (-a)) * ENNReal.ofReal (B ^ k) := by
        rw [lintegral_prod_symm' _ hGm]
        refine le_trans (lintegral_mono (g := fun x => ENNReal.ofReal v ^ a * ENNReal.ofReal (Ca * σ ^ (-a)) *
          (‖MvPolynomial.eval (fun i => (x i : ℂ) - Complex.I * (v : ℂ)) q‖ₑ /
            ‖MvPolynomial.eval (fun i => (x i : ℂ)) q‖ₑ) ^ a) fun x => ?_) ?_
        · simp only [hG]
          rw [lintegral_const_mul _ (by fun_prop), mul_right_comm]
          exact mul_le_mul_left (mul_le_mul_right
            (lintegral_gaussian_enorm_rpow_le ha ha1 hσ (hs 0) _ _) _) _
        · rw [lintegral_const_mul _ hqm]
          exact mul_le_mul_right hbd _
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_add_left hFm]
      refine (add_le_add hFint hGint).trans_eq ?_
      have hBk : 0 ≤ B ^ k := pow_nonneg hB0 k
      have hc : 0 ≤ Ca * σ ^ (-a) := mul_nonneg hCa0 (Real.rpow_nonneg hσ.le _)
      have hva : 0 ≤ v ^ a := Real.rpow_nonneg hv _
      rw [ENNReal.ofReal_rpow_of_nonneg hv ha.le, ← ENNReal.ofReal_mul hva,
        ← ENNReal.ofReal_mul (mul_nonneg hva hc),
        ← ENNReal.ofReal_add hBk (mul_nonneg (mul_nonneg hva hc) hBk)]
      congr 1
      have hD' : Ca * (v / σ) ^ a = v ^ a * (Ca * σ ^ (-a)) := by
        rw [Real.div_rpow hv hσ.le, Real.rpow_neg hσ.le]
        ring
      rw [pow_succ, hB, hD']
      ring

/-! ### Matrices with nonnegative imaginary part -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma det_one_add_eq_prod {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (1 + H).det = ((∏ i, (1 + hH.eigenvalues i) : ℝ) : ℂ) := by
  have h1 : (1 + H).det = (-1) ^ Fintype.card n * H.charpoly.eval (-1) := by
    rw [Matrix.eval_charpoly, ← Matrix.det_neg]
    congr 1
    rw [map_neg, map_one]
    abel
  rw [h1, hH.charpoly_eq, Polynomial.eval_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [add_comm]

open scoped MatrixOrder in
lemma det_le_det_add {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) : A.det.re ≤ (A + B).det.re := by
  obtain ⟨S, rfl⟩ : ∃ S : Matrix n n ℂ, B = Sᴴ * S := by
    exact ⟨CFC.sqrt B, by
      rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg]⟩
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hH : (S * A⁻¹ * Sᴴ).PosSemidef := hA.inv.posSemidef.mul_mul_conjTranspose_same S
  have h1 : (A + Sᴴ * S).det = A.det * (1 + S * A⁻¹ * Sᴴ).det := by
    have h2 : A + Sᴴ * S = A * (1 + (A⁻¹ * Sᴴ) * S) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    rw [h2, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
  have h3 : 1 ≤ ∏ i, (1 + hH.1.eigenvalues i) :=
    Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hH.eigenvalues_nonneg i)
  have h4 : 0 ≤ A.det.re := (Complex.lt_def.1 hA.det_pos).1.le
  rw [h1, det_one_add_eq_prod hH.1, Complex.re_mul_ofReal]
  exact le_mul_of_one_le_right h4 h3

lemma shift (Y : Matrix n n ℂ) (hY : (matImPart Y).PosSemidef) :
    varsigma Y ^ 2 ≤ (1 + Yᴴ * Y).det.re ∧ (1 + Yᴴ * Y).det.re ≤ ‖(1 - Complex.I • Y).det‖ ^ 2 := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self Y
  constructor
  · rw [det_one_add_eq_prod hP.1, Complex.ofReal_re, varsigma, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
    have h0 : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i := hP.eigenvalues_nonneg i
    rcases max_cases 1 √((Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, one_pow]
      exact le_add_of_nonneg_right h0
    · rw [h, Real.sq_sqrt h0]
      exact le_add_of_nonneg_left zero_le_one
  · have hkey : (1 - Complex.I • Y)ᴴ * (1 - Complex.I • Y) = (1 + Yᴴ * Y) + (2 : ℂ) • matImPart Y := by
      have h2 : (2 : ℂ) • matImPart Y = (-Complex.I) • (Y - Yᴴ) := by
        rw [matImPart, smul_smul]
        congr 1
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, Complex.inv_I]
      rw [h2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, neg_smul,
        smul_sub]
      abel
    have hsq : ((1 - Complex.I • Y)ᴴ * (1 - Complex.I • Y)).det.re = ‖(1 - Complex.I • Y).det‖ ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hsq, hkey]
    have h2 : (0 : ℂ) ≤ 2 := by
      rw [Complex.le_def]
      simp
    exact det_le_det_add (Matrix.PosDef.one.add_posSemidef hP) (hY.smul h2)

/-- `Im (Y⁻¹) ⪰ 0` for `Y = D⁻¹` with `Im D ⪯ 0`. -/
lemma matImPart_inv_posSemidef {D : Matrix n n ℂ} (hD : (-matImPart D).PosSemidef) (hu : IsUnit D.det) :
    (matImPart D⁻¹).PosSemidef := by
  have h : matImPart D⁻¹ = (D⁻¹)ᴴ * (-matImPart D) * D⁻¹ := by
    have h1 : (D⁻¹)ᴴ * Dᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one]
    have h2 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    have h3 : (D⁻¹)ᴴ * (-(D - Dᴴ)) * D⁻¹ = D⁻¹ - (D⁻¹)ᴴ := by
      rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [matImPart, matImPart, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul, h3]
  rw [h]
  exact hD.conjTranspose_mul_mul_same _

end Matrices

/-! ### The determinant polynomial -/

lemma isMultiaffine_det {k : ℕ} (Ψ : Matrix (Fin k) (Fin k) ℂ) :
    IsMultiaffine (Matrix.diagonal (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)) +
      Ψ.map MvPolynomial.C).det := by
  intro m hm j
  refine MvPolynomial.degreeOf_le_iff.1 ?_ m hm
  set M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℂ) :=
    Matrix.diagonal (fun i => MvPolynomial.X i) + Ψ.map MvPolynomial.C with hM
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hsmul : ∀ f : MvPolynomial (Fin k) ℂ, MvPolynomial.degreeOf j (Equiv.Perm.sign τ • f) =
      MvPolynomial.degreeOf j f := by
    intro f
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, MvPolynomial.degreeOf_neg]
  rw [hsmul]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have h : ∀ i, MvPolynomial.degreeOf j (M (τ i) i) ≤ if i = j then 1 else 0 := by
    intro i
    rw [hM]
    rw [Matrix.add_apply, Matrix.map_apply]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [Matrix.diagonal_apply]
      split_ifs with h1 h2 h2
      · rw [h1, h2, MvPolynomial.degreeOf_X_self]
      · rw [h1, MvPolynomial.degreeOf_X_of_ne (Ne.symm h2)]
      · rw [MvPolynomial.degreeOf_zero]
        exact zero_le_one
      · rw [MvPolynomial.degreeOf_zero]
    · rw [MvPolynomial.degreeOf_C]
      exact Nat.zero_le _
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_ite_eq']
  simp

lemma eval_detPoly {k : ℕ} (Ψ : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) :
    MvPolynomial.eval z (Matrix.diagonal (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)) +
      Ψ.map MvPolynomial.C).det = (Matrix.diagonal z + Ψ).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

lemma det_diagonal_neg_I_add_ne_zero {k : ℕ} {Ψ : Matrix (Fin k) (Fin k) ℂ} (hΨ : (-matImPart Ψ).PosSemidef) :
    (Matrix.diagonal (fun _ => -Complex.I) + Ψ).det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  set M := Matrix.diagonal (fun _ : Fin k => -Complex.I) + Ψ with hM
  have hpd : (-matImPart M).PosDef := by
    have h1 : -matImPart M = 1 + -matImPart Ψ := by
      have h2 : M - Mᴴ = (Ψ - Ψᴴ) - (2 * Complex.I) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
        rw [hM, Matrix.conjTranspose_add, Matrix.diagonal_conjTranspose]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
          ring
        · simp [hij]
      have h3 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [matImPart, matImPart, h2, smul_sub, inv_smul_smul₀ h3]
      abel
    rw [h1]
    exact Matrix.PosDef.one.add_posSemidef hΨ
  have hpos := hpd.dotProduct_mulVec_pos hw
  have h0 : star w ⬝ᵥ (-matImPart M) *ᵥ w = 0 := by
    have hl : star w ⬝ᵥ Mᴴ *ᵥ w = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hMw, star_zero, zero_dotProduct]
    rw [matImPart, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_neg, dotProduct_smul,
      dotProduct_sub, hMw, hl, dotProduct_zero, sub_zero, smul_zero, neg_zero]
  exact hpos.ne' h0

theorem proof : QD.Multiaffine.Stmt := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨1 + 2 / (1 - 1 / 2), by norm_num, ?_, ?_, ?_⟩
  · intro a ha ha1
    have h1 : 0 < 1 - a := by linarith
    refine ⟨1 + 2 / (1 - a), by positivity, ?_⟩
    intro σ k m s hσ hs p hp0 hp v hv
    exact (main ha ha1 hσ hv k m s hs p hp0 hp).2
  · intro σ k m s hσ hs Ψ hΨ
    set P := (Matrix.diagonal (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)) + Ψ.map MvPolynomial.C).det
      with hP
    have hP0 : P ≠ 0 := by
      intro h
      apply det_diagonal_neg_I_add_ne_zero hΨ
      rw [← eval_detPoly, ← hP, h, map_zero]
    obtain ⟨hae, hbd⟩ := main hhalf hhalf1 hσ zero_le_one k m s hs P hP0 (isMultiaffine_det Ψ)
    simp only [hP, eval_detPoly] at hae hbd
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with x hx
      exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
    · have hrhs : (1 + (1 + 2 / (1 - 1 / 2)) * σ ^ (-(1 / 2 : ℝ))) ^ k =
          (1 + (1 + 2 / (1 - 1 / 2)) * (1 / σ) ^ (1 / 2 : ℝ)) ^ k := by
        rw [one_div σ, Real.inv_rpow hσ.le, Real.rpow_neg hσ.le]
      rw [hrhs]
      refine le_trans (lintegral_mono_ae ?_) hbd
      filter_upwards [hae] with x hx
      set D := Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ with hD
      have hu : IsUnit D.det := isUnit_iff_ne_zero.2 hx
      have hDim : matImPart D = matImPart Ψ := by
        have h : D - Dᴴ = Ψ - Ψᴴ := by
          rw [hD, Matrix.conjTranspose_add, Matrix.diagonal_conjTranspose]
          have : (star fun i => ((x i : ℝ) : ℂ)) = fun i => ((x i : ℝ) : ℂ) := by
            funext i
            exact Complex.conj_ofReal _
          rw [this]
          abel
        rw [matImPart, matImPart, h]
      have hY : (matImPart D⁻¹).PosSemidef := matImPart_inv_posSemidef (hDim ▸ hΨ) hu
      have hshift := shift D⁻¹ hY
      have hle : varsigma D⁻¹ ≤ ‖(1 - Complex.I • D⁻¹).det‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (hshift.1.trans hshift.2)
      have hς : 0 ≤ varsigma D⁻¹ :=
        Finset.prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)
      have hfac : (1 - Complex.I • D⁻¹) =
          (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ)) + Ψ) * D⁻¹ := by
        have h : Matrix.diagonal (fun i => ((x i : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ)) + Ψ =
            D - Complex.I • (1 : Matrix (Fin k) (Fin k) ℂ) := by
          rw [hD]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp
            ring
          · simp [hij]
        rw [h, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul, Matrix.one_mul]
      have hnorm : ‖(1 - Complex.I • D⁻¹).det‖ₑ =
          ‖(Matrix.diagonal (fun i => ((x i : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ)) + Ψ).det‖ₑ / ‖D.det‖ₑ := by
        rw [hfac, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', enorm_mul, enorm_inv hx,
          div_eq_mul_inv]
      rw [← ENNReal.ofReal_rpow_of_nonneg hς hhalf.le]
      refine ENNReal.rpow_le_rpow ?_ hhalf.le
      rw [← hnorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hle
  · intro n _ _ Y hY
    exact shift Y hY

end QD.Multiaffine
