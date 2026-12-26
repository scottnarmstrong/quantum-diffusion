module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# A process with the Gaussian conditional characteristic function is a Brownian family

If an adapted family `X` satisfies `E[1_A e^{i θ·(X_t - X_s)}] = P(A) e^{-|θ|²(t - s)/2}` for `A ∈ ℱ_s`, starts at zero
and
has continuous paths, then it has the increment laws of the Brownian family `W`, hence is a Brownian family for `ℱ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X : ι → ℝ≥0 → Ω → ℝ}

/-- The conditional characteristic function of the increments of a Brownian family. -/
def CharTest (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ (J : Finset ι) (θ : ι → ℝ) (A : Set Ω), MeasurableSet[ℱ s] A →
    ∫ ω in A, cexp (I * ((∑ i ∈ J, θ i * (X i t ω - X i s ω) : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) * (Real.exp (-((∑ i ∈ J, θ i ^ 2) * ((t : ℝ) - s) / 2)) : ℂ)

/-- A Brownian family passes the test. -/
lemma charTest_of_brownian (hW : IsBrownianFamily P ℱ W) : CharTest P ℱ W := by
  intro s t hst J θ A hA
  have := hW.1
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  have hm : ∀ i u, Measurable (W i u) := fun i u => (hW.2.2.2.1 i u).mono (ℱ.le u) le_rfl
  set g : (ι → ℝ≥0 → ℝ) → ℂ := fun p => cexp (I * ((∑ i ∈ J, θ i * p i (t - s) : ℝ) : ℂ)) with hg
  have hgm : Measurable g := by
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul I)
    exact Finset.measurable_sum _ fun i _ => by fun_prop
  set D : Ω → ι → ℝ≥0 → ℝ := fun ω i u => W i (s + u) ω - W i s ω with hD
  have hDm : Measurable D :=
    Measurable.of_eval fun i => Measurable.of_eval fun u => (hm i _).sub (hm i _)
  have hfg : (fun ω => cexp (I * ((∑ i ∈ J, θ i * (W i t ω - W i s ω) : ℝ) : ℂ))) = fun ω => g (D ω) := by
    funext ω
    simp only [hg, hD, add_tsub_cancel_of_le hst]
  have hind : IndepFun (A.indicator fun _ => (1 : ℂ)) (fun ω => g (D ω)) P := by
    rw [IndepFun_iff_Indep]
    have h1 : MeasurableSpace.comap (A.indicator fun _ => (1 : ℂ)) inferInstance ≤ ℱ s :=
      (measurable_const.indicator hA).comap_le
    have h2 : MeasurableSpace.comap (fun ω => g (D ω)) inferInstance ≤ MeasurableSpace.comap D inferInstance := by
      have e : (fun ω => g (D ω)) = g ∘ D := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hgm.comap_le
    have h := indep_of_indep_of_le_right (hW.2.2.2.2 s) h1
    exact (indep_of_indep_of_le_left h h2).symm
  have hprod := hind.integral_fun_mul_eq_mul_integral
    (aestronglyMeasurable_const.indicator hAm) (hgm.comp hDm).aestronglyMeasurable
  have e1 : (fun ω => A.indicator (fun _ => (1 : ℂ)) ω * g (D ω)) = A.indicator fun ω => g (D ω) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [e1, integral_indicator hAm, integral_indicator_const (1 : ℂ) hAm, Complex.real_smul, mul_one] at hprod
  rw [hfg, hprod]
  congr 1
  rw [← hfg]
  have hlaw : ∀ i, HasLaw (W i t - W i s) (gaussianReal 0 (nndist t.1 s.1)) P := fun i =>
    (hW.2.1 i).toIsPreBrownianReal.hasLaw_sub t s
  have hn : (nndist t.1 s.1 : ℝ) = (t : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  have hinc : iIndepFun (fun (i : J) ω => W i t ω - W i s ω) P := by
    have hp : Measurable fun p : ℝ≥0 → ℝ => p t - p s := (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (hW.2.2.1.precomp (Subtype.val_injective (p := (· ∈ J)))).comp _ fun _ => hp
  have hfac := hinc.integral_fun_prod_comp
    (f := fun (i : J) (x : ℝ) => cexp (((θ i : ℝ) : ℂ) * (x : ℂ) * I))
    (fun i => ((hm i t).sub (hm i s)).aemeasurable) (fun i => by
      have h : Continuous fun x : ℝ => cexp (((θ i : ℝ) : ℂ) * (x : ℂ) * I) := by fun_prop
      exact h.aestronglyMeasurable)
  have e2 : (fun ω => cexp (I * ((∑ i ∈ J, θ i * (W i t ω - W i s ω) : ℝ) : ℂ))) =
      fun ω => ∏ i : J, cexp (((θ i : ℝ) : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) * I) := by
    funext ω
    rw [← Complex.exp_sum, ← Finset.sum_coe_sort J]
    push_cast
    rw [Finset.mul_sum]
    exact congrArg cexp (Finset.sum_congr rfl fun i _ => by ring)
  have h3 : ∀ i : J, ∫ ω, cexp (((θ i : ℝ) : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) * I) ∂P =
      cexp (-((((t : ℝ) - s) * θ i ^ 2 / 2 : ℝ) : ℂ)) := by
    intro i
    have h4 : ∫ ω, cexp (((θ i : ℝ) : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) * I) ∂P =
        charFun (gaussianReal 0 (nndist t.1 s.1)) (θ i) := by
      have h5 : Continuous fun x : ℝ => cexp (((θ i : ℝ) : ℂ) * (x : ℂ) * I) := by fun_prop
      rw [charFun_apply_real, ← (hlaw i).map_eq, integral_map (hlaw i).aemeasurable h5.aestronglyMeasurable]
      rfl
    rw [h4, charFun_gaussianReal]
    congr 1
    rw [show ((nndist t.1 s.1 : ℝ≥0) : ℂ) = (((t : ℝ) - s : ℝ) : ℂ) by rw [← hn]]
    push_cast
    ring
  rw [e2, hfac, Finset.prod_congr rfl fun i _ => h3 i, ← Complex.exp_sum, Complex.ofReal_exp]
  congr 1
  rw [Finset.sum_coe_sort J (fun i => -((((t : ℝ) - s) * θ i ^ 2 / 2 : ℝ) : ℂ))]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The test against bounded functions known at time `s`. -/
lemma CharTest.integral_mul [IsProbabilityMeasure Q] (h : CharTest Q ℱ X) (hX : ∀ i t, Measurable[ℱ t] (X i t))
    {s t : ℝ≥0} (hst : s ≤ t) (J : Finset ι) (θ : ι → ℝ) {G : Ω → ℂ} (hG : Measurable[ℱ s] G) (hG1 : ∀ ω, ‖G ω‖ ≤ 1) :
    ∫ ω, G ω * cexp (I * ((∑ i ∈ J, θ i * (X i t ω - X i s ω) : ℝ) : ℂ)) ∂Q =
      (∫ ω, G ω ∂Q) * (Real.exp (-((∑ i ∈ J, θ i ^ 2) * ((t : ℝ) - s) / 2)) : ℂ) := by
  set f : Ω → ℂ := fun ω => cexp (I * ((∑ i ∈ J, θ i * (X i t ω - X i s ω) : ℝ) : ℂ)) with hf
  set c : ℂ := (Real.exp (-((∑ i ∈ J, θ i ^ 2) * ((t : ℝ) - s) / 2)) : ℂ) with hc
  have hfm : Measurable f := by
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul I)
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
    exact ((hX i t).mono (ℱ.le _) le_rfl).sub ((hX i s).mono (ℱ.le _) le_rfl)
  have hfi : Integrable f Q := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    simp only [hf]
    rw [mul_comm]
    exact (norm_exp_ofReal_mul_I _).le)
  have hce : (fun _ => c) =ᵐ[Q] (condExp (ℱ s) Q f) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hfi (fun _ _ _ => (integrable_const c).integrableOn)
      (fun A hA _ => ?_) aestronglyMeasurable_const
    rw [setIntegral_const, Complex.real_smul]
    exact (h s t hst J θ A hA).symm
  have hGm : Measurable G := hG.mono (ℱ.le _) le_rfl
  have hGf : Integrable (G * f) Q := hfi.bdd_mul hGm.aestronglyMeasurable (ae_of_all _ hG1)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := ℱ s) (μ := Q)
    hG.stronglyMeasurable hGf hfi
  have h1 : ∫ ω, G ω * f ω ∂Q = ∫ ω, (condExp (ℱ s) Q (fun ω => (ContinuousLinearMap.mul ℝ ℂ) (G ω) (f ω))) ω ∂Q := by
    rw [integral_condExp (ℱ.le _)]
    rfl
  rw [h1, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hce] with ω h2 h3
  rw [h2, ContinuousLinearMap.mul_apply', ← h3]

/-- The characteristic function of the increments along a monotone sequence of times. -/
lemma CharTest.integral_exp_sum [IsProbabilityMeasure Q] (h : CharTest Q ℱ X) (hX : ∀ i t, Measurable[ℱ t] (X i t))
    {r : ℕ → ℝ≥0} (hr : Monotone r) (J : Finset ι) (θ : ℕ → ι → ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ (r 0)] A)
    (m : ℕ) :
    ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ j ∈ Finset.range m,
        ∑ i ∈ J, θ j i * (X i (r (j + 1)) ω - X i (r j) ω) : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) * ∏ j ∈ Finset.range m,
        (Real.exp (-((∑ i ∈ J, θ j i ^ 2) * ((r (j + 1) : ℝ) - r j) / 2)) : ℂ) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Finset.prod_empty]
    rw [integral_indicator_const (1 : ℂ) (ℱ.le _ _ hA), Complex.real_smul, mul_one]
  | succ m ih =>
    set G : Ω → ℂ := fun ω => A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ j ∈ Finset.range m,
      ∑ i ∈ J, θ j i * (X i (r (j + 1)) ω - X i (r j) ω) : ℝ) : ℂ)) with hG
    have hGm : Measurable[ℱ (r m)] G := by
      refine (measurable_const.indicator (ℱ.mono (hr (Nat.zero_le m)) _ hA)).mul
        (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul I))
      refine Finset.measurable_sum _ fun j hj => Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
      have hj' := Finset.mem_range.1 hj
      exact ((hX i _).mono (ℱ.mono (hr hj')) le_rfl).sub ((hX i _).mono (ℱ.mono (hr hj'.le)) le_rfl)
    have hG1 : ∀ ω, ‖G ω‖ ≤ 1 := by
      intro ω
      simp only [hG, norm_mul]
      rw [mul_comm I, norm_exp_ofReal_mul_I, mul_one]
      by_cases h : ω ∈ A <;> simp [h]
    have hsplit : ∀ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ j ∈ Finset.range (m + 1),
          ∑ i ∈ J, θ j i * (X i (r (j + 1)) ω - X i (r j) ω) : ℝ) : ℂ)) =
        G ω * cexp (I * ((∑ i ∈ J, θ m i * (X i (r (m + 1)) ω - X i (r m) ω) : ℝ) : ℂ)) := by
      intro ω
      simp only [hG]
      rw [Finset.sum_range_succ, ofReal_add, mul_add, Complex.exp_add, mul_assoc]
    rw [integral_congr_ae (ae_of_all _ hsplit), h.integral_mul hX (hr m.le_succ) J (θ m) hGm hG1, ih,
      Finset.prod_range_succ, mul_assoc]

/-- The increments after `t`, as a family indexed by component and elapsed time. -/
def incrFamily (X : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (p : ι × ℝ≥0) : ℝ :=
  X p.1 (t + p.2) ω - X p.1 t ω

lemma measurable_incrFamily (hX : ∀ i t, Measurable (X i t)) (t : ℝ≥0) : Measurable (incrFamily X t) :=
  Measurable.of_eval fun _ => (hX _ _).sub (hX _ _)

/-- Two finite measures on a product with the same finite marginals are equal. -/
lemma measure_eq_of_marginals {κ : Type} {μ ν : Measure (κ → ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ I : Finset κ, μ.map I.restrict = ν.map I.restrict) : μ = ν := by
  have h1 : IsProjectiveLimit μ (fun I : Finset κ => ν.map I.restrict) := h
  have h2 : IsProjectiveLimit ν (fun I : Finset κ => ν.map I.restrict) := fun _ => rfl
  exact h1.unique h2

/-- The finite-dimensional laws of the increments after `t`, restricted to an event known at `t`. -/
lemma map_incr_restrict [IsProbabilityMeasure Q] (hW : IsBrownianFamily P ℱ W) (h : CharTest Q ℱ X)
    (hX : ∀ i t, Measurable[ℱ t] (X i t)) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ t] A)
    (K : Finset (ι × ℝ≥0)) :
    (Q.restrict A).map (fun ω => K.restrict (incrFamily X t ω)) =
      Q A • P.map (fun ω => K.restrict (incrFamily W t ω)) := by
  classical
  have := hW.1
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  set J : Finset ι := K.image Prod.fst with hJ
  set U : Finset ℝ≥0 := K.image Prod.snd with hU
  set m := U.card with hm
  set e := U.orderEmbOfFin hm.symm with he
  set r : ℕ → ℝ≥0 := fun j => match j with
    | 0 => t
    | j + 1 => t + if h : j < m then e ⟨j, h⟩ else U.sup id with hr
  have hsup : ∀ k : Fin m, e k ≤ U.sup id := fun k =>
    Finset.le_sup (f := id) (U.orderEmbOfFin_mem hm.symm k)
  have hr0 : r 0 = t := rfl
  have hmono : Monotone r := by
    refine monotone_nat_of_le_succ fun j => ?_
    cases j with
    | zero => exact le_add_of_nonneg_right zero_le
    | succ j =>
      refine add_le_add le_rfl ?_
      by_cases h1 : j + 1 < m
      · have h0 : j < m := j.lt_succ_self.trans h1
        rw [dite_eq_left h0, dite_eq_left h1]
        exact e.monotone j.le_succ
      · rw [dite_eq_right h1]
        split_ifs with h0
        · exact hsup _
        · exact le_rfl
  set V : (ι → ℝ≥0 → Ω → ℝ) → Ω → EuclideanSpace ℝ (Fin m × J) := fun Y ω =>
    WithLp.toLp 2 fun q => Y q.2 (r (q.1 + 1)) ω - Y q.2 (r q.1) ω with hV
  have hVm : ∀ Y : ι → ℝ≥0 → Ω → ℝ, (∀ i u, Measurable (Y i u)) → Measurable (V Y) := fun Y hY =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q => (hY _ _).sub (hY _ _))
  have hXm : ∀ i u, Measurable (X i u) := fun i u => (hX i u).mono (ℱ.le u) le_rfl
  have hWm : ∀ i u, Measurable (W i u) := fun i u => (hW.2.2.2.1 i u).mono (ℱ.le u) le_rfl
  have hchar : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (Y : ι → ℝ≥0 → Ω → ℝ), CharTest ν ℱ Y →
      (∀ i u, Measurable[ℱ u] (Y i u)) → ∀ B : Set Ω, MeasurableSet[ℱ t] B → ∀ l : EuclideanSpace ℝ (Fin m × J),
      charFun ((ν.restrict B).map (V Y)) l = (ν.real B : ℂ) * ∏ j ∈ Finset.range m,
        (Real.exp (-((∑ i ∈ J, (if h : j < m ∧ i ∈ J then l (⟨j, h.1⟩, ⟨i, h.2⟩) else 0) ^ 2) *
          ((r (j + 1) : ℝ) - r j) / 2)) : ℂ) := by
    intro ν _ Y hY hYm B hB l
    set θ : ℕ → ι → ℝ := fun j i => if h : j < m ∧ i ∈ J then l (⟨j, h.1⟩, ⟨i, h.2⟩) else 0 with hθ
    have hY' : Measurable (V Y) := hVm Y fun i u => (hYm i u).mono (ℱ.le u) le_rfl
    have hsum := hY.integral_exp_sum hYm hmono J θ (A := B) (by rw [hr0]; exact hB) m
    have hg : Continuous fun v : EuclideanSpace ℝ (Fin m × J) => cexp ((⟪v, l⟫ : ℂ) * I) := by fun_prop
    rw [charFun_apply, integral_map hY'.aemeasurable hg.aestronglyMeasurable]
    refine Eq.trans ?_ hsum
    rw [← integral_indicator (ℱ.le _ _ hB)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hin : ⟪V Y ω, l⟫ = ∑ j ∈ Finset.range m, ∑ i ∈ J, θ j i * (Y i (r (j + 1)) ω - Y i (r j) ω) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : θ j i = l (j, i) := by
        simp only [hθ]
        rw [dite_eq_left ⟨j.isLt, i.2⟩]
      rw [h1]
      simp only [hV, RCLike.inner_apply, conj_trivial]
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, one_mul, hin]
      rw [mul_comm]
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  have hlaw : (Q.restrict A).map (V X) = Q A • P.map (V W) := by
    have : IsFiniteMeasure (Q A • P.map (V W)) := Measure.smul_finite _ (measure_ne_top _ _)
    refine Measure.ext_of_charFun (funext fun l => ?_)
    have h1 := hchar Q X h hX A hA l
    have h2 := hchar P W (charTest_of_brownian hW) hW.2.2.2.1 Set.univ MeasurableSet.univ l
    rw [Measure.restrict_univ, probReal_univ, ofReal_one, one_mul] at h2
    rw [h1, ← h2]
    simp only [charFun_apply]
    rw [integral_smul_measure, Complex.real_smul]
    rfl
  -- the increments after `t` are sums of consecutive increments
  have hk : ∀ p : K, ∃ k : Fin m, e k = p.1.2 := by
    intro p
    have h1 : p.1.2 ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ p.2)
    exact h1
  choose k hk using hk
  set g : EuclideanSpace ℝ (Fin m × J) → (K → ℝ) := fun v p =>
    ∑ j : Fin m, if j ≤ k p then v (j, ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩) else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.of_eval fun p => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)
    · exact measurable_const
  have hgV : ∀ Y : ι → ℝ≥0 → Ω → ℝ, (fun ω => K.restrict (incrFamily Y t ω)) = g ∘ V Y := by
    intro Y
    funext ω p
    have h1 : ∑ j : Fin m, (if j ≤ k p then
        Y p.1.1 (r (j + 1)) ω - Y p.1.1 (r j) ω else 0) =
        ∑ j ∈ Finset.range (k p + 1), (Y p.1.1 (r (j + 1)) ω - Y p.1.1 (r j) ω) := by
      have e1 : Finset.range (k p + 1) = (Finset.range m).filter (· ≤ (k p : ℕ)) := by
        ext j
        have := (k p).isLt
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [e1, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
      rfl
    have h2 : r (k p + 1) = t + p.1.2 := by
      simp only [hr]
      rw [dite_eq_left (k p).isLt, Fin.eta, hk p]
    simp only [Function.comp_apply, Finset.restrict_def, incrFamily, hg, hV]
    rw [h1, Finset.sum_range_sub (fun j => Y p.1.1 (r j) ω), h2, hr0]
  rw [hgV X, hgV W, ← Measure.map_map hgm (hVm X hXm), ← Measure.map_map hgm (hVm W hWm), hlaw, Measure.map_smul]
  exact hgm.aemeasurable

/-- The law of the increments after `t` on an event known at `t`. -/
lemma map_incrFamily_restrict [IsProbabilityMeasure Q] (hW : IsBrownianFamily P ℱ W) (h : CharTest Q ℱ X)
    (hX : ∀ i t, Measurable[ℱ t] (X i t)) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    (Q.restrict A).map (incrFamily X t) = Q A • P.map (incrFamily W t) := by
  have := hW.1
  have hXm : ∀ i u, Measurable (X i u) := fun i u => (hX i u).mono (ℱ.le u) le_rfl
  have hWm : ∀ i u, Measurable (W i u) := fun i u => (hW.2.2.2.1 i u).mono (ℱ.le u) le_rfl
  have : IsFiniteMeasure (Q A • P.map (incrFamily W t)) := Measure.smul_finite _ (measure_ne_top _ _)
  refine measure_eq_of_marginals fun K => ?_
  rw [Measure.map_smul, Measure.map_map (Finset.measurable_restrict K) (measurable_incrFamily hXm t),
    Measure.map_map (Finset.measurable_restrict K) (measurable_incrFamily hWm t)]
  · exact map_incr_restrict hW h hX t hA K
  · exact (Finset.measurable_restrict K).aemeasurable

/-- **The test characterizes Brownian families.** -/
theorem isBrownianFamily_of_charTest [IsProbabilityMeasure Q] (hW : IsBrownianFamily P ℱ W) (h : CharTest Q ℱ X)
    (hX : ∀ i t, Measurable[ℱ t] (X i t)) (hX0 : ∀ i, ∀ᵐ ω ∂Q, X i 0 ω = 0)
    (hXc : ∀ i, ∀ᵐ ω ∂Q, Continuous fun t => X i t ω) : IsBrownianFamily Q ℱ X := by
  have := hW.1
  have hXm : ∀ i u, Measurable (X i u) := fun i u => (hX i u).mono (ℱ.le u) le_rfl
  have hWm : ∀ i u, Measurable (W i u) := fun i u => (hW.2.2.2.1 i u).mono (ℱ.le u) le_rfl
  have hW0 : ∀ i, ∀ᵐ ω ∂P, W i 0 ω = 0 := fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  -- the joint law of the paths
  set Φ : (ι → ℝ≥0 → Ω → ℝ) → Ω → ι × ℝ≥0 → ℝ := fun Y ω p => Y p.1 p.2 ω with hΦ
  have hΦm : ∀ Y : ι → ℝ≥0 → Ω → ℝ, (∀ i u, Measurable (Y i u)) → Measurable (Φ Y) := fun Y hY =>
    Measurable.of_eval fun p => hY _ _
  have hlaw : Q.map (Φ X) = P.map (Φ W) := by
    refine measure_eq_of_marginals fun K => ?_
    have h1 := map_incr_restrict hW h hX 0 (A := Set.univ) MeasurableSet.univ K
    rw [Measure.restrict_univ, measure_univ, one_smul] at h1
    have hae : ∀ (ν : Measure Ω) (Y : ι → ℝ≥0 → Ω → ℝ), (∀ i, ∀ᵐ ω ∂ν, Y i 0 ω = 0) →
        (fun ω => K.restrict (incrFamily Y 0 ω)) =ᵐ[ν] fun ω => K.restrict (Φ Y ω) := by
      intro ν Y hY
      have h2 : ∀ᵐ ω ∂ν, ∀ p ∈ K, Y p.1 0 ω = 0 := (ae_ball_iff K.countable_toSet).2 fun p _ => hY p.1
      filter_upwards [h2] with ω hω
      funext p
      simp only [Finset.restrict_def, incrFamily, hΦ, zero_add, hω p.1 p.2, sub_zero]
    rw [Measure.map_congr (hae Q X hX0), Measure.map_congr (hae P W hW0)] at h1
    rw [Measure.map_map (Finset.measurable_restrict K) (hΦm X hXm),
      Measure.map_map (Finset.measurable_restrict K) (hΦm W hWm)]
    exact h1
  have htrans : ∀ C : Set (ι × ℝ≥0 → ℝ), MeasurableSet C → Q (Φ X ⁻¹' C) = P (Φ W ⁻¹' C) := by
    intro C hC
    rw [← Measure.map_apply (hΦm X hXm) hC, ← Measure.map_apply (hΦm W hWm) hC, hlaw]
  refine ⟨inferInstance, fun i => ?_, ?_, hX, fun t => ?_⟩
  · refine { hasLaw := fun I => ?_, cont := hXc i }
    have h1 := (hW.2.1 i).toIsPreBrownianReal.hasLaw I
    have hg : Measurable fun (y : ι × ℝ≥0 → ℝ) (u : I) => y (i, u.1) :=
      Measurable.of_eval fun u => measurable_pi_apply _
    refine ⟨(Measurable.of_eval fun u : I => hXm i u.1).aemeasurable, ?_⟩
    rw [← h1.map_eq]
    have e : ∀ Y : ι → ℝ≥0 → Ω → ℝ, (fun ω => I.restrict (fun u => Y i u ω)) =
        (fun (y : ι × ℝ≥0 → ℝ) (u : I) => y (i, u.1)) ∘ Φ Y := fun Y => rfl
    rw [e X, e W, ← Measure.map_map hg (hΦm X hXm), ← Measure.map_map hg (hΦm W hWm), hlaw]
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hc : ∀ i : ι, Measurable fun (y : ι × ℝ≥0 → ℝ) (u : ℝ≥0) => y (i, u) := fun i =>
      Measurable.of_eval fun u => measurable_pi_apply _
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hW.2.2.1) S hsets
    have h2 : ∀ (Y : ι → ℝ≥0 → Ω → ℝ) (i : ι), (fun ω u => Y i u ω) ⁻¹' sets i =
        Φ Y ⁻¹' ((fun (y : ι × ℝ≥0 → ℝ) (u : ℝ≥0) => y (i, u)) ⁻¹' sets i) := fun _ _ => rfl
    have h3 : ∀ Y : ι → ℝ≥0 → Ω → ℝ, (⋂ i ∈ S, (fun ω u => Y i u ω) ⁻¹' sets i) =
        Φ Y ⁻¹' ⋂ i ∈ S, (fun (y : ι × ℝ≥0 → ℝ) (u : ℝ≥0) => y (i, u)) ⁻¹' sets i := by
      intro Y
      simp only [Set.preimage_iInter, h2]
    rw [h3 X, htrans _ (Finset.measurableSet_biInter S fun i hi => (hsets i hi).preimage (hc i)), ← h3 W, h1]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [h2 X, htrans _ ((hsets i hi).preimage (hc i)), ← h2 W]
  · rw [Indep_iff]
    rintro B A ⟨C, hC, rfl⟩ hA
    have hAm : MeasurableSet A := ℱ.le _ _ hA
    have hcur : Measurable fun (y : ι × ℝ≥0 → ℝ) (i : ι) (u : ℝ≥0) => y (i, u) :=
      Measurable.of_eval fun i => Measurable.of_eval fun u => measurable_pi_apply _
    have hC' := hC.preimage hcur
    have e : (fun ω i u => X i (t + u) ω - X i t ω) ⁻¹' C =
        incrFamily X t ⁻¹' ((fun (y : ι × ℝ≥0 → ℝ) (i : ι) (u : ℝ≥0) => y (i, u)) ⁻¹' C) := rfl
    have key : ∀ B : Set Ω, MeasurableSet[ℱ t] B →
        Q (incrFamily X t ⁻¹' ((fun (y : ι × ℝ≥0 → ℝ) (i : ι) (u : ℝ≥0) => y (i, u)) ⁻¹' C) ∩ B) =
          Q B * P.map (incrFamily W t) ((fun (y : ι × ℝ≥0 → ℝ) (i : ι) (u : ℝ≥0) => y (i, u)) ⁻¹' C) := by
      intro B hB
      have h1 := congrArg (fun μ => μ ((fun (y : ι × ℝ≥0 → ℝ) (i : ι) (u : ℝ≥0) => y (i, u)) ⁻¹' C))
        (map_incrFamily_restrict hW h hX t hB)
      simp only [Measure.smul_apply, smul_eq_mul] at h1
      rw [Measure.map_apply (measurable_incrFamily hXm t) hC',
        Measure.restrict_apply (hC'.preimage (measurable_incrFamily hXm t))] at h1
      exact h1
    have h0 := key Set.univ MeasurableSet.univ
    rw [Set.inter_univ, measure_univ, one_mul] at h0
    rw [e, key A hA, h0, mul_comm]

end QD.M8LawClaim
