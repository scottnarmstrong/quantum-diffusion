module

public import QD.Proofs.ItoFormula.FixedTime

/-!
# Coordinates, derivatives of `ℓ ∘ φ`, and integrability of the integrands

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* Derivatives of `ℓ ∘ φ` for a continuous linear form `ℓ` at points of the open set where `φ` is `C²`.
* A process whose coordinates in a basis are strongly progressive is strongly progressive.
* Sections `s ↦ f s ω` of a strongly progressive process are almost everywhere strongly measurable on `[0, T]`.
* Interval integrability of `∑ᵢ L(s)(σᵢ(s), σᵢ(s))` for a continuous vector-valued bilinear `L` and square integrable `σ`.
* Square integrability of the integrand `1_{s₀ ≤ s ≤ τ} Dφ(X_s)σᵢ(s)` along a path.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal Interval

namespace QD.ItoFormula

section Deriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {φ : E → F}

lemma fderiv_clm_comp (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (ℓ : F →L[ℝ] ℝ) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y => ℓ (φ y)) x = ℓ.comp (fderiv ℝ φ x) := by
  have hd : DifferentiableAt ℝ φ x :=
    (hφ.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  exact (ℓ.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

lemma fderiv2_clm_comp (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (ℓ : F →L[ℝ] ℝ) {x : E} (hx : x ∈ U)
    (v w : E) : fderiv ℝ (fderiv ℝ (fun y => ℓ (φ y))) x v w = ℓ (fderiv ℝ (fderiv ℝ φ) x v w) := by
  have hev : fderiv ℝ (fun y => ℓ (φ y)) =ᶠ[𝓝 x] fun y => ContinuousLinearMap.compL ℝ E F ℝ ℓ (fderiv ℝ φ y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [fderiv_clm_comp hU hφ ℓ hy]
    rfl
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y => ContinuousLinearMap.compL ℝ E F ℝ ℓ (fderiv ℝ φ y))
      ((ContinuousLinearMap.compL ℝ E F ℝ ℓ).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.compL ℝ E F ℝ ℓ).hasFDerivAt.comp x hd.hasFDerivAt
  rw [Filter.EventuallyEq.fderiv_eq hev, hcomp.fderiv]
  rfl

lemma continuousOn_fderiv_of_open (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) : ContinuousOn (fderiv ℝ φ) U :=
  hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)

lemma continuousOn_fderiv2_of_open (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U :=
  (hφ.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl

end Deriv

section Integrable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

omit [NormedSpace ℝ F] in
lemma intervalIntegrable_fun_sum' {α : Type*} (s : Finset α) {f : α → ℝ → F} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum (μ := volume) s h
  rwa [Finset.sum_fn] at this

lemma bilin_expandF (bE : Module.Basis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] F) (v w : E) :
    B v w = ∑ j, ∑ j', (bE.coord j v * bE.coord j' w) • B (bE j) (bE j') := by
  conv_lhs => rw [← bE.sum_repr v, ← bE.sum_repr w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Module.Basis.coord_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by rw [mul_comm]

lemma intervalIntegrable_quadF (bE : Module.Basis ι ℝ E) {a b : ℝ} (L : ℝ → E →L[ℝ] E →L[ℝ] F)
    (hL : ContinuousOn L (uIcc a b)) (σf : κ → ℝ → E)
    (hσ : ∀ i j j', IntervalIntegrable (fun s => bE.coord j (σf i s) * bE.coord j' (σf i s)) volume a b) :
    IntervalIntegrable (fun s => ∑ i, L s (σf i s) (σf i s)) volume a b := by
  have e : (fun s => ∑ i, L s (σf i s) (σf i s)) =
      fun s => ∑ i, ∑ j, ∑ j', (bE.coord j (σf i s) * bE.coord j' (σf i s)) • L s (bE j) (bE j') := by
    funext s
    exact Finset.sum_congr rfl fun i _ => bilin_expandF bE _ _ _
  rw [e]
  exact intervalIntegrable_fun_sum' _ fun i _ => intervalIntegrable_fun_sum' _ fun j _ =>
    intervalIntegrable_fun_sum' _ fun j' _ =>
      (hσ i j j').smul_continuousOn ((hL.clm_apply continuousOn_const).clm_apply continuousOn_const)

end Integrable

section Progressive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

lemma isStronglyProgressive_of_coord (bE : Module.Basis ι ℝ E) {f : ℝ≥0 → Ω → E}
    (h : ∀ j, IsStronglyProgressive ℱ fun t ω => bE.coord j (f t ω)) : IsStronglyProgressive ℱ f := by
  intro u
  have e : (fun p : Iic u × Ω => f p.1 p.2) = fun p => ∑ j, bE.coord j (f p.1 p.2) • bE j := by
    funext p
    simp only [Module.Basis.coord_apply]
    exact (bE.sum_repr _).symm
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => (h j u).smul_const (bE j)

lemma aesm_section_aux {G : Type*} [NormedAddCommGroup G] {m : MeasurableSpace Ω} {f : ℝ≥0 → Ω → G} (T : ℝ≥0)
    (hf : StronglyMeasurable fun p : Iic T × Ω => f p.1 p.2) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ => f s.toNNReal ω) (volume.restrict (Ι (0 : ℝ) T)) := by
  have h0 : Measurable fun x : ℝ => ((⟨min x.toNNReal T, min_le_right _ _⟩ : Iic T)) :=
    (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hg : StronglyMeasurable fun s : ℝ => f (min s.toNNReal T) ω :=
    hf.comp_measurable (h0.prodMk measurable_const)
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le (NNReal.coe_nonneg T)] at hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

lemma aesm_section {G : Type*} [NormedAddCommGroup G] {f : ℝ≥0 → Ω → G} (hf : IsStronglyProgressive ℱ f)
    (T : ℝ≥0) (ω : Ω) : AEStronglyMeasurable (fun s : ℝ => f s.toNNReal ω) (volume.restrict (Ι (0 : ℝ) T)) :=
  @aesm_section_aux Ω G _ (ℱ T) f T (hf T) ω

end Progressive

section Square

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι] {κ : Type*}

/-- **Square integrability of the integrand of `φ(X)`** along a path where `X` is continuous and in `U` on `[s₀, τ]`. -/
lemma intervalIntegrable_sq_integrand (bE : Module.Basis ι ℝ E) {U : Set E} {φ : E → F}
    (hφc : ContinuousOn (fderiv ℝ φ) U) {X : ℝ≥0 → Ω → E} {σ : κ → ℝ≥0 → Ω → E} {s₀ : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (i : κ)
    (hprog : IsStronglyProgressive ℱ fun s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (fun ω' => fderiv ℝ φ (X s ω') (σ i s ω')) ω) {ω : Ω}
    (hX : ContinuousOn (fun u => X u ω) (tset s₀ (τ ω))) (hXU : ∀ v ∈ tset s₀ (τ ω), X v ω ∈ U)
    (hσ : ∀ j (T : ℝ≥0), IntervalIntegrable (fun s : ℝ => bE.coord j (σ i s.toNNReal ω) ^ 2) volume 0 T)
    (T : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => ‖{ω' | s₀ ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (fun ω' => fderiv ℝ φ (X s.toNNReal ω') (σ i s.toNNReal ω')) ω‖ ^ 2) volume 0 T := by
  set CE := ∑ j, ‖bE j‖ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := Finset.sum_nonneg fun j _ => sq_nonneg _
  set T' := clampTime s₀ T (τ ω) with hT'
  -- a bound for `Dφ(X)` on the compact part of the path
  obtain ⟨C, hC⟩ : ∃ C, ∀ v ∈ Icc s₀ T', s₀ ≤ v → (v : WithTop ℝ≥0) ≤ τ ω → ‖fderiv ℝ φ (X v ω)‖ ≤ C := by
    by_cases h : (s₀ : WithTop ℝ≥0) ≤ τ ω
    · have hsub : Icc s₀ T' ⊆ tset s₀ (τ ω) := fun v hv =>
        ⟨hv.1, (WithTop.coe_le_coe.2 hv.2).trans (clampTime_mem h T).2⟩
      have hcont : ContinuousOn (fun v => fderiv ℝ φ (X v ω)) (Icc s₀ T') :=
        hφc.comp (hX.mono hsub) fun v hv => hXU v (hsub hv)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨C, fun v hv _ _ => hC v hv⟩
    · exact ⟨0, fun v _ h1 h2 => absurd ((WithTop.coe_le_coe.2 h1).trans h2) h⟩
  set C' := max C 0
  have hg : IntervalIntegrable (fun s : ℝ => C' ^ 2 * (CE * ∑ j, bE.coord j (σ i s.toNNReal ω) ^ 2)) volume 0 T :=
    (intervalIntegrable_fun_sum' _ fun j _ => hσ j T).const_mul _ |>.const_mul _
  refine hg.mono_fun' (((aesm_section hprog T ω).norm).pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le (NNReal.coe_nonneg T)] at hs
  simp only [norm_pow, norm_norm]
  by_cases hin : s₀ ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · rw [indicator_of_mem (show ω ∈ {ω' | s₀ ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω'} from hin)]
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hsT' : s.toNNReal ≤ T' := by
      refine WithTop.coe_le_coe.1 ?_
      rw [hT', coe_clampTime]
      exact le_max_of_le_right (le_min (WithTop.coe_le_coe.2 hsT) hin.2)
    have hb := (hC _ ⟨hin.1, hsT'⟩ hin.1 hin.2).trans (le_max_left C 0)
    have h1 : ‖fderiv ℝ φ (X s.toNNReal ω) (σ i s.toNNReal ω)‖ ≤ C' * ‖σ i s.toNNReal ω‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have h2 := norm_sq_le_coord bE (σ i s.toNNReal ω)
    calc ‖fderiv ℝ φ (X s.toNNReal ω) (σ i s.toNNReal ω)‖ ^ 2 ≤ (C' * ‖σ i s.toNNReal ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C' ^ 2 * ‖σ i s.toNNReal ω‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  · rw [indicator_of_notMem (show ω ∉ {ω' | s₀ ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ τ ω'} from hin),
      norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hCE0 (Finset.sum_nonneg fun j _ => sq_nonneg _))

end Square

end QD.ItoFormula
