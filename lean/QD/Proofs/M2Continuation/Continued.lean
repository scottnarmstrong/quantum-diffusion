module

public import QD.Statements.Background.ItoFormula
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import QD.Lib.PairIncrement
public import QD.Proofs.M2Continuation.Algebra

/-!
# (6.9) (Lemma 6.2)

Itô's formula for `(s, X) ↦ 𝒴`, applied to the Itô process `X` of (6.8).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate Topology
open QD.Lib.ContinuationMap QD.Lib.PairIncrement

namespace QD.M2Continuation

/-- The live times `[s_in, s_fin] ∩ [0, σ]`. -/
@[expose] def IsLive {Ω : Type*} (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : Prop :=
  sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω

section Live

variable {Ω : Type*} {sIn sFin : ℝ≥0} {σ : Ω → WithTop ℝ≥0}

lemma setOf_stopped (s : ℝ≥0) :
    {ω | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ min (σ ω) (sFin : WithTop ℝ≥0)} = {ω | IsLive sIn sFin σ s ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, IsLive, le_min_iff, WithTop.coe_le_coe]
  tauto

lemma IsLive.stopped {t : ℝ≥0} {ω : Ω} (h : IsLive sIn sFin σ t ω) :
    sIn ≤ t ∧ (t : WithTop ℝ≥0) ≤ min (σ ω) (sFin : WithTop ℝ≥0) :=
  (Set.ext_iff.1 (setOf_stopped t) ω).2 h

lemma isLive_of_stopped {t : ℝ≥0} {ω : Ω} (h1 : sIn ≤ t) (h2 : (t : WithTop ℝ≥0) ≤ min (σ ω) (sFin : WithTop ℝ≥0)) :
    IsLive sIn sFin σ t ω :=
  (Set.ext_iff.1 (setOf_stopped t) ω).1 ⟨h1, h2⟩

lemma IsLive.start {t : ℝ≥0} {ω : Ω} (h : IsLive sIn sFin σ t ω) : IsLive sIn sFin σ sIn ω :=
  ⟨le_rfl, h.1.trans h.2.1, (WithTop.coe_le_coe.2 h.1).trans h.2.2⟩

lemma IsLive.uIcc {t : ℝ≥0} {ω : Ω} (h : IsLive sIn sFin σ t ω) {r : ℝ} (hr : r ∈ Set.uIcc (sIn : ℝ) t) :
    IsLive sIn sFin σ r.toNNReal ω ∧ (r.toNNReal : ℝ) = r := by
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h.1)] at hr
  have h1 : sIn ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.1
  have h2 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
  exact ⟨⟨h1, h2.trans h.2.1, (WithTop.coe_le_coe.2 h2).trans h.2.2⟩,
    Real.coe_toNNReal r (sIn.coe_nonneg.trans hr.1)⟩

/-- A process integrable up to every live time is integrable, after cutting it off outside the live times. -/
lemma intervalIntegrable_indicator_isLive {E : Type*} [NormedAddCommGroup E] (f : ℝ≥0 → Ω → E) (ω : Ω)
    (hf : ∀ t, IsLive sIn sFin σ t ω → IntervalIntegrable (fun r : ℝ => f r.toNNReal ω) volume sIn t) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => {ω' | IsLive sIn sFin σ r.toNNReal ω'}.indicator (f r.toNNReal) ω)
      volume sIn t := by
  set T : ℝ≥0 := (min (σ ω) (sFin : WithTop ℝ≥0)).untopA with hTdef
  have hT : (T : WithTop ℝ≥0) = min (σ ω) (sFin : WithTop ℝ≥0) := by
    have hne : min (σ ω) (sFin : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    simp only [hTdef, WithTop.untopA_eq_untop hne, WithTop.coe_untop]
  have hliveT : ∀ s : ℝ≥0, IsLive sIn sFin σ s ω ↔ sIn ≤ s ∧ s ≤ T := by
    intro s
    have h : (sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ min (σ ω) (sFin : WithTop ℝ≥0)) ↔ IsLive sIn sFin σ s ω :=
      Set.ext_iff.1 (setOf_stopped s) ω
    rw [← h, ← hT, WithTop.coe_le_coe]
  have h := intervalIntegrable_live sIn T (fun r => f r.toNNReal ω)
    (fun hle => hf T ((hliveT _).2 ⟨hle, le_rfl⟩)) t
  refine h.congr fun r _ => ?_
  by_cases hr : IsLive sIn sFin σ r.toNNReal ω
  · rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) hr,
      Set.indicator_of_mem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T}) ((hliveT _).1 hr)]
  · rw [Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) hr,
      Set.indicator_of_notMem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T}) (mt (hliveT _).2 hr)]

end Live

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The product of two site matrices on the entries, as a bounded bilinear map. -/
@[expose] noncomputable def mulCLM : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Λ → Λ → ℂ) →ₗ[ℝ] (Λ → Λ → ℂ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun A B : Λ → Λ → ℂ => Matrix.of.symm (Matrix.of A * Matrix.of B))
        (fun A A' B => congrArg Matrix.of.symm (Matrix.add_mul (Matrix.of A) (Matrix.of A') (Matrix.of B)))
        (fun c A B => congrArg Matrix.of.symm (Matrix.smul_mul c (Matrix.of A) (Matrix.of B)))
        (fun A B B' => congrArg Matrix.of.symm (Matrix.mul_add (Matrix.of A) (Matrix.of B) (Matrix.of B')))
        (fun c A B => congrArg Matrix.of.symm (Matrix.mul_smul (Matrix.of A) c (Matrix.of B))))

lemma mulCLM_apply (A B : Λ → Λ → ℂ) : mulCLM A B = Matrix.of.symm (Matrix.of A * Matrix.of B) := by
  simp only [mulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rfl

lemma measM_contFactorLeft {α : Type*} [MeasurableSpace α] (S : Matrix Λ Λ ℝ) {δ : α → ℝ} {X : α → Matrix Λ Λ ℂ}
    (hδ : Measurable δ) (hX : MeasM X) : MeasM fun a => contFactorLeft S (δ a) (X a) :=
  MeasM.inv ((measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp hδ) (hX.mul (measM_const _))))

lemma measM_contFactorRight {α : Type*} [MeasurableSpace α] (S : Matrix Λ Λ ℝ) {δ : α → ℝ} {X : α → Matrix Λ Λ ℂ}
    (hδ : Measurable δ) (hX : MeasM X) : MeasM fun a => contFactorRight S (δ a) (X a) :=
  MeasM.inv ((measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp hδ) ((measM_const _).mul hX)))

/-- The drift of `𝒴`, in the form given by Itô's formula, is integrable. -/
lemma intervalIntegrable_contDrift {κ : Type*} [Fintype κ] (Sc : Matrix Λ Λ ℂ) (δ : ℝ → ℂ)
    (R R' X D : ℝ → Matrix Λ Λ ℂ) (N : κ → ℝ → Matrix Λ Λ ℂ) {a b : ℝ} (hδ : ContinuousOn δ (Set.uIcc a b))
    (hR : ContinuousOn (fun r => Matrix.of.symm (R r)) (Set.uIcc a b))
    (hR' : ContinuousOn (fun r => Matrix.of.symm (R' r)) (Set.uIcc a b))
    (hX : ContinuousOn (fun r => Matrix.of.symm (X r)) (Set.uIcc a b))
    (hN : ∀ i, ContinuousOn (fun r => Matrix.of.symm (N i r)) (Set.uIcc a b))
    (hD : IntervalIntegrable (fun r => Matrix.of.symm (D r)) volume a b) :
    IntervalIntegrable (fun r => Matrix.of.symm (R r * D r * R' r - R r * X r * Sc * R r * X r +
      δ r • ∑ i, R r * N i r * Sc * R r * N i r * R' r)) volume a b := by
  have hm : ∀ {F G : ℝ → Matrix Λ Λ ℂ}, ContinuousOn (fun r => Matrix.of.symm (F r)) (Set.uIcc a b) →
      ContinuousOn (fun r => Matrix.of.symm (G r)) (Set.uIcc a b) →
      ContinuousOn (fun r => Matrix.of.symm (F r * G r)) (Set.uIcc a b) := by
    intro F G hF hG
    have h : ContinuousOn (fun r => mulCLM (Matrix.of.symm (F r)) (Matrix.of.symm (G r))) (Set.uIcc a b) :=
      (mulCLM.continuous.comp_continuousOn hF).clm_apply hG
    exact h.congr fun r _ => (mulCLM_apply _ _).symm
  have hS : ContinuousOn (fun _ : ℝ => Matrix.of.symm Sc) (Set.uIcc a b) := continuousOn_const
  have h1 : IntervalIntegrable (fun r => Matrix.of.symm (R r * D r * R' r)) volume a b := by
    have h := intervalIntegrable_bilin (mulCLM (Λ := Λ)).flip hD hR
    refine (intervalIntegrable_bilin mulCLM h hR').congr fun r _ => ?_
    simp only [ContinuousLinearMap.flip_apply, mulCLM_apply]
    rfl
  have h2 := (hm (hm (hm (hm hR hX) hS) hR) hX).intervalIntegrable (μ := volume)
  have h3 : IntervalIntegrable (fun r => δ r • ∑ i, Matrix.of.symm (R r * N i r * Sc * R r * N i r * R' r))
      volume a b :=
    (hδ.smul (continuousOn_finsetSum _ fun i _ =>
      hm (hm (hm (hm (hm hR (hN i)) hS) hR) (hN i)) hR')).intervalIntegrable
  refine ((h1.sub h2).add h3).congr fun r _ => ?_
  have h := map_sum (Matrix.ofLinearEquiv ℝ).symm (fun i => R r * N i r * Sc * R r * N i r * R' r) Finset.univ
  simp only [Matrix.coe_ofLinearEquiv_symm] at h
  simp only [← h]
  rfl

/-- (6.9), from the decomposition of `X`. -/
lemma continued (hFormula : QD.ItoFormula.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (hWc : IsBrownianFamily P ℱ Wc)
    (S : Matrix Λ Λ ℝ) (hswap : ∀ (δ : ℝ) (X : Matrix Λ Λ ℂ), IsUnit (1 - (δ : ℂ) • (X * cplx S)) →
      IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹)
    (hSsum : ∑ r, rootMatrix S r = S) (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime ℱ σ)
    (X X₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (Nι Nι₀ : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ)
    (Ψ : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ) (inX Xdrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ)
    (hXdrift : ∀ s ω, Xdrift s ω = ∑ r : Root Λ, (X s ω * cplx (rootMatrix S r) * X s ω + Ψ r s ω) + inX s ω)
    (hx₀p : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (X₀ t ω)))
    (hNι₀p : ∀ ι, IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (Nι₀ ι t ω)))
    (Nφ : ℝ≥0 → Ω → (Λ → Λ → ℂ))
    (hNφ' : IsItoIntegral P ℱ Wc
      (fun ι s ω => {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (Nι₀ ι s ω')) ω) Nφ)
    (hpath : ∀ᵐ ω ∂P, ∀ t, IsLive sIn sFin σ t ω →
      X₀ t ω = X t ω ∧ (∀ ι, Nι₀ ι t ω = Nι ι t ω) ∧
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm (Xdrift r.toNNReal ω)) volume sIn t ∧
      ContinuousOn (fun r : ℝ => Matrix.of.symm (X r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) ∧
      (∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (Nι ι r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t)) ∧
      Matrix.of.symm (X t ω) = Matrix.of.symm (X sIn ω) + (Nφ t ω - Nφ sIn ω) +
        timeIntegral (fun s => Matrix.of.symm (Xdrift s ω)) sIn t)
    (s' : ℝ≥0)
    (hunit : ∀ᵐ ω ∂P, ∀ t, IsLive sIn sFin σ t ω → IsUnit (1 - ((s' - t : ℝ) : ℂ) • (X t ω * cplx S))) :
    let R : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X s ω)
    let R' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X s ω)
    let Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => continuation S (s' - s) (X s ω)
    let R₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorLeft S (s' - s) (X₀ s ω)
    let R₀' : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω => contFactorRight S (s' - s) (X₀ s ω)
    let Ydrift : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun s ω =>
      ∑ r : Root Λ, R s ω * (Ψ r s ω + ((s' - s : ℝ) : ℂ) •
          ∑ ι : CubeDirection Λ M with ι.root = r, Nι ι s ω * cplx S * R s ω * Nι ι s ω) * R' s ω +
        R s ω * inX s ω * R' s ω
    ∃ NY : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      IsItoIntegral P ℱ Wc
        (fun ι s ω => {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => R₀ s ω' * Nι₀ ι s ω' * R₀' s ω') ω) NY ∧
      ∀ᵐ ω ∂P, ∀ t, IsLive sIn sFin σ t ω →
        IntervalIntegrable (fun s : ℝ => Matrix.of.symm (Ydrift s.toNNReal ω)) volume sIn t ∧
        Y t ω = Y sIn ω + (NY t ω - NY sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm (Ydrift s ω)) sIn t) := by
  intro R R' Y R₀ R₀' Ydrift
  set τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0) with hτdef
  have hτ : IsStoppingTime ℱ τ := hσ.min_const sFin
  set Xd : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun s ω => Matrix.of.symm (Xdrift s ω) with hXd
  set NX₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun ι s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (Nι₀ ι s ω')) ω with hNX₀
  set Yd : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun s ω => Matrix.of.symm (Ydrift s ω) with hYd
  set NY₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun ι s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (R₀ s ω' * Nι₀ ι s ω' * R₀' s ω')) ω with hNY₀
  set x₀ : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun t ω => Matrix.of.symm (X₀ t ω) with hx₀
  have hNY₀p : ∀ ι, IsStronglyProgressive ℱ (NY₀ ι) := by
    intro ι
    refine progressive_indicator_live hσ sIn sFin
      (u := fun s ω => Matrix.of.symm (R₀ s ω * Nι₀ ι s ω * R₀' s ω)) (progressive_of_measurable fun i => ?_)
    let := ℱ i
    have hmeas : ∀ (e : ℝ≥0 → Ω → (Λ → Λ → ℂ)), IsStronglyProgressive ℱ e →
        MeasM fun p : Set.Iic i × Ω => Matrix.of (e p.1 p.2) := fun e he x y =>
      (((measurable_of_progressive he i).eval (a := x)).eval (a := y))
    have hX : MeasM fun p : Set.Iic i × Ω => X₀ p.1 p.2 := hmeas x₀ hx₀p
    have hN : MeasM fun p : Set.Iic i × Ω => Nι₀ ι p.1 p.2 := hmeas _ (hNι₀p ι)
    have hδ : Measurable fun p : Set.Iic i × Ω => (s' : ℝ) - ((p.1 : ℝ≥0) : ℝ) :=
      measurable_const.sub (measurable_time i)
    have h := ((measM_contFactorLeft S hδ hX).mul hN).mul (measM_contFactorRight S hδ hX)
    exact Measurable.of_eval fun x => Measurable.of_eval fun y => h x y
  have hid : ∀ (s : ℝ≥0) ω, IsUnit (1 - (((s' : ℝ) - (s : ℝ) : ℝ) : ℂ) • (X s ω * cplx S)) →
      Ydrift s ω = (R s ω * Xdrift s ω * R' s ω - R s ω * X s ω * cplx S * R s ω * X s ω) +
        (((s' : ℝ) - (s : ℝ) : ℝ) : ℂ) • ∑ ι, R s ω * Nι ι s ω * cplx S * R s ω * Nι ι s ω * R' s ω := by
    intro s ω hU
    have h := contDrift_eq (Λ := Λ) (M := M) (((s' : ℝ) - (s : ℝ) : ℝ) : ℂ) (X s ω) (R s ω) (R' s ω)
      (cplx S) (inX s ω) (fun b => cplx (rootMatrix S b)) (fun b => Ψ b s ω) (fun ι => Nι ι s ω)
      (by
        refine Eq.trans ?_ (congrArg cplx hSsum)
        ext i j
        simp only [cplx, Matrix.sum_apply, Matrix.map_apply, Complex.ofReal_sum])
      ((hswap _ _ hU).2)
    rw [← hXdrift] at h
    exact h
  -- facts on a good path
  have hYpath : ∀ᵐ ω ∂P, ∀ t, IsLive sIn sFin σ t ω →
      (((t : ℝ), x₀ t ω) ∈ contSet S s') ∧ x₀ t ω = Matrix.of.symm (X t ω) ∧
      IntervalIntegrable (fun r : ℝ => Yd r.toNNReal ω) volume sIn t := by
    filter_upwards [hpath, hunit] with ω hp hu t ht
    obtain ⟨hx, -, hXi, hXc, hNc, -⟩ := hp t ht
    refine ⟨?_, congrArg Matrix.of.symm hx, ?_⟩
    · change IsUnit (1 - (((s' : ℝ) - (t : ℝ) : ℝ) : ℂ) • (X₀ t ω * cplx S))
      rw [hx]
      exact hu t ht
    have hU : ∀ r ∈ Set.uIcc (sIn : ℝ) t,
        IsUnit (1 - (((s' : ℝ) - r : ℝ) : ℂ) • (X r.toNNReal ω * cplx S)) := by
      intro r hr
      obtain ⟨hl, hr'⟩ := ht.uIcc hr
      have h := hu _ hl
      rwa [hr'] at h
    have hfac : ∀ (F : ℝ → Matrix Λ Λ ℂ), ContinuousOn F (Set.uIcc (sIn : ℝ) t) → (∀ r ∈ Set.uIcc (sIn : ℝ) t,
        IsUnit (F r)) → ContinuousOn (fun r => Matrix.of.symm (F r)⁻¹) (Set.uIcc (sIn : ℝ) t) := by
      intro F hF hFu r hr
      have hinv : ContinuousAt Inv.inv (F r) := by
        refine continuousAt_matrix_inv _ ?_
        obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det _).1 (hFu r hr)
        rw [← hv]
        exact NormedRing.inverse_continuousAt v
      exact (ContinuousAt.comp_continuousWithinAt (g := Inv.inv) (f := F) hinv (hF r hr) :)
    have hXm : ContinuousOn (fun r : ℝ => X r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := hXc
    have hδ : ContinuousOn (fun r : ℝ => (((s' : ℝ) - r : ℝ) : ℂ)) (Set.uIcc (sIn : ℝ) t) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
    have hmul : ∀ {F G : ℝ → Matrix Λ Λ ℂ}, ContinuousOn F (Set.uIcc (sIn : ℝ) t) →
        ContinuousOn G (Set.uIcc (sIn : ℝ) t) → ContinuousOn (fun r => F r * G r) (Set.uIcc (sIn : ℝ) t) := by
      intro F G hF hG
      exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hF.prodMk hG)
    have hRc : ContinuousOn (fun r : ℝ => Matrix.of.symm (contFactorLeft S ((s' : ℝ) - r) (X r.toNNReal ω)))
        (Set.uIcc (sIn : ℝ) t) :=
      hfac _ (continuousOn_const.sub (hδ.smul (hmul hXm continuousOn_const))) hU
    have hR'c : ContinuousOn (fun r : ℝ => Matrix.of.symm (contFactorRight S ((s' : ℝ) - r) (X r.toNNReal ω)))
        (Set.uIcc (sIn : ℝ) t) :=
      hfac _ (continuousOn_const.sub (hδ.smul (hmul continuousOn_const hXm)))
        fun r hr => (hswap _ _ (hU r hr)).1
    refine (intervalIntegrable_contDrift (cplx S) (fun r : ℝ => (((s' : ℝ) - r : ℝ) : ℂ))
      (fun r => contFactorLeft S ((s' : ℝ) - r) (X r.toNNReal ω))
      (fun r => contFactorRight S ((s' : ℝ) - r) (X r.toNNReal ω)) (fun r => X r.toNNReal ω)
      (fun r => Xdrift r.toNNReal ω) (fun ι r => Nι ι r.toNNReal ω) hδ hRc hR'c hXm hNc hXi).congr fun r hr => ?_
    obtain ⟨hl, hr'⟩ := ht.uIcc (Set.uIoc_subset_uIcc hr)
    have h := congrArg (Matrix.ofLinearEquiv ℝ).symm
      (hid r.toNNReal ω (by rw [hr']; exact hU r (Set.uIoc_subset_uIcc hr)))
    simp only [R, R', hr'] at h
    exact h.symm
  -- Itô's formula for the continuation
  have hDY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ =>
      ((1 : ℝ), {ω' | IsLive sIn sFin σ r.toNNReal ω'}.indicator (fun ω' => Xd r.toNNReal ω') ω)) volume sIn t := by
    filter_upwards [hpath] with ω hp t
    have h := intervalIntegrable_indicator_isLive Xd ω (fun t ht => (hp t ht).2.2.1) t
    exact ⟨intervalIntegrable_const.1.prodMk h.1, intervalIntegrable_const.2.prodMk h.2⟩
  have hNY : IsItoIntegral P ℱ Wc (fun ι s ω => ((0 : ℝ), NX₀ ι s ω)) (fun t ω => ((0 : ℝ), Nφ t ω)) :=
    QD.Lib.Ito.isItoIntegral_linearMap hNφ' (LinearMap.inr ℝ ℝ (Λ → Λ → ℂ))
  have hdecY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      (((t : ℝ), x₀ t ω) : ℝ × (Λ → Λ → ℂ)) = ((sIn : ℝ), x₀ sIn ω) + (((0 : ℝ), Nφ t ω) - ((0 : ℝ), Nφ sIn ω)) +
        timeIntegral (fun s => ((1 : ℝ), {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Xd s ω') ω)) sIn t ∧
      (((t : ℝ), x₀ t ω) : ℝ × (Λ → Λ → ℂ)) ∈ contSet S s' := by
    filter_upwards [hpath, hYpath] with ω hp hy t ht1 ht2
    have ht : IsLive sIn sFin σ t ω := isLive_of_stopped ht1 ht2
    refine ⟨?_, (hy t ht).1⟩
    have hI : timeIntegral (fun s => ((1 : ℝ), {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Xd s ω') ω)) sIn t =
        ((t : ℝ) - sIn, timeIntegral (fun s => Xd s ω) sIn t) := by
      have hc : timeIntegral (fun s => ((1 : ℝ), {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Xd s ω') ω)) sIn t =
          ∫ r in (sIn : ℝ)..t, ((1 : ℝ), Xd r.toNNReal ω) :=
        intervalIntegral.integral_congr fun r hr => Prod.ext rfl
          (Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) (ht.uIcc hr).1 _)
      have hXi := (hp t ht).2.2.1
      have hpr : IntervalIntegrable (fun r : ℝ => ((1 : ℝ), Xd r.toNNReal ω)) volume sIn t :=
        ⟨intervalIntegrable_const.1.prodMk hXi.1, intervalIntegrable_const.2.prodMk hXi.2⟩
      rw [hc]
      refine Prod.ext ?_ ?_
      · refine ((ContinuousLinearMap.fst ℝ ℝ (Λ → Λ → ℂ)).intervalIntegral_comp_comm hpr).symm.trans ?_
        simp
      · exact ((ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ)).intervalIntegral_comp_comm hpr).symm
    rw [hI]
    refine Prod.ext ?_ ?_
    · change (t : ℝ) = sIn + (0 - 0) + ((t : ℝ) - sIn)
      ring
    · change x₀ t ω = x₀ sIn ω + (Nφ t ω - Nφ sIn ω) + timeIntegral (fun s => Xd s ω) sIn t
      rw [(hy t ht).2.1, (hy sIn ht.start).2.1]
      exact (hp t ht).2.2.2.2.2
  obtain ⟨NY, hNYi, hformY⟩ := hFormula Ω mΩ P ℱ _ Wc hWc (ℝ × (Λ → Λ → ℂ)) (Λ → Λ → ℂ) (contSet S s')
    (contMap S s') (isOpen_contSet S s') (contDiffOn_contMap S s') sIn τ hτ
    (fun t ω => ((t : ℝ), x₀ t ω)) (fun ι s ω => ((0 : ℝ), NX₀ ι s ω)) (fun t ω => ((0 : ℝ), Nφ t ω))
    (fun s ω => ((1 : ℝ), {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Xd s ω') ω))
    (fun i => ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hx₀p i))
    hNY hDY hdecY
  have hNX : ∀ ω (s : ℝ≥0) ι, IsLive sIn sFin σ s ω → NX₀ ι s ω = Matrix.of.symm (Nι₀ ι s ω) := fun ω s ι hs =>
    Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs _
  have hNY' : IsItoIntegral P ℱ Wc NY₀ NY := by
    refine QD.Lib.ItoTools.isItoIntegral_congr hNYi (fun ℓ ι t =>
      (LinearMap.continuous_of_finiteDimensional ℓ).comp_stronglyMeasurable (hNY₀p ι t)) ?_
    filter_upwards [hYpath] with ω hy ι s
    rw [setOf_stopped]
    by_cases hs : IsLive sIn sFin σ s ω
    · rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, fderiv_contMap S s' hswap _ (hy s hs).1, hNX ω s ι hs]
      simp only [hNY₀]
      rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Complex.ofReal_zero, zero_smul, sub_zero]
      rfl
    · simp only [hNY₀]
      rw [Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs]
  refine ⟨fun t ω => Matrix.of (NY t ω), ?_, ?_⟩
  · have h := QD.Lib.Ito.isItoIntegral_linearMap hNY' (Matrix.ofLinearEquiv ℝ).toLinearMap
    have e : (fun ι (s : ℝ≥0) ω => (Matrix.ofLinearEquiv ℝ).toLinearMap (NY₀ ι s ω)) =
        fun ι s ω => {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => R₀ s ω' * Nι₀ ι s ω' * R₀' s ω') ω := by
      funext ι s ω
      by_cases hs : IsLive sIn sFin σ s ω
      · simp only [hNY₀]
        rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs]
        rfl
      · simp only [hNY₀]
        rw [Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs,
          map_zero]
    rw [e] at h
    exact h
  · filter_upwards [hpath, hYpath, hformY] with ω hp hy hf t ht
    refine ⟨(hy t ht).2.2, ?_⟩
    have h0 : NY sIn ω = 0 := by
      have h := hf sIn le_rfl ht.start.stopped.2
      simp only [timeIntegral, intervalIntegral.integral_same, add_zero] at h
      exact left_eq_add.1 h
    have h := hf t ht.1 ht.stopped.2
    have hY : ∀ s, IsLive sIn sFin σ s ω → contMap S s' ((s : ℝ), x₀ s ω) = Matrix.of.symm (Y s ω) := by
      intro s hs
      rw [(hy s hs).2.1]
      rfl
    rw [hY t ht, hY sIn (ht.start)] at h
    refine congrArg Matrix.of (a₂ := Matrix.of.symm (Y sIn ω) + (NY t ω - NY sIn ω) +
      timeIntegral (fun s => Yd s ω) sIn t) ?_
    rw [h0, sub_zero]
    refine h.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    obtain ⟨hl, hr'⟩ := ht.uIcc hr
    have hmem := (hy _ hl).1
    obtain ⟨hx, hn, -⟩ := hp _ hl
    have hx0 : x₀ r.toNNReal ω = Matrix.of.symm (X r.toNNReal ω) := congrArg Matrix.of.symm hx
    rw [hx0] at hmem
    have hU : IsUnit (1 - (((s' : ℝ) - (r.toNNReal : ℝ) : ℝ) : ℂ) • (X r.toNNReal ω * cplx S)) := hmem
    have hN : ∀ i, NX₀ i r.toNNReal ω = Matrix.of.symm (Nι i r.toNNReal ω) := fun i =>
      (hNX ω _ i hl).trans (congrArg Matrix.of.symm (hn i))
    have h1 := fderiv_contMap S (s' : ℝ) hswap _ hmem 1 (Matrix.of.symm (Xdrift r.toNNReal ω))
    have h2 := fun i => fderiv_fderiv_contMap S (s' : ℝ) hswap _ hmem (Matrix.of.symm (Nι i r.toNNReal ω))
    have hXdr : Xd r.toNNReal ω = Matrix.of.symm (Xdrift r.toNNReal ω) := rfl
    dsimp only at h1 h2 ⊢
    rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) hl, hx0, hXdr, h1]
    simp only [hN, h2]
    simp only [Equiv.apply_symm_apply, Complex.ofReal_one, one_smul]
    have h := congrArg (Matrix.ofLinearEquiv ℝ).symm (hid r.toNNReal ω hU)
    have hs := map_sum (Matrix.ofLinearEquiv ℝ).symm (fun i =>
      (((s' : ℝ) - (r.toNNReal : ℝ) : ℝ) : ℂ) • (R r.toNNReal ω * Nι i r.toNNReal ω * cplx S * R r.toNNReal ω *
        Nι i r.toNNReal ω * R' r.toNNReal ω)) Finset.univ
    rw [Finset.smul_sum] at h
    simp only [map_add (Matrix.ofLinearEquiv ℝ).symm, hs, Matrix.coe_ofLinearEquiv_symm] at h
    refine Eq.trans ?_ h.symm
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2δ : (((2 * ((s' : ℝ) - (r.toNNReal : ℝ))) : ℝ) : ℂ) =
        (((s' : ℝ) - (r.toNNReal : ℝ) : ℝ) : ℂ) + (((s' : ℝ) - (r.toNNReal : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2δ, add_smul]
    funext x y
    simp only [Pi.smul_apply, Matrix.of_symm_apply, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, smul_eq_mul, R, R']
    push_cast
    ring

end QD.M2Continuation
