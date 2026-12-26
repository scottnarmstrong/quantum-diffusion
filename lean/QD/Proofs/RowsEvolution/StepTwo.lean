module

public import QD.Proofs.RowsEvolution.Calc
public import QD.Statements.Background.ItoFormula
public import QD.Lib.Ito
public import QD.Lib.ItoTools
public import QD.Lib.PairIncrement

/-!
# The equation of the row from the joint equation of the two resolvents

Given the two resolvents `G₁, G₂` (progressive) as one Itô process, `dG = ∑_ι G'_ι dW_ι + 𝒲 ds` at the live times, Itô's
formula for the polynomial `rowMap` of `(G₁, G₂, ψ₂, ψ₁)` (the inputs `ψ` are known at `s_in`) gives (18.8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The embedding `(A₁, A₂) ↦ (A₁, A₂, 0, 0)` of the pair of resolvents into the state of the row. -/
def pairIncl : (Ent Λ M × Ent Λ M) →ₗ[ℝ] RowState Λ M where
  toFun p := (p.1, p.2, 0, 0)
  map_add' a b := by simp
  map_smul' c a := by simp

lemma pairIncl_apply (p : Ent Λ M × Ent Λ M) : pairIncl p = (p.1, p.2, 0, 0) := rfl

/-- The live times of one path form the interval `[s_in, T]`. -/
lemma exists_live_end {sFin : ℝ≥0} (σ : WithTop ℝ≥0) :
    ∃ T : ℝ≥0, ∀ s : ℝ≥0, (s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ) ↔ s ≤ T := by
  have hne : min σ (sFin : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hne
  refine ⟨T, fun s => ?_⟩
  have e : s ≤ T ↔ (s : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.symm
  rw [e, hT, le_min_iff, WithTop.coe_le_coe]
  tauto

/-- **The equation of the row** from the joint Itô decomposition of the two resolvents. -/
theorem step_two (hIto : QD.ItoFormula.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ} (hWc : IsBrownianFamily P ℱ Wc)
    (S : Matrix Λ Λ ℝ) {sIn sFin : ℝ≥0} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (up₁ up₂ : Bool)
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG₁ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (G₁ t ω)))
    (hG₂ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (G₂ t ω)))
    {ψ₂ ψ₁ : Ω → Λ × Fin M → ℂ} (hψ₂ : Measurable[ℱ sIn] ψ₂) (hψ₁ : Measurable[ℱ sIn] ψ₁)
    {N : ℝ≥0 → Ω → Ent Λ M × Ent Λ M}
    (hN : IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
      (fun ω' => (Matrix.of.symm (resolventNoise S s (G₁ s ω') ι), Matrix.of.symm (resolventNoise S s (G₂ s ω') ι))) ω) N)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
      ContinuousOn (fun r : ℝ => (Matrix.of.symm (G₁ r.toNNReal ω), Matrix.of.symm (G₂ r.toNNReal ω)))
        (Set.uIcc (sIn : ℝ) t) ∧
      (∀ ι, ContinuousOn (fun r : ℝ => (Matrix.of.symm (resolventNoise S r.toNNReal (G₁ r.toNNReal ω) ι),
        Matrix.of.symm (resolventNoise S r.toNNReal (G₂ r.toNNReal ω) ι))) (Set.uIcc (sIn : ℝ) t)) ∧
      IntervalIntegrable (fun r : ℝ => (Matrix.of.symm (resolventDrift S r.toNNReal (G₁ r.toNNReal ω)),
        Matrix.of.symm (resolventDrift S r.toNNReal (G₂ r.toNNReal ω)))) volume sIn t ∧
      (Matrix.of.symm (G₁ t ω), Matrix.of.symm (G₂ t ω)) = (Matrix.of.symm (G₁ sIn ω), Matrix.of.symm (G₂ sIn ω)) +
        (N t ω - N sIn ω) + timeIntegral (fun s => (Matrix.of.symm (resolventDrift S s (G₁ s ω)),
          Matrix.of.symm (resolventDrift S s (G₂ s ω)))) sIn t) :
    ∃ Nr : ℝ≥0 → Ω → Λ → ℂ,
      IsItoIntegral P ℱ Wc (fun ι t ω => {ω' | sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => rowNoise S t (M13.signedRes up₂ (G₂ t ω')) (M13.signedRes up₁ (G₁ t ω')) (ψ₂ ω') (ψ₁ ω') ι) ω) Nr ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
        IntervalIntegrable (fun s : ℝ =>
          (rowVector (M13.signedRes up₂ (G₂ s.toNNReal ω)) (M13.signedRes up₁ (G₁ s.toNNReal ω)) (ψ₂ ω) (ψ₁ ω) ᵥ*
            cplx S ᵥ* twoRes (M13.signedRes up₂ (G₂ s.toNNReal ω)) (M13.signedRes up₁ (G₁ s.toNNReal ω))) +
          rowDrift S s.toNNReal (M13.signedRes up₂ (G₂ s.toNNReal ω)) (M13.signedRes up₁ (G₁ s.toNNReal ω))
            (ψ₂ ω) (ψ₁ ω)) volume sIn t ∧
        rowVector (M13.signedRes up₂ (G₂ t ω)) (M13.signedRes up₁ (G₁ t ω)) (ψ₂ ω) (ψ₁ ω) =
          rowVector (M13.signedRes up₂ (G₂ sIn ω)) (M13.signedRes up₁ (G₁ sIn ω)) (ψ₂ ω) (ψ₁ ω) +
            (Nr t ω - Nr sIn ω) + timeIntegral (fun s =>
              (rowVector (M13.signedRes up₂ (G₂ s ω)) (M13.signedRes up₁ (G₁ s ω)) (ψ₂ ω) (ψ₁ ω) ᵥ*
                cplx S ᵥ* twoRes (M13.signedRes up₂ (G₂ s ω)) (M13.signedRes up₁ (G₁ s ω))) +
              rowDrift S s (M13.signedRes up₂ (G₂ s ω)) (M13.signedRes up₁ (G₁ s ω)) (ψ₂ ω) (ψ₁ ω)) sIn t := by
  classical
  set live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω with hlivedef
  set τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0) with hτ
  have hτst : IsStoppingTime ℱ τ := hσ.min_const sFin
  have hτle : ∀ (t : ℝ≥0) ω, (sIn ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω) ↔ live t ω := by
    intro t ω
    simp only [hτ, le_min_iff, WithTop.coe_le_coe, live]
    tauto
  set L := LinearMap.toContinuousLinearMap (pairIncl (Λ := Λ) (M := M)) with hL
  have hLa : ∀ p, L p = (p.1, p.2, 0, 0) := fun p => rfl
  -- the state of the row
  set X : ℝ≥0 → Ω → RowState Λ M := fun t ω =>
    if sIn ≤ t then (Matrix.of.symm (G₁ t ω), Matrix.of.symm (G₂ t ω), ψ₂ ω, ψ₁ ω) else 0 with hX
  have hXprog : IsStronglyProgressive ℱ X := by
    intro T
    rcases le_or_gt sIn T with hT | hT
    swap
    · have : (fun p : Set.Iic T × Ω => X p.1 p.2) = fun _ => 0 := by
        funext p
        exact ite_eq_right (not_le.2 (lt_of_le_of_lt p.1.2 hT))
      rw [this]
      exact stronglyMeasurable_const
    have h1 := hG₁ T
    have h2 := hG₂ T
    have h3 : @StronglyMeasurable Ω _ _ (ℱ T) ψ₂ := by
      let : MeasurableSpace Ω := ℱ T
      exact Measurable.stronglyMeasurable (hψ₂.mono (ℱ.mono hT) le_rfl)
    have h4 : @StronglyMeasurable Ω _ _ (ℱ T) ψ₁ := by
      let : MeasurableSpace Ω := ℱ T
      exact Measurable.stronglyMeasurable (hψ₁.mono (ℱ.mono hT) le_rfl)
    let : MeasurableSpace Ω := ℱ T
    refine StronglyMeasurable.ite ?_ (h1.prodMk (h2.prodMk ((h3.comp_measurable measurable_snd).prodMk
      (h4.comp_measurable measurable_snd)))) stronglyMeasurable_const
    exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  have hXl : ∀ t ω, live t ω → X t ω = (Matrix.of.symm (G₁ t ω), Matrix.of.symm (G₂ t ω), ψ₂ ω, ψ₁ ω) :=
    fun t ω h => by simp only [hX, h.1, ite_true]
  -- its noise and drift
  have hN' := QD.Lib.Ito.isItoIntegral_linearMap hN (pairIncl (Λ := Λ) (M := M))
  set σ' : CubeDirection Λ M → ℝ≥0 → Ω → RowState Λ M := fun ι s ω => pairIncl ({ω' | live s ω'}.indicator
    (fun ω' => (Matrix.of.symm (resolventNoise S s (G₁ s ω') ι), Matrix.of.symm (resolventNoise S s (G₂ s ω') ι))) ω)
    with hσ'
  set Rd : ℝ≥0 → Ω → Ent Λ M × Ent Λ M := fun s ω =>
    (Matrix.of.symm (resolventDrift S s (G₁ s ω)), Matrix.of.symm (resolventDrift S s (G₂ s ω))) with hRd
  set D : ℝ≥0 → Ω → RowState Λ M := fun s ω => {ω' | live s ω'}.indicator (fun ω' => L (Rd s ω')) ω with hD
  have hlives : ∀ ω (t : ℝ≥0), live t ω → ∀ s ∈ Set.uIcc (sIn : ℝ) t, live s.toNNReal ω ∧ (s.toNNReal : ℝ) = s := by
    intro ω t ht s hs
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hs
    have h0 : 0 ≤ s := sIn.coe_nonneg.trans hs.1
    have h1 : sIn ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le h0).2 hs.1
    have h2 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact ⟨⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩, Real.coe_toNNReal s h0⟩
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume sIn t := by
    filter_upwards [hdec] with ω h t
    obtain ⟨T, hT⟩ := exists_live_end (sFin := sFin) (σ ω)
    have hlT : ∀ s : ℝ≥0, live s ω ↔ sIn ≤ s ∧ s ≤ T := fun s => by
      rw [← hT s]
    have hi := QD.Lib.PairIncrement.intervalIntegrable_live sIn T (fun r : ℝ => L (Rd r.toNNReal ω)) (fun hsT => by
      have hTl : live T ω := (hlT T).2 ⟨hsT, le_rfl⟩
      have hR := (h T hTl.1 hTl.2.1 hTl.2.2).2.2.1
      exact ⟨L.integrable_comp hR.1, L.integrable_comp hR.2⟩) t
    refine hi.congr fun r _ => ?_
    by_cases hr : live r.toNNReal ω
    · rw [Set.indicator_of_mem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T})
        (f := fun r : ℝ => L (Rd r.toNNReal ω)) ((hlT _).1 hr), hD]
      exact (Set.indicator_of_mem (s := {ω' | live r.toNNReal ω'}) hr (fun ω' => L (Rd r.toNNReal ω'))).symm
    · rw [Set.indicator_of_notMem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T})
        (f := fun r : ℝ => L (Rd r.toNNReal ω)) (mt (hlT _).2 hr), hD]
      exact (Set.indicator_of_notMem (s := {ω' | live r.toNNReal ω'}) hr (fun ω' => L (Rd r.toNNReal ω'))).symm
  have hdecX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X sIn ω + (pairIncl (N t ω) - pairIncl (N sIn ω)) + timeIntegral (fun s => D s ω) sIn t ∧
        X t ω ∈ Set.univ := by
    filter_upwards [hdec] with ω h t h1 h2
    have ht : live t ω := (hτle t ω).1 ⟨h1, h2⟩
    have hsIn : live sIn ω := ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
    obtain ⟨-, -, hRi, he⟩ := h t ht.1 ht.2.1 ht.2.2
    have hI : timeIntegral (fun s => D s ω) sIn t = L (timeIntegral (fun s => Rd s ω) sIn t) := by
      rw [timeIntegral, timeIntegral, ← L.intervalIntegral_comp_comm hRi]
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hD, Set.indicator_of_mem (s := {ω' | live r.toNNReal ω'}) (hlives ω t ht r hr).1]
      rfl
    refine ⟨?_, Set.mem_univ _⟩
    rw [hXl t ω ht, hXl sIn ω hsIn, hI, hLa, pairIncl_apply, pairIncl_apply]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at he ⊢
    exact ⟨he.1, he.2, by simp, by simp⟩
  obtain ⟨Nφ, hNφ, hφform⟩ := hIto Ω mΩ P ℱ (CubeDirection Λ M) Wc hWc (RowState Λ M) (Λ → ℂ) Set.univ
    (rowMap up₁ up₂) isOpen_univ (contDiff_rowMap up₁ up₂).contDiffOn sIn τ hτst X σ' (fun t ω => pairIncl (N t ω)) D
    hXprog hN' hDint hdecX
  have hset : ∀ s : ℝ≥0, {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} = {ω' | live s ω'} := fun s =>
    Set.ext fun ω => hτle s ω
  have hσl : ∀ ι s ω, live s ω → σ' ι s ω = (Matrix.of.symm (resolventNoise S s (G₁ s ω) ι),
      Matrix.of.symm (resolventNoise S s (G₂ s ω) ι), 0, 0) := by
    intro ι s ω hs
    simp only [hσ', Set.indicator_of_mem (s := {ω' | live s ω'}) hs, pairIncl_apply]
  have hDl : ∀ s ω, live s ω → D s ω = ((Rd s ω).1, (Rd s ω).2, 0, 0) := by
    intro s ω hs
    simp only [hD, Set.indicator_of_mem (s := {ω' | live s ω'}) hs, hLa]
  refine ⟨Nφ, ?_, ?_⟩
  · have e : (fun ι s ω => {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => fderiv ℝ (rowMap up₁ up₂) (X s ω') (σ' ι s ω')) ω) = fun ι t ω => {ω' | live t ω'}.indicator
        (fun ω' => rowNoise S t (M13.signedRes up₂ (G₂ t ω')) (M13.signedRes up₁ (G₁ t ω')) (ψ₂ ω') (ψ₁ ω') ι) ω := by
      funext ι s ω
      rw [hset s]
      by_cases hs : live s ω
      · simp only [Set.indicator_of_mem (s := {ω' | live s ω'}) hs]
        rw [hXl s ω hs, hσl ι s ω hs, fderiv_rowMap, rowLin_noise]
      · simp only [Set.indicator_of_notMem (s := {ω' | live s ω'}) hs]
    rw [← e]
    exact hNφ
  filter_upwards [hdec, hφform, hDint] with ω h hφf hDi t ht
  have hsIn : live sIn ω := ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
  have htτ := ((hτle t ω).2 ht).2
  have hsτ := ((hτle sIn ω).2 hsIn).2
  obtain ⟨hc, hnc, -, -⟩ := h t ht.1 ht.2.1 ht.2.2
  have hpt : ∀ r ∈ Set.uIcc (sIn : ℝ) t,
      fderiv ℝ (rowMap up₁ up₂) (X r.toNNReal ω) (D r.toNNReal ω) + (1 / 2 : ℝ) • ∑ ι,
        fderiv ℝ (fderiv ℝ (rowMap up₁ up₂)) (X r.toNNReal ω) (σ' ι r.toNNReal ω) (σ' ι r.toNNReal ω) =
      (rowVector (M13.signedRes up₂ (G₂ r.toNNReal ω)) (M13.signedRes up₁ (G₁ r.toNNReal ω)) (ψ₂ ω) (ψ₁ ω) ᵥ*
          cplx S ᵥ* twoRes (M13.signedRes up₂ (G₂ r.toNNReal ω)) (M13.signedRes up₁ (G₁ r.toNNReal ω))) +
        rowDrift S r.toNNReal (M13.signedRes up₂ (G₂ r.toNNReal ω)) (M13.signedRes up₁ (G₁ r.toNNReal ω))
          (ψ₂ ω) (ψ₁ ω) := by
    intro r hr
    have hl := (hlives ω t ht r hr).1
    rw [hXl _ ω hl, hDl _ ω hl]
    simp only [hσl _ _ ω hl, hRd, fderiv_rowMap, fderiv_fderiv_rowMap]
    exact rowLin_drift S up₁ up₂ _ _ _ _ _
  have hXc : ContinuousOn (fun r : ℝ => X r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := by
    have h0 : ContinuousOn (fun r : ℝ => ((Matrix.of.symm (G₁ r.toNNReal ω), Matrix.of.symm (G₂ r.toNNReal ω)),
        ψ₂ ω, ψ₁ ω)) (Set.uIcc (sIn : ℝ) t) := hc.prodMk continuousOn_const
    refine (((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
      continuous_snd)).comp_continuousOn h0).congr fun r hr => ?_
    exact hXl _ ω (hlives ω t ht r hr).1
  have hσc : ∀ ι, ContinuousOn (fun r : ℝ => σ' ι r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := fun ι =>
    (L.continuous.comp_continuousOn (hnc ι)).congr fun r hr => hσl ι _ ω (hlives ω t ht r hr).1
  have hcd := contDiff_rowMap (Λ := Λ) (M := M) up₁ up₂
  have h1c : Continuous (fderiv ℝ (rowMap (Λ := Λ) (M := M) up₁ up₂)) := hcd.continuous_fderiv (by norm_num)
  have h2c : Continuous (fderiv ℝ (fderiv ℝ (rowMap (Λ := Λ) (M := M) up₁ up₂))) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hint2 : IntervalIntegrable (fun r : ℝ => fderiv ℝ (rowMap up₁ up₂) (X r.toNNReal ω) (D r.toNNReal ω) +
      (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ (rowMap up₁ up₂)) (X r.toNNReal ω) (σ' ι r.toNNReal ω)
        (σ' ι r.toNNReal ω)) volume sIn t :=
    (QD.Lib.ItoTools.intervalIntegrable_clm_apply (h1c.comp_continuousOn hXc) (hDi t)).add (by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.const_smul ?_ (1 / 2 : ℝ))
      exact continuousOn_finsetSum _ fun ι _ => ((h2c.comp_continuousOn hXc).clm_apply (hσc ι)).clm_apply (hσc ι))
  have hN0 : Nφ sIn ω = 0 := by
    have h' := hφf sIn le_rfl hsτ
    rw [timeIntegral, intervalIntegral.integral_same, add_zero] at h'
    exact left_eq_add.1 h'
  refine ⟨hint2.congr fun r hr => hpt r (Set.uIoc_subset_uIcc hr), ?_⟩
  have e1 := congrArg (rowMap up₁ up₂) (hXl t ω ht)
  have e0 := congrArg (rowMap up₁ up₂) (hXl sIn ω hsIn)
  change rowMap up₁ up₂ (Matrix.of.symm (G₁ t ω), Matrix.of.symm (G₂ t ω), ψ₂ ω, ψ₁ ω) =
    rowMap up₁ up₂ (Matrix.of.symm (G₁ sIn ω), Matrix.of.symm (G₂ sIn ω), ψ₂ ω, ψ₁ ω) + _ + _
  rw [← e1, ← e0, hN0, sub_zero, hφf t ht.1 htτ]
  congr 1
  exact intervalIntegral.integral_congr fun r hr => hpt r hr

end QD.RowsEvolution
