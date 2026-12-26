module

public import QD.Proofs.RowsEvolution.StepTwo
public import QD.Proofs.RowsEvolution.Pair
public import QD.Statements.M13.RowsEvolution
public import QD.Lib.TraceIto
public import QD.Lib.PersistShared

/-!
# Clause (1) of Lemma 18.5: the equation of the row (18.8)

For each parameter, the upper solutions lie on one `C²` solution `φ_i` of the trace equation, with resolvent `Ψ_i`
(`QD.Lib.TraceIto.exists_upper_solution`, for every `Im z_i > 0`). Itô's formula for the pair `(Ψ₁, Ψ₂)` of the state
`(t, H_t)` (`QD.Lib.TraceIto.ito_state`) gives the two resolvents as one Itô process, with the drifts `𝒲` (`drifts_eq`,
the covariance identity) and the noise coefficients `G'_ι`; `step_two` gives the row.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix NNReal Topology
open QD.Lib.TraceCalculus

namespace QD.RowsEvolution

/-- **Clause (1) of `QD.RowsEvolution.Stmt`**: the equation of the row. -/
theorem equation (hIto : QD.ItoFormula.Stmt) :
    (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 1 ≤ M → ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 < z₁.im → 0 < z₂.im →
      ∀ up₁ up₂ : Bool,
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0), sIn ≤ sFin → (sFin : ℝ) ≤ 1 → IsStoppingTime ℱ σ →
      ∀ (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) (ψ₂ ψ₁ : Ω → Λ × Fin M → ℂ), Measurable[ℱ sIn] ψ₂ → Measurable[ℱ sIn] ψ₁ →
        let S := walkMatrix c Λ
        let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
        let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM S W t ω
        let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω
        (∀ᵐ ω ∂P, ∀ t, live t ω →
          IsUpperSolution (H t ω) S t z₁ (g₁ t ω) ∧ IsUpperSolution (H t ω) S t z₂ (g₂ t ω) ∧
          IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
            (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) * cplx S)) ∧
          IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z₂ (g₂ t ω))
            (shiftedResolvent (H t ω) S t z₂ (g₂ t ω)) * cplx S))) →
        ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁' g₂' : ℝ≥0 → Ω → Λ → ℂ),
          IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧
          IsStronglyProgressive ℱ g₁' ∧ IsStronglyProgressive ℱ g₂' ∧
          (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ g₁' t ω = g₁ t ω ∧ g₂' t ω = g₂ t ω) ∧
        let G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
          M13.signedRes up₁ (shiftedResolvent (H₀ t ω) S t z₁ (g₁' t ω))
        let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
          M13.signedRes up₂ (shiftedResolvent (H₀ t ω) S t z₂ (g₂' t ω))
        let Y : ℝ≥0 → Ω → Λ → ℂ := fun t ω => rowVector (G₂ t ω) (G₁ t ω) (ψ₂ ω) (ψ₁ ω)
        let drift : ℝ≥0 → Ω → Λ → ℂ := fun t ω =>
          (Y t ω ᵥ* cplx S ᵥ* twoRes (G₂ t ω) (G₁ t ω)) + rowDrift S t (G₂ t ω) (G₁ t ω) (ψ₂ ω) (ψ₁ ω)
        ∃ N : ℝ≥0 → Ω → Λ → ℂ,
          IsItoIntegral P ℱ Wc
            (fun ι t ω => {ω' | live t ω'}.indicator (fun ω' => rowNoise S t (G₂ t ω') (G₁ t ω') (ψ₂ ω') (ψ₁ ω') ι) ω) N ∧
          ∀ᵐ ω ∂P, ∀ t, live t ω →
            IntervalIntegrable (fun s : ℝ => drift s.toNNReal ω) volume sIn t ∧
            Y t ω = Y sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => drift s ω) sIn t)
    := by
  intro cstar hc0 _ a b _ _ _ n Λ _ c hc hdeg M hM z₁ z₂ _ _ hz₁ hz₂ up₁ up₂ Ω mΩ P ℱ W hW sIn sFin σ _ hsFin hσ
    g₁ g₂ ψ₂ ψ₁ hψ₂ hψ₁ S Wc H live hbr
  classical
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hM0 : 0 < M := hM
  obtain ⟨U₁, φ₁, Ψ₁, hU₁, hφ₁, hΨ₁, hF₁, hK₁⟩ :=
    QD.Lib.TraceIto.exists_upper_solution (Λ := Λ) z₁ hM0 hcf hdeg hz₁
  obtain ⟨U₂, φ₂, Ψ₂, hU₂, hφ₂, hΨ₂, hF₂, hK₂⟩ :=
    QD.Lib.TraceIto.exists_upper_solution (Λ := Λ) z₂ hM0 hcf hdeg hz₂
  have hHh : ∀ t ω, (H t ω).IsHermitian := fun t ω => by
    change (∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω : ℝ) : ℂ) • direction S ι).IsHermitian
    refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h1 h2 => h1.add h2) Matrix.isHermitian_zero fun ι _ => ?_
    exact Matrix.IsHermitian.smul (QD.Lib.Direction.isHermitian_direction S ι) (Complex.conj_ofReal _)
  have hmeas : Measurable[ℱ sIn] (H sIn) := by
    have hw : ∀ ι : CubeDirection Λ M, Measurable[ℱ sIn] (W ι.toLattice sIn) := fun ι => hW.2.2.2.1 _ sIn
    let : MeasurableSpace Ω := ℱ sIn
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    change Measurable fun ω => (∑ ι : CubeDirection Λ M, ((W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι) i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun ι _ => (Complex.measurable_ofReal.comp (hw ι)).mul_const _
  have hprog : IsStronglyProgressive ℱ (fun t ω =>
      Matrix.of.symm ((fun _ _ => 0 : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) t ω)) :=
    isStronglyProgressive_const ℱ (0 : Λ × Fin M → Λ × Fin M → ℂ)
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Matrix.of.symm
      ((fun _ _ => 0 : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) s.toNNReal ω)) volume sIn t :=
    ae_of_all _ fun _ _ => intervalIntegrable_const
  have hrel : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin →
      H t ω = H sIn ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm
          ((fun _ _ => 0 : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) s ω)) sIn t) := by
    refine ae_of_all _ fun ω t _ _ => ?_
    have h0 : timeIntegral (fun s => Matrix.of.symm
        ((fun _ _ => 0 : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) s ω)) sIn t = 0 := by
      simp [timeIntegral]
    rw [h0]
    change ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω : ℝ) : ℂ) • direction S ι =
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι +
        ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι + Matrix.of 0
    rw [show Matrix.of (0 : Λ × Fin M → Λ × Fin M → ℂ) = 0 from rfl, add_zero, ← Finset.sum_add_distrib]
    simp only [Complex.ofReal_sub, sub_smul, add_sub_cancel]
  have hst : ∀ t ω, live t ω → 0 ≤ ((t : ℝ)) ∧ (t : ℝ) ≤ 1 := fun t ω ht =>
    ⟨t.coe_nonneg, (NNReal.coe_le_coe.2 ht.2.1).trans hsFin⟩
  have hmem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
      (((t : ℝ), Matrix.of.symm (H t ω)) : State Λ M) ∈ U₁ ∩ U₂ ∧
        φ₁ ((t : ℝ), Matrix.of.symm (H t ω)) = g₁ t ω ∧ φ₂ ((t : ℝ), Matrix.of.symm (H t ω)) = g₂ t ω := by
    filter_upwards [hbr] with ω hb t h1 h2 h3
    obtain ⟨u₁, u₂, i₁, i₂⟩ := hb t ⟨h1, h2, h3⟩
    have k₁ := hK₁ ((t : ℝ), Matrix.of.symm (H t ω)) (hst t ω ⟨h1, h2, h3⟩).1 (hst t ω ⟨h1, h2, h3⟩).2 (hHh t ω) _ u₁ i₁
    have k₂ := hK₂ ((t : ℝ), Matrix.of.symm (H t ω)) (hst t ω ⟨h1, h2, h3⟩).1 (hst t ω ⟨h1, h2, h3⟩).2 (hHh t ω) _ u₂ i₂
    exact ⟨⟨k₁.1, k₂.1⟩, k₁.2, k₂.2⟩
  obtain ⟨H₀, hH₀prog, hH₀eq, N, hN, hdec⟩ := QD.Lib.TraceIto.ito_state S hIto hW hσ (H := H)
    (Hdr := fun _ _ => 0) hmeas hprog hint hrel (U := U₁ ∩ U₂) (φ := fun x => (Ψ₁ x, Ψ₂ x)) (hU₁.inter hU₂)
    ((hΨ₁.mono Set.inter_subset_left).prodMk (hΨ₂.mono Set.inter_subset_right))
    (by filter_upwards [hmem] with ω h t h1 h2 h3 using (h t h1 h2 h3).1)
  -- the progressive versions of the trace fields and the two resolvents
  set X₀ : ℝ≥0 → Ω → State Λ M := fun t ω => ((t : ℝ), Matrix.of.symm (H₀ t ω)) with hX₀
  have hX₀prog : IsStronglyProgressive ℱ X₀ := fun T =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hH₀prog T)
  have hind : ∀ {V : Set (State Λ M)} {f : State Λ M → Λ → ℂ}, IsOpen V → ContDiffOn ℝ 2 f V →
      IsStronglyProgressive ℱ (fun t ω => V.indicator f (X₀ t ω)) := by
    intro V f hV hf T
    have hm : Measurable (V.indicator f) := by
      rw [← Set.piecewise_eq_indicator]
      exact hf.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
    exact (hm.comp (hX₀prog T).measurable).stronglyMeasurable
  set g₁' : ℝ≥0 → Ω → Λ → ℂ := fun t ω => U₁.indicator φ₁ (X₀ t ω) with hg₁'
  set g₂' : ℝ≥0 → Ω → Λ → ℂ := fun t ω => U₂.indicator φ₂ (X₀ t ω) with hg₂'
  have hg₁'prog : IsStronglyProgressive ℱ g₁' := hind hU₁ hφ₁
  have hg₂'prog : IsStronglyProgressive ℱ g₂' := hind hU₂ hφ₂
  have hGprog : ∀ {z : ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}, IsStronglyProgressive ℱ g →
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (shiftedResolvent (H₀ t ω) S t z (g t ω))) := by
    intro z g hg
    refine QD.Lib.PairIncrement.progressive_of_measurable fun i => ?_
    let := ℱ i
    have hH : QD.Lib.PairIncrement.MeasM fun p : Set.Iic i × Ω => H₀ p.1 p.2 := fun a b =>
      (((QD.Lib.PairIncrement.measurable_of_progressive hH₀prog i).eval (a := a)).eval (a := b))
    have h := QD.Lib.PairIncrement.measM_shiftedResolvent S hH (QD.Lib.PairIncrement.measurable_time i) z
      (QD.Lib.PairIncrement.measurable_of_progressive hg i)
    exact Measurable.of_eval fun a => Measurable.of_eval fun b => h a b
  set G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z₁ (g₁' t ω)
    with hG₁
  set G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z₂ (g₂' t ω)
    with hG₂
  have hn : ∀ {G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ι : CubeDirection Λ M),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (G t ω)) →
      IsStronglyProgressive ℱ (fun s ω => Matrix.of.symm (resolventNoise S s (G s ω) ι)) := by
    intro G ι hG
    refine QD.Lib.PairIncrement.progressive_of_measurable fun i => ?_
    let := ℱ i
    have hG' : QD.Lib.PairIncrement.MeasM fun p : Set.Iic i × Ω => G p.1 p.2 := fun a b =>
      (((QD.Lib.PairIncrement.measurable_of_progressive hG i).eval (a := a)).eval (a := b))
    have h := QD.Lib.PairIncrement.measM_resolventNoise S (QD.Lib.PairIncrement.measurable_time i) hG' ι
    exact Measurable.of_eval fun a => Measurable.of_eval fun b => h a b
  have hnoise : ∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω =>
      {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator (fun ω' =>
        (Matrix.of.symm (resolventNoise S s (G₁ s ω') ι), Matrix.of.symm (resolventNoise S s (G₂ s ω') ι))) ω) :=
    fun ι => QD.Lib.PairIncrement.progressive_indicator_live hσ sIn sFin
      (u := fun s ω => (Matrix.of.symm (resolventNoise S s (G₁ s ω) ι), Matrix.of.symm (resolventNoise S s (G₂ s ω) ι)))
      fun T => (hn ι (hGprog hg₁'prog) T).prodMk (hn ι (hGprog hg₂'prog) T)
  -- the facts at the live times of a good path
  have good : ∀ᵐ ω ∂P, ∀ t, live t ω → X₀ t ω = ((t : ℝ), Matrix.of.symm (H t ω)) ∧ X₀ t ω ∈ U₁ ∩ U₂ ∧
      g₁' t ω = φ₁ (X₀ t ω) ∧ g₂' t ω = φ₂ (X₀ t ω) ∧ φ₁ (X₀ t ω) = g₁ t ω ∧ φ₂ (X₀ t ω) = g₂ t ω ∧
      Matrix.of.symm (G₁ t ω) = Ψ₁ (X₀ t ω) ∧ Matrix.of.symm (G₂ t ω) = Ψ₂ (X₀ t ω) := by
    filter_upwards [hH₀eq, hmem] with ω h1 h2 t ht
    have hx : X₀ t ω = ((t : ℝ), Matrix.of.symm (H t ω)) := by simp only [hX₀, h1 t ht.1 ht.2.1 ht.2.2]
    obtain ⟨hU, e₁, e₂⟩ := h2 t ht.1 ht.2.1 ht.2.2
    rw [← hx] at hU e₁ e₂
    have k₁ : g₁' t ω = φ₁ (X₀ t ω) := Set.indicator_of_mem hU.1 _
    have k₂ : g₂' t ω = φ₂ (X₀ t ω) := Set.indicator_of_mem hU.2 _
    refine ⟨hx, hU, k₁, k₂, e₁, e₂, ?_, ?_⟩
    · rw [(hF₁ _ hU.1).1, ← k₁]
      rfl
    · rw [(hF₂ _ hU.2).1, ← k₂]
      rfl
  have hGr : ∀ᵐ ω ∂P, ∀ t, live t ω → G₁ t ω = resAt S z₁ (X₀ t ω) (φ₁ (X₀ t ω)) ∧
      G₂ t ω = resAt S z₂ (X₀ t ω) (φ₂ (X₀ t ω)) := by
    filter_upwards [good] with ω h t ht
    obtain ⟨-, -, k₁, k₂, -⟩ := h t ht
    refine ⟨?_, ?_⟩
    · change shiftedResolvent (H₀ t ω) S t z₁ (g₁' t ω) = _
      rw [k₁]
      rfl
    · change shiftedResolvent (H₀ t ω) S t z₂ (g₂' t ω) = _
      rw [k₂]
      rfl
  have hlv : ∀ ω t, live t ω → ∀ r ∈ Set.uIcc (sIn : ℝ) t, live r.toNNReal ω := by
    intro ω t ht r hr
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hr
    have h0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
    have h1 : sIn ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le h0).2 hr.1
    have h2 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact ⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩
  -- the derivatives of the pair
  have hd1 : ∀ x ∈ U₁ ∩ U₂, ∀ v, fderiv ℝ (fun y => (Ψ₁ y, Ψ₂ y)) x v = (fderiv ℝ Ψ₁ x v, fderiv ℝ Ψ₂ x v) :=
    fun x hx v => fderiv_pair_apply (differentiableAt_of_contDiffOn hU₁ hΨ₁ hx.1).1
      (differentiableAt_of_contDiffOn hU₂ hΨ₂ hx.2).1 v
  have hd2 : ∀ x ∈ U₁ ∩ U₂, ∀ v, fderiv ℝ (fderiv ℝ (fun y => (Ψ₁ y, Ψ₂ y))) x v v =
      (fderiv ℝ (fderiv ℝ Ψ₁) x v v, fderiv ℝ (fderiv ℝ Ψ₂) x v v) :=
    fun x hx v => fderiv_fderiv_pair_apply (hU₁.inter hU₂) (hΨ₁.mono Set.inter_subset_left)
      (hΨ₂.mono Set.inter_subset_right) hx v
  have hsd : ∀ (s : ℝ≥0) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (((s : ℝ), Matrix.of.symm H') : State Λ M) ∈ U₁ ∩ U₂ →
      QD.Lib.TraceIto.stateDrift S (fun y => (Ψ₁ y, Ψ₂ y)) H' 0 s =
        (Matrix.of.symm (resolventDrift S s (resAt S z₁ ((s : ℝ), Matrix.of.symm H') (φ₁ ((s : ℝ), Matrix.of.symm H')))),
          Matrix.of.symm (resolventDrift S s (resAt S z₂ ((s : ℝ), Matrix.of.symm H')
            (φ₂ ((s : ℝ), Matrix.of.symm H'))))) := by
    intro s H' hx
    have hcov := fun Z => QD.Lib.TraceIto.sum_direction_mul_mul_walk (Λ := Λ) (M := M) hcf hdeg Z
    have e₁ := (QD.Lib.TraceIto.drifts_eq S z₁ (hF₁ _ hx.1) hcov 0).2
    have e₂ := (QD.Lib.TraceIto.drifts_eq S z₂ (hF₂ _ hx.2) hcov 0).2
    rw [QD.Lib.PersistShared.inputDrift_zero, add_zero] at e₁ e₂
    refine Prod.ext ?_ ?_
    · simp only [QD.Lib.TraceIto.stateDrift, hd1 _ hx, hd2 _ hx, Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
      exact e₁
    · simp only [QD.Lib.TraceIto.stateDrift, hd1 _ hx, hd2 _ hx, Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
      exact e₂
  -- the noise of the pair
  have hNn : IsItoIntegral P ℱ Wc (fun ι s ω => {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
      (fun ω' => (Matrix.of.symm (resolventNoise S s (G₁ s ω') ι),
        Matrix.of.symm (resolventNoise S s (G₂ s ω') ι))) ω) N := by
    refine QD.Lib.ItoTools.isItoIntegral_congr hN (fun ℓ ι T =>
      (LinearMap.toContinuousLinearMap ℓ).continuous.comp_stronglyMeasurable (hnoise ι T)) ?_
    filter_upwards [good, hGr] with ω h hr ι s
    by_cases hs : sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω
    · rw [Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs,
        Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs]
      obtain ⟨-, hU, -⟩ := h s hs
      obtain ⟨r₁, r₂⟩ := hr s hs
      change fderiv ℝ (fun y => (Ψ₁ y, Ψ₂ y)) (X₀ s ω) _ = _
      rw [hd1 _ hU, r₁, r₂]
      exact Prod.ext ((hF₁ _ hU.1).2.2.2.2 _).2.1 ((hF₂ _ hU.2).2.2.2.2 _).2.1
    · rw [Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs,
        Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs]
  have hc₁ : ContinuousOn (fderiv ℝ Ψ₁) U₁ := (hΨ₁.fderiv_of_isOpen hU₁ (by norm_num) : ContDiffOn ℝ 1 _ _).continuousOn
  have hc₂ : ContinuousOn (fderiv ℝ Ψ₂) U₂ := (hΨ₂.fderiv_of_isOpen hU₂ (by norm_num) : ContDiffOn ℝ 1 _ _).continuousOn
  -- the decomposition of the pair of resolvents
  have hdec2 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
      ContinuousOn (fun r : ℝ => (Matrix.of.symm (G₁ r.toNNReal ω), Matrix.of.symm (G₂ r.toNNReal ω)))
        (Set.uIcc (sIn : ℝ) t) ∧
      (∀ ι, ContinuousOn (fun r : ℝ => (Matrix.of.symm (resolventNoise S r.toNNReal (G₁ r.toNNReal ω) ι),
        Matrix.of.symm (resolventNoise S r.toNNReal (G₂ r.toNNReal ω) ι))) (Set.uIcc (sIn : ℝ) t)) ∧
      IntervalIntegrable (fun r : ℝ => (Matrix.of.symm (resolventDrift S r.toNNReal (G₁ r.toNNReal ω)),
        Matrix.of.symm (resolventDrift S r.toNNReal (G₂ r.toNNReal ω)))) volume sIn t ∧
      (Matrix.of.symm (G₁ t ω), Matrix.of.symm (G₂ t ω)) = (Matrix.of.symm (G₁ sIn ω), Matrix.of.symm (G₂ sIn ω)) +
        (N t ω - N sIn ω) + timeIntegral (fun s => (Matrix.of.symm (resolventDrift S s (G₁ s ω)),
          Matrix.of.symm (resolventDrift S s (G₂ s ω)))) sIn t := by
    filter_upwards [good, hGr, hdec] with ω h hR hd t h1 h2 h3
    have ht : live t ω := ⟨h1, h2, h3⟩
    have hsIn : live sIn ω := ⟨le_rfl, h1.trans h2, (WithTop.coe_le_coe.2 h1).trans h3⟩
    obtain ⟨hpc, hpi, hpe⟩ := hd t h1 h2 h3
    have hpt : ∀ r ∈ Set.uIcc (sIn : ℝ) t,
        (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M) = X₀ r.toNNReal ω ∧
          X₀ r.toNNReal ω ∈ U₁ ∩ U₂ := fun r hr =>
      ⟨((h _ (hlv ω t ht r hr)).1).symm, (h _ (hlv ω t ht r hr)).2.1⟩
    have hmaps : Set.MapsTo (fun r : ℝ => (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M))
        (Set.uIcc (sIn : ℝ) t) (U₁ ∩ U₂) := fun r hr => by
      change (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M) ∈ U₁ ∩ U₂
      rw [(hpt r hr).1]
      exact (hpt r hr).2
    have hdr : ∀ r ∈ Set.uIcc (sIn : ℝ) t,
        QD.Lib.TraceIto.stateDrift S (fun y => (Ψ₁ y, Ψ₂ y)) (H r.toNNReal ω) 0 r.toNNReal =
          (Matrix.of.symm (resolventDrift S r.toNNReal (G₁ r.toNNReal ω)),
            Matrix.of.symm (resolventDrift S r.toNNReal (G₂ r.toNNReal ω))) := by
      intro r hr
      obtain ⟨e, hU⟩ := hpt r hr
      obtain ⟨r₁, r₂⟩ := hR r.toNNReal (hlv ω t ht r hr)
      rw [r₁, r₂, ← e]
      exact hsd r.toNNReal (H r.toNNReal ω) (e ▸ hU)
    refine ⟨?_, fun ι => ?_, hpi.congr fun r hr => hdr r (Set.uIoc_subset_uIcc hr), ?_⟩
    · refine (((hΨ₁.continuousOn.mono Set.inter_subset_left).comp hpc hmaps).prodMk
        ((hΨ₂.continuousOn.mono Set.inter_subset_right).comp hpc hmaps)).congr fun r hr => ?_
      obtain ⟨-, -, -, -, -, -, e₁, e₂⟩ := h _ (hlv ω t ht r hr)
      rw [e₁, e₂, ← (hpt r hr).1]
      rfl
    · have hv : ContinuousOn (fun _ : ℝ => (((0 : ℝ), Matrix.of.symm (direction S ι)) : State Λ M))
          (Set.uIcc (sIn : ℝ) t) := continuousOn_const
      refine ((((hc₁.mono Set.inter_subset_left).comp hpc hmaps).clm_apply hv).prodMk
        (((hc₂.mono Set.inter_subset_right).comp hpc hmaps).clm_apply hv)).congr fun r hr => ?_
      obtain ⟨e, hU⟩ := hpt r hr
      obtain ⟨r₁, r₂⟩ := hR r.toNNReal (hlv ω t ht r hr)
      change _ = (fderiv ℝ Ψ₁ (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M) _,
        fderiv ℝ Ψ₂ (((r.toNNReal : ℝ), Matrix.of.symm (H r.toNNReal ω)) : State Λ M) _)
      rw [r₁, r₂, e]
      exact Prod.ext ((hF₁ _ hU.1).2.2.2.2 _).2.1.symm ((hF₂ _ hU.2).2.2.2.2 _).2.1.symm
    · obtain ⟨hx, -, -, -, -, -, e₁, e₂⟩ := h t ht
      obtain ⟨hx0, -, -, -, -, -, e₁0, e₂0⟩ := h sIn hsIn
      rw [e₁, e₂, e₁0, e₂0, hx, hx0]
      refine hpe.trans ?_
      congr 1
      unfold timeIntegral
      exact intervalIntegral.integral_congr fun r hr => hdr r hr
  have hWc : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨Nr, hNr, hY⟩ := step_two hIto hWc S hσ up₁ up₂ (hGprog hg₁'prog) (hGprog hg₂'prog) hψ₂ hψ₁ hNn hdec2
  refine ⟨H₀, g₁', g₂', hH₀prog, hg₁'prog, hg₂'prog, ?_, ?_⟩
  · filter_upwards [good, hH₀eq] with ω h h' t ht
    obtain ⟨-, -, k₁, k₂, e₁, e₂, -⟩ := h t ht
    exact ⟨h' t ht.1 ht.2.1 ht.2.2, k₁.trans e₁, k₂.trans e₂⟩
  intro _ _ _ _
  exact ⟨Nr, hNr, hY⟩

end QD.RowsEvolution
