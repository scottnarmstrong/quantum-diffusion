module

public import QD.Proofs.ItoIntegralExists.Construct

/-!
# The glued integral satisfies the characterization

`Yint` is adapted, vanishes at `0`, and `Yint`, `Yint² - ∫ ∑ bᵢ²`, `Yint Wᵢ - ∫ bᵢ` are continuous local martingales (localized at
`θ n`, where they agree with `Iloc n`, its bracket, and its bracket with `Wᵢ^{θ n}`). Also `Yint_stop_gen`: `Yint^σ` is the `H²`
integral of `stopF σ (gloc b n)` for `σ ≤ θ n`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ} [Fintype κ] {b : κ → ℝ≥0 → Ω → ℝ}

theorem timeIntegral_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ≥0 → E) (t : ℝ≥0) :
    QD.timeIntegral f 0 t = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  simp [QD.timeIntegral]

theorem Yint_zero (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    ∀ᵐ ω ∂P, Yint hW hb 0 ω = 0 := by
  filter_upwards [ae_goodPath hW hb hint, (isH2Int_Iloc hW hb 0).zero] with ω hω h0
  have hle : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ theta b 0 ω := (bot_lt_theta hb 0 ω).le
  rw [Yint_eq hW hb hω hle]
  exact h0

theorem continuous_Yint_ae (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ Yint hW hb t ω := by
  filter_upwards [ae_goodPath hW hb hint] with ω hω using continuous_Yint hW hb hω

theorem Yint_stop_u (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hω : GoodPath hW hb ω) (n : ℕ) (t : ℝ≥0) :
    Yint hW hb (min (t : WithTop ℝ≥0) (theta b n ω)).untopA ω = Iloc hW hb n t ω :=
  Yint_stop_eq hW hb hω n t

theorem isNF_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    IsNF ℱ P (Yint hW hb) := by
  have := bm_prob hW
  refine isNF_of_local (progressive_Yint hW hb).stronglyAdapted (continuous_Yint_ae hW hb hint)
    (isLocalizingSequence_theta hb hint) (fun n ↦ (isH2Int_Iloc hW hb n).martingale hW (isH2_gloc hW hb n))
    fun n ↦ ?_
  filter_upwards [ae_goodPath hW hb hint] with ω hω t
  rw [stop_ind_eq_of_pos (bot_lt_theta hb n ω)]
  exact Yint_stop_eq hW hb hω n t

theorem integral_gloc_cut {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) (n : ℕ) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, ∑ i, gloc b n i s.toNNReal ω * gloc b n i s.toNNReal ω =
      ∫ s in (0 : ℝ)..((min (t : WithTop ℝ≥0) (theta b n ω)).untopA : ℝ), ∑ i, b i s.toNNReal ω ^ 2 := by
  have hh : IntervalIntegrable (fun s : ℝ ↦ ∑ i, b i s.toNNReal ω ^ 2) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ : Finset κ) fun i _ ↦ hg i t
    simpa only [Finset.sum_fn] using this
  refine integral_cut (theta b n ω) hh fun s _ _ ↦ ?_
  by_cases hc : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω
  · have e : ∀ i, gloc b n i s.toNNReal ω = b i s.toNNReal ω := fun i ↦ by
      rw [gloc, stopF, Set.indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc), trunc_eq_of_good hg]
    simp only [e, hc, ↓reduceIte, sq]
  · have e : ∀ i, gloc b n i s.toNNReal ω = 0 := fun i ↦ by
      rw [gloc, stopF, Set.indicator_of_notMem (show ω ∉ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc)]
    simp only [e, hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem clm_sq_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    IsContLocalMartingale P ℱ
      (fun t ω ↦ Yint hW hb t ω ^ 2 - QD.timeIntegral (fun s ↦ ∑ i, b i s ω ^ 2) 0 t) := by
  have := bm_prob hW
  simp only [timeIntegral_zero_eq]
  have hu : IsStronglyProgressive ℱ fun s ω ↦ ∑ i, b i s ω ^ 2 := progressive_sqSum hb
  have hadp : StronglyAdapted ℱ fun t ω ↦ Yint hW hb t ω ^ 2 -
      ∫ s in (0 : ℝ)..(t : ℝ), ∑ i, b i s.toNNReal ω ^ 2 := fun t ↦
    (((progressive_Yint hW hb).stronglyAdapted t).pow 2).sub
      (measurable_integral_progressive hu (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  refine (isNF_of_local hadp ?_ (isLocalizingSequence_theta hb hint)
    (fun n ↦ IsH2Int.bracket hW (isH2Int_Iloc hW hb n) (isH2Int_Iloc hW hb n) (isH2_gloc hW hb n)
      (isH2_gloc hW hb n)) fun n ↦ ?_).clm
  · filter_upwards [ae_goodPath hW hb hint] with ω hω
    refine ((continuous_Yint hW hb hω).pow 2).sub (continuous_timeInt fun T ↦ ?_)
    have := IntervalIntegrable.sum (Finset.univ : Finset κ) fun i _ ↦ hω.1 i T
    simpa only [Finset.sum_fn] using this
  · filter_upwards [ae_goodPath hW hb hint] with ω hω t
    rw [stop_ind_eq_of_pos (bot_lt_theta hb n ω)]
    change Yint hW hb (min (t : WithTop ℝ≥0) (theta b n ω)).untopA ω ^ 2 - _ = _
    rw [Yint_stop_u hW hb hω, integral_gloc_cut hω.1, sq]

theorem integral_gloc_unit_cut [DecidableEq κ] (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) (i : κ) (n : ℕ)
    (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, ∑ j, gloc b n j s.toNNReal ω *
        stopF (theta b n) (stepProc 0 (unitCoeff i (n + 1))) j s.toNNReal ω =
      ∫ s in (0 : ℝ)..((min (t : WithTop ℝ≥0) (theta b n ω)).untopA : ℝ), b i s.toNNReal ω := by
  have hh : IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω) volume 0 t :=
    intervalIntegrable_of_sq (measurable_section (hb i) ω) (hg i t)
  refine integral_cut (theta b n ω) hh fun s _ _ ↦ ?_
  by_cases hc : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω
  · have hsT : s.toNNReal ≤ ((n + 1 : ℕ) : ℝ≥0) := by
      have := WithTop.coe_le_coe.mp (hc.trans (theta_le b n ω))
      exact_mod_cast this
    have e1 : ∀ j, gloc b n j s.toNNReal ω = b j s.toNNReal ω := fun j ↦ by
      rw [gloc, stopF, Set.indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc), trunc_eq_of_good hg]
    have e2 : ∀ j, stopF (theta b n) (stepProc 0 (unitCoeff i (n + 1))) j s.toNNReal ω = if j = i then 1 else 0 :=
      fun j ↦ by
        rw [stopF, Set.indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc), stepProc_unit i (by omega) j hsT]
    simp only [e1, e2, hc, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · have e : ∀ j, gloc b n j s.toNNReal ω = 0 := fun j ↦ by
      rw [gloc, stopF, Set.indicator_of_notMem (show ω ∉ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc)]
    simp only [e, hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]

theorem clm_W_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) (i : κ) :
    IsContLocalMartingale P ℱ
      (fun t ω ↦ Yint hW hb t ω * W i t ω - QD.timeIntegral (fun s ↦ b i s ω) 0 t) := by
  classical
  have := bm_prob hW
  simp only [timeIntegral_zero_eq]
  have hstep : ∀ n, IsH2 ℱ P (stepProc 0 (unitCoeff (Ω := Ω) i (n + 1))) (dyadicGrid 0 (n + 1)) := fun n ↦
    (isSimple_unit (ℱ := ℱ) i (n + 1)).isH2
  choose S hS using fun n ↦ exists_isH2Int hW (hstep n)
  choose E hE using fun n ↦ exists_isH2Int hW (IsH2.stop (hstep n) (isStoppingTime_theta hb n))
  have hadp : StronglyAdapted ℱ fun t ω ↦ Yint hW hb t ω * W i t ω -
      ∫ s in (0 : ℝ)..(t : ℝ), b i s.toNNReal ω := fun t ↦
    (((progressive_Yint hW hb).stronglyAdapted t).mul (bm_measurable hW i t).stronglyMeasurable).sub
      (measurable_integral_progressive (hb i) (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  have hgood : ∀ᵐ ω ∂P, GoodPath hW hb ω ∧
      (∀ n t, stoppedProcess (S n) (theta b n) t ω = E n t ω) ∧
      (∀ n t, S n t ω = cellInt (dyadicGrid 0) (n + 1) (unitCoeff i (n + 1)) W t ω) ∧ W i 0 ω = 0 ∧
      Continuous fun t ↦ W i t ω := by
    filter_upwards [ae_goodPath hW hb hint,
      ae_all_iff.mpr fun n ↦ IsH2Int.stop hW (hS n) (hstep n) (isStoppingTime_theta hb n) (hE n),
      ae_all_iff.mpr fun n ↦ IsH2Int.eq_simple hW (hS n) ⟨0, n + 1, unitCoeff i (n + 1),
        isSimple_unit i (n + 1), rfl, rfl⟩,
      (bm_brownian hW i).eval_zero_ae_eq_zero, (bm_brownian hW i).cont] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  refine (isNF_of_local hadp ?_ (isLocalizingSequence_theta hb hint)
    (fun n ↦ IsH2Int.bracket hW (isH2Int_Iloc hW hb n) (hE n) (isH2_gloc hW hb n)
      (IsH2.stop (hstep n) (isStoppingTime_theta hb n))) fun n ↦ ?_).clm
  · filter_upwards [hgood] with ω hω
    refine ((continuous_Yint hW hb hω.1).mul hω.2.2.2.2).sub (continuous_timeInt fun T ↦ ?_)
    exact intervalIntegrable_of_sq (measurable_section (hb i) ω) (hω.1.1 i T)
  · filter_upwards [hgood] with ω hω t
    obtain ⟨hgp, hst, hsimp, hW0, -⟩ := hω
    rw [stop_ind_eq_of_pos (bot_lt_theta hb n ω)]
    set u := (min (t : WithTop ℝ≥0) (theta b n ω)).untopA with hu
    have hun : u ≤ ((n + 1 : ℕ) : ℝ≥0) := by
      have := WithTop.coe_le_coe.mp ((coe_untopA_min_le t (theta b n ω)).trans (theta_le b n ω))
      exact_mod_cast this
    have hE' : E n t ω = W i u ω := by
      rw [← hst n t]
      change S n u ω = _
      rw [hsimp n u, cellInt_unit, hW0, sub_zero, min_eq_left hun]
    change Yint hW hb u ω * W i u ω - _ = _
    rw [hE', Yint_stop_u hW hb hgp, integral_gloc_unit_cut hb hgp.1]

/-- **Existence**: the glued integral is an Itô integral. -/
theorem isItoIntegralReal_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    IsItoIntegralReal P ℱ W b (Yint hW hb) :=
  ⟨hb, hint, (progressive_Yint hW hb).stronglyAdapted, Yint_zero hW hb hint,
    (isNF_Yint hW hb hint).clm, clm_sq_Yint hW hb hint, clm_W_Yint hW hb hint⟩

theorem stopF_gloc_of_le {σ : Ω → WithTop ℝ≥0} {n : ℕ} (hle : ∀ ω, σ ω ≤ theta b n ω) :
    stopF σ (gloc b n) = stopF σ (trunc b) := by
  funext i s ω
  simp only [gloc, stopF, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1.trans (hle ω)) h2
  · rfl

/-- `Yint^σ` is the `H²` integral of `stopF σ b'` for `σ ≤ θ n`. -/
theorem Yint_stop_gen (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {n : ℕ} (hle : ∀ ω, σ ω ≤ theta b n ω)
    {J : ℝ≥0 → Ω → ℝ} (hJ : IsH2Int P ℱ W (stopF σ (trunc b)) J) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess (Yint hW hb) σ t ω = J t ω := by
  rw [← stopF_gloc_of_le hle] at hJ
  filter_upwards [ae_goodPath hW hb hint,
    IsH2Int.stop hW (isH2Int_Iloc hW hb n) (isH2_gloc hW hb n) hσ hJ] with ω hω hst t
  rw [← hst t]
  change Yint hW hb (min (t : WithTop ℝ≥0) (σ ω)).untopA ω = _
  rw [Yint_eq hW hb hω ((coe_untopA_min_le t (σ ω)).trans (hle ω))]
  rfl

end QD.ItoIntegralExists
