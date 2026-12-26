module

public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Defs.M3.Increments
public import QD.Defs.M7.ContinuationIto
public import QD.Lib.PairIncrement

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the change of a function of the state is the integrated increment over all roots

§11.2 ("form `C°_{τ'}` and, at a real parameter, `𝒞_{τ'}` from `v_s, 𝒴`"), proof of Proposition 11.5 ("the bound of
Proposition 7.1") ("The exact integrated increment `Y` of a centered matrix"). For a state `p` which is an Itô
process from `s_in` up to the stop `σ` (noise `q ι`, drift `∑_b d b`) and a `C²` map `Φ` on an open set containing the path,
Itô's formula (`ItoFormula`) identifies `Φ(p_t) - Φ(p_{s_in})` with the increment of `QD.M3.IsGroupIncrement` over all
roots, with noise `DΦ(p)[q_ι]` (`QD.M7.itoNoise`) and the root drifts `QD.M7.itoRootDrift`: the generator splits over the roots,
each direction belonging to one root. With `Φ = QD.M7.centredCircMap` (or `QD.M7.comparisonMap`), `p = QD.M7.contPoint` these
are `QD.M7.centredCircNoise`, `QD.M7.centredCircRootDrift` by definition.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The generator of `Φ(p)` splits over the roots. -/
lemma itoDrift_eq_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (p : E) (d : Root Λ → E) (q : CubeDirection Λ M → E) :
    fderiv ℝ Φ p (∑ b, d b) + (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ Φ) p (q ι) (q ι) =
      ∑ b, M7.itoRootDrift Φ p (d b) (M7.directionSet b) q := by
  classical
  simp only [M7.itoRootDrift, Finset.sum_add_distrib, map_sum, ← Finset.smul_sum, M7.directionSet]
  congr 2
  exact (Finset.sum_fiberwise _ _ _).symm

/-- The entrywise time integral of an integrable matrix-valued function is its time integral. -/
lemma matTimeIntegral_eq {g : ℝ≥0 → Λ → Λ → ℂ} {a b : ℝ≥0}
    (hg : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume a b) :
    M3.matTimeIntegral (fun s => Matrix.of (g s)) a b = Matrix.of (timeIntegral g a b) := by
  ext i j
  let L : (Λ → Λ → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) i)
  exact L.intervalIntegral_comp_comm hg

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integrand of Itô's formula, for the noise cut off outside `(s_in, σ]`. -/
lemma ito_integrand_eq (Φ : E → Λ → Λ → ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (p : ℝ≥0 → Ω → E)
    (q : CubeDirection Λ M → ℝ≥0 → Ω → E) :
    (fun ι (s : ℝ≥0) ω => {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ ((σ ω' : ℝ≥0) : WithTop ℝ≥0)}.indicator
      (fun ω' => fderiv ℝ Φ (p s ω') (if sIn < s ∧ s ≤ σ ω' then q ι s ω' else 0)) ω) =
    fun ι s ω => if sIn < s ∧ s ≤ σ ω then fderiv ℝ Φ (p s ω) (q ι s ω) else 0 := by
  funext ι s ω
  simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe]
  split_ifs with h1 h2 h2 <;> first | rfl | simp | (exfalso; exact h1 ⟨h2.1.le, h2.2⟩)

omit [NormedSpace ℝ E] in
/-- The drift cut off outside `[s_in, σ]` is integrable on every interval from `s_in`. -/
lemma intervalIntegrable_cut {sIn T : ℝ≥0} {f : ℝ≥0 → E}
    (h : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume sIn T) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => if sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T then f r.toNNReal else 0) volume sIn t := by
  have := Lib.PairIncrement.intervalIntegrable_live sIn T (fun r : ℝ => f r.toNNReal) (fun _ => h) t
  refine this.congr fun r _ => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]

/-- On `[s_in, t]` with `t ≤ T` the cut drift is the drift. -/
lemma timeIntegral_cut {sIn t T : ℝ≥0} (f : ℝ≥0 → E) (ht : sIn ≤ t) (hT : t ≤ T) :
    timeIntegral (fun s => if sIn ≤ s ∧ s ≤ T then f s else 0) sIn t = timeIntegral f sIn t := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hr
  have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
  have h1 : sIn ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
  have h2 : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hT
  simp [h1, h2]

variable [FiniteDimensional ℝ E]

/-- **The change of `Φ(p)` is the integrated increment over all roots** (Itô's formula). -/
theorem exists_groupIncrement_univ (hIF : QD.ItoFormula.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ Wc)
    (Φ : E → Λ → Λ → ℂ) {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)))
    (p : ℝ≥0 → Ω → E) (q : CubeDirection Λ M → ℝ≥0 → Ω → E) (d : Root Λ → ℝ≥0 → Ω → E) (N : ℝ≥0 → Ω → E)
    (hp : IsStronglyProgressive ℱ p)
    (hN : IsItoIntegral P ℱ Wc (fun ι s ω => if sIn < s ∧ s ≤ σ ω then q ι s ω else 0) N)
    (hσIn : ∀ ω, sIn ≤ σ ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ σ ω →
      IntervalIntegrable (fun r : ℝ => ∑ b, d b r.toNNReal ω) volume sIn t ∧
      p t ω = p sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => ∑ b, d b s ω) sIn t ∧ p t ω ∈ U)
    (hBp : ∀ ι, IsStronglyProgressive ℱ
      (fun s ω => if sIn < s ∧ s ≤ σ ω then fderiv ℝ Φ (p s ω) (q ι s ω) else 0))
    (hBs : ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0), IntervalIntegrable (fun s : ℝ =>
      ‖(if sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω then fderiv ℝ Φ (p s.toNNReal ω) (q ι s.toNNReal ω) else 0)‖ ^ 2)
        volume 0 t)
    (hDΦ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ σ ω → IntervalIntegrable (fun r : ℝ =>
      ∑ b, M7.itoRootDrift Φ (p r.toNNReal ω) (d b r.toNNReal ω) (M7.directionSet b) (fun ι => q ι r.toNNReal ω))
        volume sIn t) :
    ∃ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      M3.IsGroupIncrement P ℱ Wc Finset.univ sIn σ (fun ι t ω => Matrix.of (M7.itoNoise Φ (p t ω) (q ι t ω)))
        (fun t ω => ∑ b, Matrix.of (M7.itoRootDrift Φ (p t ω) (d b t ω) (M7.directionSet b) (fun ι => q ι t ω))) I ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ σ ω → I t ω = Matrix.of (Φ (p t ω)) - Matrix.of (Φ (p sIn ω)) := by
  classical
  -- Itô's formula with the noise and the drift cut off outside the live interval
  let qc : CubeDirection Λ M → ℝ≥0 → Ω → E := fun ι s ω => if sIn < s ∧ s ≤ σ ω then q ι s ω else 0
  let Dc : ℝ≥0 → Ω → E := fun s ω => if sIn ≤ s ∧ s ≤ σ ω then ∑ b, d b s ω else 0
  have hDc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => Dc s.toNNReal ω) volume sIn t := by
    filter_upwards [hdec] with ω hω t
    exact intervalIntegrable_cut (f := fun s => ∑ b, d b s ω) (hω (σ ω) (hσIn ω) le_rfl).1 t
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) →
      p t ω = p sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => Dc s ω) sIn t ∧ p t ω ∈ U := by
    filter_upwards [hdec] with ω hω t h1 h2
    rw [WithTop.coe_le_coe] at h2
    obtain ⟨-, e, hU'⟩ := hω t h1 h2
    exact ⟨by rw [timeIntegral_cut (fun s => ∑ b, d b s ω) h1 h2]; exact e, hU'⟩
  obtain ⟨Nφ, hNφ, hform⟩ := hIF Ω mΩ P ℱ (CubeDirection Λ M) Wc hW E (Λ → Λ → ℂ) U Φ hU hΦ sIn _ hσ p qc N Dc hp hN
    hDc hdec'
  rw [ito_integrand_eq] at hNφ
  -- the Itô integral of the noise of `Φ(p)` over all roots
  obtain ⟨J, hJ⟩ := (hIE Ω mΩ P ℱ (CubeDirection Λ M) Wc hW (Λ → Λ → ℂ)).1 _ hBp hBs
  have huniq := (hIE Ω mΩ P ℱ (CubeDirection Λ M) Wc hW (Λ → Λ → ℂ)).2.1 _ J Nφ hJ hNφ
  let Dφ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω =>
    ∑ b, Matrix.of (M7.itoRootDrift Φ (p t ω) (d b t ω) (M7.directionSet b) (fun ι => q ι t ω))
  refine ⟨fun t ω => Matrix.of (J t ω) + M3.matTimeIntegral (fun u => if u ≤ σ ω then Dφ u ω else 0) sIn t,
    ⟨fun t ω => Matrix.of (J t ω), ?_, fun t ω _ => rfl⟩, ?_⟩
  · have e : (fun ι t ω => if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sIn < t ∧ t ≤ σ ω then
        Matrix.of (M7.itoNoise Φ (p t ω) (q ι t ω)) else 0) =
        fun ι t ω => if sIn < t ∧ t ≤ σ ω then fderiv ℝ Φ (p t ω) (q ι t ω) else 0 := by
      funext ι t ω
      simp only [Finset.mem_univ, true_and]
      rfl
    rw [e]
    exact hJ
  · filter_upwards [huniq, hform, hdec, hDΦ] with ω hu hf hd hD t h1 h2
    have hft := hf t h1 (WithTop.coe_le_coe.2 h2)
    rw [hu t]
    let G : ℝ≥0 → Λ → Λ → ℂ := fun s =>
      ∑ b, M7.itoRootDrift Φ (p s ω) (d b s ω) (M7.directionSet b) (fun ι => q ι s ω)
    have hGi : IntervalIntegrable (fun r : ℝ => G r.toNNReal) volume sIn t := hD t h1 h2
    have hcut : ∀ r ∈ Set.uIcc (sIn : ℝ) t, (if r.toNNReal ≤ σ ω then G r.toNNReal else 0) = G r.toNNReal := by
      intro r hr
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
      rw [ite_eq_left ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans h2)]
    have hM : M3.matTimeIntegral (fun u => if u ≤ σ ω then Dφ u ω else 0) sIn t = Matrix.of (timeIntegral G sIn t) := by
      have e1 : (fun u => if u ≤ σ ω then Dφ u ω else 0) = fun u => Matrix.of (if u ≤ σ ω then G u else 0) := by
        funext u
        split_ifs <;> rfl
      have hGc : IntervalIntegrable (fun r : ℝ => if r.toNNReal ≤ σ ω then G r.toNNReal else 0) volume sIn t :=
        hGi.congr fun r hr => (hcut r (Set.uIoc_subset_uIcc hr)).symm
      rw [e1, matTimeIntegral_eq hGc]
      exact congrArg Matrix.of (intervalIntegral.integral_congr hcut)
    have hT : timeIntegral (fun s => fderiv ℝ Φ (p s ω) (Dc s ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ Φ) (p s ω) (qc i s ω) (qc i s ω)) sIn t = timeIntegral G sIn t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 h1)] at hr
      have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1.le
      have e1 : sIn < r.toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]; exact hr.1
      have e2 : r.toNNReal ≤ σ ω := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans h2
      simp only [qc, Dc, ite_eq_left (And.intro e1 e2), ite_eq_left (And.intro e1.le e2)]
      exact itoDrift_eq_sum Φ _ _ _
    rw [hM, hft, hT]
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply]
    ring

end QD.Lib.FContState
