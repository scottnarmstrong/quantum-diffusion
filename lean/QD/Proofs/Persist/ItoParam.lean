module

public import QD.Statements.Background.ItoFormula
public import QD.Lib.Ito
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Persistence: Itô's formula for a function with parameters known at the start

Proposition 8.11, §8.5 ((8.24)). The tests are functions of `G_s` with parameters known at `s_in`:
the weights `S Im g_{s₀}`, the test vectors, `U(ψ)`. Itô's formula (the background `ItoFormula`) is applied to the process
`(X_t, p)` for `t ≥ s₀` (`0` before `s₀`, which keeps it progressive): the parameter has no noise and no drift, so only the
derivatives in the first variable appear.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace QD.Persist

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The parameter, switched on at `s₀`, is a progressive process. -/
lemma isStronglyProgressive_param {Pm : Type} [NormedAddCommGroup Pm] {s₀ : ℝ≥0} {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ s₀) p) :
    IsStronglyProgressive ℱ (fun t ω => if s₀ ≤ t then p ω else 0) := by
  intro i
  by_cases hi : s₀ ≤ i
  · have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ i)] {q : Set.Iic i × Ω | s₀ ≤ (q.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hp' : @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (ℱ i)) fun q : Set.Iic i × Ω => p q.2 :=
      (hp.mono (ℱ.mono hi)).comp_measurable measurable_snd
    have e : (fun q : Set.Iic i × Ω => if s₀ ≤ (q.1 : ℝ≥0) then p q.2 else 0) =
        {q : Set.Iic i × Ω | s₀ ≤ (q.1 : ℝ≥0)}.piecewise (fun q => p q.2) (fun _ => 0) := by
      funext q
      simp only [Set.piecewise, Set.mem_ofPred_eq]
    rw [e]
    exact hp'.piecewise hset stronglyMeasurable_const
  · have e : (fun q : Set.Iic i × Ω => if s₀ ≤ (q.1 : ℝ≥0) then p q.2 else 0) = fun _ => 0 := by
      funext q
      have : ¬ s₀ ≤ (q.1 : ℝ≥0) := fun h => hi (h.trans q.1.2)
      simp only [this, ite_false]
    rw [e]
    exact stronglyMeasurable_const

/-- **Itô's formula with parameters known at `s₀`.** -/
theorem ito_param (hIto : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) {E Pm F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set (E × Pm)} {φ : E × Pm → F} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {X : ℝ≥0 → Ω → E} {σ : κ → ℝ≥0 → Ω → E} {N D : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive ℱ X) (hN : IsItoIntegral P ℱ W σ N)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ t)
    {p : Ω → Pm} (hp : @StronglyMeasurable _ _ _ (ℱ s₀) p)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => D s ω) s₀ t ∧ (X t ω, p ω) ∈ U) :
    ∃ Nφ : ℝ≥0 → Ω → F,
      IsItoIntegral P ℱ W
        (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
          (fun ω' => fderiv ℝ φ (X s ω', p ω') (σ i s ω', 0)) ω) Nφ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        φ (X t ω, p ω) = φ (X s₀ ω, p ω) + Nφ t ω +
          timeIntegral (fun s => fderiv ℝ φ (X s ω, p ω) (D s ω, 0) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) (X s ω, p ω) (σ i s ω, 0) (σ i s ω, 0)) s₀ t := by
  let q : ℝ≥0 → Ω → Pm := fun t ω => if s₀ ≤ t then p ω else 0
  let L : E →L[ℝ] E × Pm := ContinuousLinearMap.inl ℝ E Pm
  have hX' : IsStronglyProgressive ℱ (fun t ω => (X t ω, q t ω)) := fun i =>
    (hX i).prodMk (isStronglyProgressive_param hp i)
  have hN' : IsItoIntegral P ℱ W (fun i t ω => (σ i t ω, (0 : Pm))) (fun t ω => (N t ω, (0 : Pm))) :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inl ℝ E Pm)
  have hD' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => (D s.toNNReal ω, (0 : Pm))) volume s₀ t := by
    filter_upwards [hD] with ω hω t
    exact ⟨L.integrable_comp (hω t).1, L.integrable_comp (hω t).2⟩
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      (X t ω, q t ω) = (X s₀ ω, q s₀ ω) + ((N t ω, (0 : Pm)) - (N s₀ ω, 0)) +
        timeIntegral (fun s => (D s ω, (0 : Pm))) s₀ t ∧ (X t ω, q t ω) ∈ U := by
    filter_upwards [hD, hdec] with ω hωD hω t ht hτt
    obtain ⟨h1, h2⟩ := hω t ht hτt
    have hti : timeIntegral (fun s => (D s ω, (0 : Pm))) s₀ t = (timeIntegral (fun s => D s ω) s₀ t, 0) :=
      show ∫ s in (s₀ : ℝ)..t, L (D s.toNNReal ω) = L (∫ s in (s₀ : ℝ)..t, D s.toNNReal ω) from
        L.intervalIntegral_comp_comm (hωD t)
    have hqt : q t ω = p ω := ite_eq_left ht
    have hq0 : q s₀ ω = p ω := ite_eq_left le_rfl
    refine ⟨?_, by rw [hqt]; exact h2⟩
    rw [hti, hqt, hq0, h1]
    ext <;> simp
  obtain ⟨Nφ, hNφ, hform⟩ := hIto Ω mΩ P ℱ κ W hW (E × Pm) F U φ hU hφ s₀ τ hτ (fun t ω => (X t ω, q t ω))
    (fun i t ω => (σ i t ω, (0 : Pm))) (fun t ω => (N t ω, (0 : Pm))) (fun t ω => (D t ω, (0 : Pm))) hX' hN' hD' hdec'
  refine ⟨Nφ, ?_, ?_⟩
  · convert hNφ using 3 with i s
    funext ω
    by_cases h : ω ∈ {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have hqs : q s ω = p ω := ite_eq_left h.1
      simp only [hqs]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  · filter_upwards [hform] with ω hω t ht hτt
    have h := hω t ht hτt
    have hqt : q t ω = p ω := ite_eq_left ht
    have hq0 : q s₀ ω = p ω := ite_eq_left le_rfl
    rw [hqt, hq0] at h
    rw [h]
    congr 1
    unfold timeIntegral
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hs
    have hs0 : s₀ ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((s₀ : ℝ≥0).2.trans hs.1)]
      exact hs.1
    have hqs : q s.toNNReal ω = p ω := ite_eq_left hs0
    simp only [hqs]

end QD.Persist
