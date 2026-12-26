module

public import QD.Lib.PairIncrement
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchMeasurable
public import QD.Lib.FContState.BStateMeas
public import QD.Lib.FContState.BStateCut

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the setting of the state `(v, 𝒴)` along one interval

§11.2. Along one interval `[s_in, σ]`, `σ ≤ s'`, the input `H` is Hermitian, continuous, adapted and
driven by the Brownian family; the trace fields `g₁`, `g₂` are adapted, continuous up to `σ` and on the branch, with the inverses
of Lemma 6.1 and of the continuation to `s'` (`StateHyp`). The resolvents are `G₁ = G(z₁)` and `G₂ = G(z₂)` or, if `l`, the
resolvent at `z̄₂` (`G(z₂)^*`). Consequences: the trace of each resolvent is its trace field (`siteTraces_eq`), the resolvents
and the noise coefficients are continuous up to `σ` (`continuousOn_G₁`, `continuousOn_G₂`), and the noise of the state cut to
`(s_in, σ]` is progressive and square integrable (`progressive_noise`, `sq_noise`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The hypotheses on the input and the trace fields along one interval `[s_in, σ]` with horizon `s'`. -/
structure StateHyp (ℱ : Filtration ℝ≥0 mΩ) (c : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (z₁ z₂ : ℂ) (l : Bool)
    (sIn s' : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) : Prop where
  stopT : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))
  le_stop : ∀ ω, sIn ≤ σ ω
  stop_le : ∀ ω, σ ω ≤ s'
  in_le : sIn ≤ s'
  le_one : (s' : ℝ) ≤ 1
  meas : ∀ t, sIn ≤ t → Measurable[ℱ t] (H t)
  herm : ∀ t ω, (H t ω).IsHermitian
  formula : ∀ t ω, sIn ≤ t → H t ω = H sIn ω +
    ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι
  cont : ∀ ω, Continuous fun t => H t ω
  adapt₁ : StronglyAdapted ℱ g₁
  adapt₂ : StronglyAdapted ℱ g₂
  cont₁ : ∀ ω, ContinuousOn (fun t => g₁ t ω) (Icc sIn (σ ω))
  cont₂ : ∀ ω, ContinuousOn (fun t => g₂ t ω) (Icc sIn (σ ω))
  branch : ∀ ω t, sIn ≤ t → t ≤ σ ω → ∀ zg ∈ [(z₁, g₁), (z₂, g₂)],
    (if 0 < zg.1.im then IsUpperSolution (H t ω) (walkMatrix c Λ) t zg.1 (zg.2 t ω)
      else IsPositiveBranch (H t ω) (walkMatrix c Λ) t zg.1.re (zg.2 t ω)) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix c Λ) t zg.1 (zg.2 t ω))
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t zg.1 (zg.2 t ω)) * cplx (walkMatrix c Λ)))
  unit : ∀ ω t, sIn ≤ t → t ≤ σ ω →
    IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix c Λ) t z₁ (g₁ t ω))
      (sideRes (H t ω) (walkMatrix c Λ) t l z₂ (g₂ t ω)) * cplx (walkMatrix c Λ)))

/-- The data `(H, g₁, g₂)` from `s_in` on, zero before. -/
noncomputable def stData (sIn : ℝ≥0) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ)
    (t : ℝ≥0) (ω : Ω) : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ) :=
  if sIn ≤ t then (Matrix.of.symm (H t ω), g₁ t ω, g₂ t ω) else 0

/-- The two resolvents read from the data. -/
noncomputable def resPair (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) (t : ℝ≥0)
    (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (shiftedResolvent (Matrix.of D.1) S t z₁ D.2.1, sideRes (Matrix.of D.1) S t l z₂ D.2.2)

lemma measM_resPair (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) :
    MeasM (fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) => (resPair S z₁ z₂ l a.1 a.2).1) ∧
    MeasM (fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) => (resPair S z₁ z₂ l a.1 a.2).2) := by
  have hH : MeasM fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) => Matrix.of a.2.1 :=
    fun i j => ((measurable_fst.comp measurable_snd).eval (a := i)).eval (a := j)
  have hs : Measurable fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) => ((a.1 : ℝ≥0) : ℝ) :=
    measurable_fst.coe_nnreal_real
  exact ⟨measM_shiftedResolvent S hH hs z₁ (measurable_fst.comp (measurable_snd.comp measurable_snd)),
    measM_sideRes S hH hs l z₂ (measurable_snd.comp (measurable_snd.comp measurable_snd))⟩

variable {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

lemma StateHyp.adapted_data (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) : StronglyAdapted ℱ (stData sIn H g₁ g₂) := by
  intro t
  by_cases ht : sIn ≤ t
  · have e : stData sIn H g₁ g₂ t = fun ω => (Matrix.of.symm (H t ω), g₁ t ω, g₂ t ω) := funext fun ω => ite_eq_left ht
    rw [e]
    have hH : Measurable[ℱ t] fun ω => Matrix.of.symm (H t ω) := h.meas t ht
    exact (hH.prodMk ((h.adapt₁ t).measurable.prodMk (h.adapt₂ t).measurable)).stronglyMeasurable
  · have e : stData sIn H g₁ g₂ t = fun _ => 0 := funext fun ω => ite_eq_right ht
    rw [e]
    exact stronglyMeasurable_const

lemma StateHyp.cont_data (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (ω : Ω) :
    ContinuousOn (fun t => stData sIn H g₁ g₂ t ω) (Icc sIn (σ ω)) := by
  have hH : Continuous fun t => Matrix.of.symm (H t ω) := h.cont ω
  refine (hH.continuousOn.prodMk ((h.cont₁ ω).prodMk (h.cont₂ ω))).congr fun t ht => ?_
  exact ite_eq_left ht.1

lemma stData_eq {t : ℝ≥0} (ht : sIn ≤ t) (ω : Ω) :
    stData sIn H g₁ g₂ t ω = (Matrix.of.symm (H t ω), g₁ t ω, g₂ t ω) := ite_eq_left ht

/-- On the branch the shifted argument is invertible and the trace of the resolvent is the trace field. -/
lemma branch_facts {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hz : 0 ≤ z.im) (h : if 0 < z.im then IsUpperSolution H S t z g else IsPositiveBranch H S t z.re g) :
    IsUnit (shiftedArg H S t z g) ∧ siteTraces (shiftedResolvent H S t z g) = g := by
  by_cases hp : 0 < z.im
  · rw [ite_eq_left hp] at h
    exact ⟨h.2.1.1, funext fun x => (h.2.1.2 x).symm⟩
  · rw [ite_eq_right hp] at h
    have hz0 : z.im = 0 := le_antisymm (not_lt.1 hp) hz
    have e := QD.Lib.BranchMeasurable.re_ofReal_eq hz0
    have hs := h.2.1
    rw [e] at hs
    exact ⟨hs.1, funext fun x => (hs.2 x).symm⟩

end QD.Lib.FContState
