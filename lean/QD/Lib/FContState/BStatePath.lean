module

public import QD.Lib.ContinuationMap
public import QD.Lib.FContState.BStateHyp

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the state `(v, 𝒴)` along the path up to the stop

§11.2. Under `StateHyp`, at each live time the shifted arguments and the inverses of the coefficients
are invertible (`StateHyp.live`), the two resolvents are continuous up to `σ` (`StateHyp.continuousOn_res`), hence so are the
state, its noise and its root drifts (`StateHyp.continuousOn_coeffs`), and the noise of the state cut to `(s_in, σ]` is
progressive and square integrable (`StateHyp.progressive_noise`, `StateHyp.sq_noise`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement QD.Lib.CoeffContinuity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- The facts at one live time. -/
lemma StateHyp.live (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im) {ω : Ω}
    {t : ℝ≥0} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) :
    let S := walkMatrix c Λ
    let G₁ := shiftedResolvent (H t ω) S t z₁ (g₁ t ω)
    let G₂ := sideRes (H t ω) S t l z₂ (g₂ t ω)
    IsUnit (shiftedArg (H t ω) S t z₁ (g₁ t ω)) ∧ siteTraces G₁ = g₁ t ω ∧
    IsUnit (shiftedArg (H t ω) S t z₂ (g₂ t ω)) ∧ siteTraces (shiftedResolvent (H t ω) S t z₂ (g₂ t ω)) = g₂ t ω ∧
    G₂ = (if l then (shiftedResolvent (H t ω) S t z₂ (g₂ t ω))ᴴ else shiftedResolvent (H t ω) S t z₂ (g₂ t ω)) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)) ∧
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)) ∧
    IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)) ∧
    IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂)) := by
  intro S G₁ G₂
  obtain ⟨hb₁, hu₁⟩ := h.branch ω t h1 h2 (z₁, g₁) (by simp)
  obtain ⟨hb₂, hu₂⟩ := h.branch ω t h1 h2 (z₂, g₂) (by simp)
  obtain ⟨ha₁, ht₁⟩ := branch_facts hz₁ hb₁
  obtain ⟨ha₂, ht₂⟩ := branch_facts hz₂ hb₂
  have hG₂ : G₂ = if l then (shiftedResolvent (H t ω) S t z₂ (g₂ t ω))ᴴ else shiftedResolvent (H t ω) S t z₂ (g₂ t ω) :=
    sideRes_eq (h.herm t ω) S t l z₂ (g₂ t ω)
  have hu₂' : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)) := by
    rw [hG₂]
    cases l
    · exact hu₂
    · exact QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose S _ hu₂
  have hl := h.unit ω t h1 h2
  exact ⟨ha₁, ht₁, ha₂, ht₂, hG₂, hu₁, hu₂', hl, (QD.Lib.ContinuationMap.continuation_swap S _ _ hl).1⟩

/-- The two resolvents are continuous up to the stop. -/
lemma StateHyp.continuousOn_res (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im)
    (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 => shiftedResolvent (H t ω) (walkMatrix c Λ) t z₁ (g₁ t ω)) (Icc sIn (σ ω)) ∧
    ContinuousOn (fun t : ℝ≥0 => sideRes (H t ω) (walkMatrix c Λ) t l z₂ (g₂ t ω)) (Icc sIn (σ ω)) := by
  have hs : ContinuousOn (fun t : ℝ≥0 => (t : ℝ)) (Icc sIn (σ ω)) := NNReal.continuous_coe.continuousOn
  have hc₁ := continuousOn_shiftedResolvent (walkMatrix c Λ) z₁ (h.cont ω).continuousOn (h.cont₁ ω) hs
    fun t ht => (h.live hz₁ hz₂ ht.1 ht.2).1
  have hc₂ := continuousOn_shiftedResolvent (walkMatrix c Λ) z₂ (h.cont ω).continuousOn (h.cont₂ ω) hs
    fun t ht => (h.live hz₁ hz₂ ht.1 ht.2).2.2.1
  refine ⟨hc₁, ?_⟩
  have hc : ContinuousOn (fun t : ℝ≥0 => if l then (shiftedResolvent (H t ω) (walkMatrix c Λ) t z₂ (g₂ t ω))ᴴ
      else shiftedResolvent (H t ω) (walkMatrix c Λ) t z₂ (g₂ t ω)) (Icc sIn (σ ω)) := by
    cases l
    · exact hc₂
    · exact continuousOn_conjTranspose hc₂
  exact hc.congr fun t ht => (h.live hz₁ hz₂ ht.1 ht.2).2.2.2.2.1

/-- The state, its noise and its root drifts are continuous up to the stop. -/
lemma StateHyp.continuousOn_coeffs (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (hz₁ : 0 ≤ z₁.im)
    (hz₂ : 0 ≤ z₂.im) (ω : Ω) :
    let S := walkMatrix c Λ
    let G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t => shiftedResolvent (H t ω) S t z₁ (g₁ t ω)
    let G₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t => sideRes (H t ω) S t l z₂ (g₂ t ω)
    ContinuousOn (fun t : ℝ≥0 => M7.contPoint S t s' (G₁ t) (G₂ t)) (Icc sIn (σ ω)) ∧
    (∀ ι, ContinuousOn (fun t : ℝ≥0 => M7.contPointNoise S t s' (G₁ t) (G₂ t) ι) (Icc sIn (σ ω))) ∧
    ∀ b, ContinuousOn (fun t : ℝ≥0 => M7.contPointRootDrift S t s' (G₁ t) (G₂ t) b) (Icc sIn (σ ω)) := by
  intro S G₁ G₂
  have hs : ContinuousOn (fun t : ℝ≥0 => (t : ℝ)) (Icc sIn (σ ω)) := NNReal.continuous_coe.continuousOn
  obtain ⟨hc₁, hc₂⟩ := h.continuousOn_res hz₁ hz₂ ω
  have L := fun t (ht : t ∈ Icc sIn (σ ω)) => h.live hz₁ hz₂ ht.1 ht.2
  have h₁ := fun t ht => (L t ht).2.2.2.2.2.1
  have h₂ := fun t ht => (L t ht).2.2.2.2.2.2.1
  have hl := fun t ht => (L t ht).2.2.2.2.2.2.2.1
  have hr := fun t ht => (L t ht).2.2.2.2.2.2.2.2
  exact ⟨continuousOn_contPoint hs hc₁ hc₂ hl hr, fun ι => continuousOn_contPointNoise hs hc₁ hc₂ h₁ h₂ hl hr ι,
    fun b => continuousOn_contPointRootDrift hs hc₁ hc₂ h₁ h₂ hl hr b⟩

/-- **The noise of the state cut to `(s_in, σ]` is progressive.** -/
lemma StateHyp.progressive_noise (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (ι : CubeDirection Λ M) :
    IsStronglyProgressive ℱ (fun s ω => if sIn < s ∧ s ≤ σ ω then
      M7.contPointNoise (walkMatrix c Λ) s s' (shiftedResolvent (H s ω) (walkMatrix c Λ) s z₁ (g₁ s ω))
        (sideRes (H s ω) (walkMatrix c Λ) s l z₂ (g₂ s ω)) ι else 0) := by
  have hm := measM_resPair (walkMatrix c Λ) z₁ z₂ l (M := M)
  have hΨ : Measurable (Function.uncurry fun (t : ℝ≥0) (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) =>
      M7.contPointNoise (walkMatrix c Λ) t s' (resPair (walkMatrix c Λ) z₁ z₂ l t D).1
        (resPair (walkMatrix c Λ) z₁ z₂ l t D).2 ι) :=
    measurable_contPointNoise' measurable_fst.coe_nnreal_real hm.1 hm.2 s' ι
  have hp := progressive_cut h.adapted_data h.stopT h.le_stop h.cont_data hΨ
  refine (congrArg (IsStronglyProgressive ℱ) (funext fun s => funext fun ω => ?_)).mp hp
  by_cases hs : sIn < s ∧ s ≤ σ ω
  · rw [ite_eq_left hs, ite_eq_left hs, stData_eq hs.1.le]
    rfl
  · rw [ite_eq_right hs, ite_eq_right hs]

end QD.Lib.FContState
