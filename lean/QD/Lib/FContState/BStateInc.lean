module

public import QD.Lib.FContState.BItoC
public import QD.Lib.FContState.BState
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: increments of a `C²` function of the state

§11.2. Under `StateHyp`, for `Φ` `C²` on an open set containing the path of the state
`p_t = QD.M7.contPoint S t s' G₁ G₂`, `Φ(p_t) - Φ(p_{s_in})` is the increment over all roots, up to `σ`, with noise
`QD.M7.itoNoise Φ` and root drifts `QD.M7.itoRootDrift Φ` (`StateHyp.exists_inc`): `exists_groupIncrement_univ` applied to the
state stopped at `σ` (`stPoint`), with `StateHyp.exists_state`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- Group increments only see their coefficients on the live interval. -/
lemma groupIncrement_congr {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {𝒮 : Finset (Root Λ)} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {α β : Type*} {N N' : CubeDirection Λ M → ℝ≥0 → Ω → Matrix α β ℂ}
    {D D' I : ℝ≥0 → Ω → Matrix α β ℂ} (hN : ∀ ι t ω, sIn < t → t ≤ σ ω → N ι t ω = N' ι t ω)
    (hD : ∀ t ω, sIn ≤ t → t ≤ σ ω → D t ω = D' t ω) (h : M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ N D I) :
    M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ N' D' I := by
  obtain ⟨Mart, hM, hI⟩ := h
  refine ⟨Mart, ?_, fun t ω ht => ?_⟩
  · have e : (fun ι t ω => if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0) =
        fun ι t ω => if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N' ι t ω else 0 := by
      funext ι t ω
      by_cases hl : ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω
      · rw [ite_eq_left hl, ite_eq_left hl, hN ι t ω hl.2.1 hl.2.2]
      · rw [ite_eq_right hl, ite_eq_right hl]
    rw [← e]
    exact hM
  · rw [hI t ω ht]
    congr 1
    unfold M3.matTimeIntegral
    congr 1
    funext i j
    unfold timeIntegral
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hu
    have hsu : sIn ≤ u.toNNReal := by simpa using Real.toNNReal_le_toNNReal hu.1
    by_cases hl : u.toNNReal ≤ σ ω
    · simp only [ite_eq_left hl, hD _ ω hsu hl]
    · simp only [ite_eq_right hl]

variable {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- The state as a function of the time and the data. -/
noncomputable def stMap (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) (s' t : ℝ≥0)
    (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  M7.contPoint S t s' (resPair S z₁ z₂ l t D).1 (resPair S z₁ z₂ l t D).2

/-- The state, read on the data stopped at `σ`. -/
noncomputable def stPoint (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) (sIn s' : ℝ≥0) (σ : Ω → ℝ≥0)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) :
    (Λ → ℂ) × (Λ → Λ → ℂ) :=
  stMap S z₁ z₂ l s' t (if sIn ≤ t then stData sIn H g₁ g₂ (min t (σ ω)) ω else 0)

lemma measurable_stMap (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (l : Bool) (s' : ℝ≥0) :
    Measurable (Function.uncurry (stMap (M := M) S z₁ z₂ l s')) := by
  have hm := measM_resPair S z₁ z₂ l (M := M)
  exact measurable_contPoint' measurable_fst.coe_nnreal_real hm.1 hm.2 s'

lemma stPoint_eq {S : Matrix Λ Λ ℝ} {t : ℝ≥0} {ω : Ω} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) :
    stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω =
      M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) := by
  unfold stPoint
  rw [ite_eq_left h1, min_eq_left h2, stData_eq h1]
  rfl

lemma StateHyp.progressive_stPoint (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (S : Matrix Λ Λ ℝ) :
    IsStronglyProgressive ℱ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂) :=
  progressive_comp_stopped h.adapted_data h.stopT h.le_stop h.cont_data (measurable_stMap S z₁ z₂ l s')

/-- The derivative of `Φ` along the state, applied to the noise, is progressive on `(s_in, σ]`. -/
lemma StateHyp.progressive_dnoise (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂)
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) (ι : CubeDirection Λ M) :
    let S := walkMatrix c Λ
    IsStronglyProgressive ℱ (fun s ω => if sIn < s ∧ s ≤ σ ω then fderiv ℝ Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ s ω)
      (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι)
        else 0) := by
  intro S
  have hm := measM_resPair S z₁ z₂ l (M := M)
  have hq : Measurable (Function.uncurry fun (t : ℝ≥0) (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) =>
      M7.contPointNoise S t s' (resPair S z₁ z₂ l t D).1 (resPair S z₁ z₂ l t D).2 ι) :=
    measurable_contPointNoise' measurable_fst.coe_nnreal_real hm.1 hm.2 s' ι
  have hL : Measurable fun a : ℝ≥0 × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) =>
      fderiv ℝ Φ (stMap S z₁ z₂ l s' a.1 a.2) :=
    (measurable_fderiv ℝ Φ).comp (measurable_stMap S z₁ z₂ l s')
  have hΨ : Measurable (Function.uncurry fun (t : ℝ≥0) (D : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) × (Λ → ℂ)) =>
      fderiv ℝ Φ (stMap S z₁ z₂ l s' t D)
        (M7.contPointNoise S t s' (resPair S z₁ z₂ l t D).1 (resPair S z₁ z₂ l t D).2 ι)) :=
    Continuous.measurable2 (α := ((Λ → ℂ) × (Λ → Λ → ℂ)) →L[ℝ] (Λ → Λ → ℂ)) (β := (Λ → ℂ) × (Λ → Λ → ℂ))
      (c := fun L v => L v) isBoundedBilinearMap_apply.continuous hL hq
  have hp := progressive_cut h.adapted_data h.stopT h.le_stop h.cont_data hΨ
  refine (congrArg (IsStronglyProgressive ℱ) (funext fun s => funext fun ω => ?_)).mp hp
  by_cases hl : sIn < s ∧ s ≤ σ ω
  · rw [ite_eq_left hl, ite_eq_left hl, stPoint_eq hl.1.le hl.2]
    simp only [stData_eq hl.1.le]
    rfl
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- **Increments of `Φ(p)`** for `Φ` `C²` near the path of the state (Itô's formula, proof of Lemma
11.3). -/
theorem StateHyp.exists_inc (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt)
    (hIE : QD.ItoIntegralExists.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz₁ : z₁.re ∈ Icc a b) (hz₂ : z₂.re ∈ Icc a b) (h0 : 0 ≤ z₁.im) (h1 : z₁.im ≤ 1) (him : z₂.im = z₁.im)
    {P : Measure Ω} (hW : IsBrownianFamily P ℱ W) (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂)
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) {U : Set ((Λ → ℂ) × (Λ → Λ → ℂ))} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hpU : ∀ ω t, sIn ≤ t → t ≤ σ ω → M7.contPoint (walkMatrix c Λ) t s'
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t z₁ (g₁ t ω)) (sideRes (H t ω) (walkMatrix c Λ) t l z₂ (g₂ t ω)) ∈ U) :
    let S := walkMatrix c Λ
    ∃ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) Finset.univ sIn σ
        (fun ι t ω => Matrix.of (M7.itoNoise Φ
          (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
          (M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)))
        (fun t ω => ∑ r : Root Λ, Matrix.of (M7.itoRootDrift Φ
          (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
          (M7.contPointRootDrift S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) r)
          (M7.directionSet r)
          (fun ι => M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
            (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι))) I ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        I t ω = Matrix.of (Φ (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
            (sideRes (H t ω) S t l z₂ (g₂ t ω)))) -
          Matrix.of (Φ (M7.contPoint S sIn s' (shiftedResolvent (H sIn ω) S sIn z₁ (g₁ sIn ω))
            (sideRes (H sIn ω) S sIn l z₂ (g₂ sIn ω)))) := by
  intro S
  have hz2 : 0 ≤ z₂.im := him ▸ h0
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨N, hN, hd⟩ := h.exists_state hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₁ hz₂ h0 h1 him hW
  have hC := h.continuousOn_coeffs h0 hz2
  have hqc : ∀ ω ι, ContinuousOn (fun t : ℝ≥0 => M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
      (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι) (Icc sIn (σ ω)) := fun ω ι => (hC ω).2.1 ι
  have hdc : ∀ ω q, ContinuousOn (fun t : ℝ≥0 => M7.contPointRootDrift S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
      (sideRes (H t ω) S t l z₂ (g₂ t ω)) q) (Icc sIn (σ ω)) := fun ω q => (hC ω).2.2 q
  have hcc : ∀ ω, ContinuousOn (fun t : ℝ≥0 => M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
      (sideRes (H t ω) S t l z₂ (g₂ t ω))) (Icc sIn (σ ω)) := fun ω => (hC ω).1
  clear hC
  have hΦa : ∀ ω t, t ∈ Icc sIn (σ ω) → ContDiffAt ℝ 2 Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω) := fun ω t ht => by
    rw [stPoint_eq ht.1 ht.2]
    exact hΦ.contDiffAt (hU.mem_nhds (hpU ω t ht.1 ht.2))
  have hpc : ∀ ω, ContinuousOn (fun t => stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω) (Icc sIn (σ ω)) := fun ω =>
    (hcc ω).congr fun t ht => stPoint_eq ht.1 ht.2
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ σ ω →
      IntervalIntegrable (fun r : ℝ => ∑ q : Root Λ, M7.contPointRootDrift S r.toNNReal s'
        (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z₁ (g₁ r.toNNReal ω))
        (sideRes (H r.toNNReal ω) S r.toNNReal l z₂ (g₂ r.toNNReal ω)) q) volume sIn t ∧
      stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω = stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => ∑ q : Root Λ, M7.contPointRootDrift S s s'
        (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) q) sIn t ∧ stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω ∈ U := by
    filter_upwards [hd] with ω hω t ht1 ht2
    refine ⟨(hω t ht1 ht2).1, ?_, ?_⟩
    · rw [stPoint_eq ht1 ht2, stPoint_eq le_rfl (h.le_stop ω)]
      exact (hω t ht1 ht2).2
    · rw [stPoint_eq ht1 ht2]
      exact hpU ω t ht1 ht2
  have hBs : ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0), IntervalIntegrable (fun s : ℝ =>
      ‖(if sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω then fderiv ℝ Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ s.toNNReal ω)
        (M7.contPointNoise S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)) ι) else 0)‖ ^ 2) volume 0 t := by
    refine ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq (T := σ ω) (f := fun s =>
      fderiv ℝ Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ s ω) (M7.contPointNoise S s s'
        (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι)) ?_ 0 t
    have h1' : ContinuousOn (fun s => fderiv ℝ Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ s ω)) (Icc sIn (σ ω)) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun t => stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ t ω)
        ((hΦa ω s hs).continuousAt_fderiv two_ne_zero) (hpc ω s hs)
    exact h1'.clm_apply (hqc ω ι)
  have hDΦ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → t ≤ σ ω → IntervalIntegrable (fun r : ℝ =>
      ∑ q : Root Λ, M7.itoRootDrift Φ (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂ r.toNNReal ω) (M7.contPointRootDrift S r.toNNReal s'
        (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z₁ (g₁ r.toNNReal ω))
        (sideRes (H r.toNNReal ω) S r.toNNReal l z₂ (g₂ r.toNNReal ω)) q) (M7.directionSet q)
        (fun ι => M7.contPointNoise S r.toNNReal s'
          (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z₁ (g₁ r.toNNReal ω))
          (sideRes (H r.toNNReal ω) S r.toNNReal l z₂ (g₂ r.toNNReal ω)) ι)) volume sIn t :=
    ae_of_all _ fun ω t ht1 ht2 => intervalIntegrable_of_continuousOn (continuousOn_finsetSum _ fun q _ =>
      QD.Lib.CoeffContinuity.continuousOn_itoRootDrift (M7.directionSet q) (hΦa ω) (hpc ω) (hdc ω q)
        (hqc ω)) ht1 ht2
  have hI0 := exists_groupIncrement_univ hIF hIE hWc Φ hU hΦ sIn σ h.stopT (stPoint S z₁ z₂ l sIn s' σ H g₁ g₂)
    (fun ι t ω => M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)
    (fun r t ω => M7.contPointRootDrift S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
      (sideRes (H t ω) S t l z₂ (g₂ t ω)) r) N
    (h.progressive_stPoint S) hN h.le_stop hdec (h.progressive_dnoise Φ) hBs hDΦ
  obtain ⟨I, hI, hIeq⟩ := hI0
  refine ⟨I, groupIncrement_congr (fun ι t ω h1 h2 => ?_) (fun t ω h1 h2 => ?_) hI, ?_⟩
  · simp only [stPoint_eq h1.le h2]
  · simp only [stPoint_eq h1 h2]
  · filter_upwards [hIeq] with ω hω t ht1 ht2
    rw [hω t ht1 ht2, stPoint_eq ht1 ht2, stPoint_eq le_rfl (h.le_stop ω)]

end QD.Lib.FContState
