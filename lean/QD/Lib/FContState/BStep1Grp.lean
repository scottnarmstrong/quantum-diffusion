module

public import QD.Lib.FContState.BStateInc
public import QD.Lib.FContState.BGroups

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Steps 1–2: increments of a `C²` function of the state over the groups of a partition of the roots

proof of Proposition 11.5 ("The exact integrated increment `Y` of a centered matrix on one group of roots"). Under
`StateHyp`, for `Φ` `C²` near the path of the state and a partition `grp` of the roots, there are increment processes over the
groups (`QD.M3.IsGroupIncrement`, the coefficients of `Φ(p)` restricted to the roots of the group) whose sum is, up to `σ`,
`Φ(p_t) - Φ(p_{s_in})` (`StateHyp.exists_inc_groups`): `StateHyp.exists_inc` split by `exists_groupIncrements`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- The noise of `Φ(p)` cut to `(s_in, σ]` is progressive. -/
lemma StateHyp.progressive_itoNoise (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂)
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) (ι : CubeDirection Λ M) :
    let S := walkMatrix c Λ
    IsStronglyProgressive ℱ (fun t ω => (show Λ → Λ → ℂ from if sIn < t ∧ t ≤ σ ω then
      (Matrix.of (M7.itoNoise Φ
        (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
        (M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)) :
          Matrix Λ Λ ℂ) else 0)) := by
  intro S
  refine (congrArg (IsStronglyProgressive ℱ) (funext fun t => funext fun ω => ?_)).mp (h.progressive_dnoise Φ ι)
  by_cases hl : sIn < t ∧ t ≤ σ ω
  · rw [ite_eq_left hl, stPoint_eq hl.1.le hl.2]
    exact (ite_eq_left hl).symm
  · rw [ite_eq_right hl]
    exact (ite_eq_right hl).symm

/-- **Increments of `Φ(p)` over the groups of a partition of the roots**, adding up to `Φ(p_t) - Φ(p_{s_in})`. -/
theorem StateHyp.exists_inc_groups (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt)
    (hIE : QD.ItoIntegralExists.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz₁ : z₁.re ∈ Icc a b) (hz₂ : z₂.re ∈ Icc a b) (h0 : 0 ≤ z₁.im) (h1 : z₁.im ≤ 1) (him : z₂.im = z₁.im)
    {P : Measure Ω} (hW : IsBrownianFamily P ℱ W) (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂)
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) {U : Set ((Λ → ℂ) × (Λ → Λ → ℂ))} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hpU : ∀ ω t, sIn ≤ t → t ≤ σ ω → M7.contPoint (walkMatrix c Λ) t s'
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t z₁ (g₁ t ω)) (sideRes (H t ω) (walkMatrix c Λ) t l z₂ (g₂ t ω)) ∈ U)
    {K : Type} [Fintype K] [DecidableEq K] (grp : Root Λ → K) :
    let S := walkMatrix c Λ
    ∃ I : K → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      (∀ k, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) (Finset.univ.filter (grp · = k)) sIn σ
        (fun ι t ω => Matrix.of (M7.itoNoise Φ
          (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
          (M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)))
        (fun t ω => ∑ r ∈ Finset.univ.filter (grp · = k), Matrix.of (M7.itoRootDrift Φ
          (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
          (M7.contPointRootDrift S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) r)
          (M7.directionSet r)
          (fun ι => M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
            (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι))) (I k)) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        ∑ k, I k t ω = Matrix.of (Φ (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
            (sideRes (H t ω) S t l z₂ (g₂ t ω)))) -
          Matrix.of (Φ (M7.contPoint S sIn s' (shiftedResolvent (H sIn ω) S sIn z₁ (g₁ sIn ω))
            (sideRes (H sIn ω) S sIn l z₂ (g₂ sIn ω)))) := by
  intro S
  have hz2 : 0 ≤ z₂.im := him ▸ h0
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨Iu, hIu, hIeq⟩ := h.exists_inc hIF hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₁ hz₂ h0 h1 him hW Φ hU
    hΦ hpU
  have hC := h.continuousOn_coeffs h0 hz2
  have hΦa : ∀ ω t, t ∈ Icc sIn (σ ω) → ContDiffAt ℝ 2 Φ (M7.contPoint S t s'
      (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω))) := fun ω t ht =>
    hΦ.contDiffAt (hU.mem_nhds (hpU ω t ht.1 ht.2))
  have hBs : ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0), IntervalIntegrable (fun s : ℝ =>
      ‖(show Λ → Λ → ℂ from if sIn < s.toNNReal ∧ s.toNNReal ≤ σ ω then (Matrix.of (M7.itoNoise Φ
        (M7.contPoint S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)))
        (M7.contPointNoise S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)) ι)) : Matrix Λ Λ ℂ) else 0)‖ ^ 2)
      volume 0 t := by
    refine ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq (T := σ ω) (f := fun s : ℝ≥0 =>
      fderiv ℝ Φ (M7.contPoint S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)))
        (M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι))
      ?_ 0 t
    have h1' : ContinuousOn (fun s : ℝ≥0 => fderiv ℝ Φ (M7.contPoint S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω))
        (sideRes (H s ω) S s l z₂ (g₂ s ω)))) (Icc sIn (σ ω)) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ≥0 => M7.contPoint S t s'
        (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
        ((hΦa ω s hs).continuousAt_fderiv two_ne_zero) ((hC ω).1 s hs)
    exact h1'.clm_apply ((hC ω).2.1 ι)
  have hDi : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → ∀ r x y, IntervalIntegrable (fun s : ℝ => (if s.toNNReal ≤ σ ω then
      (Matrix.of (M7.itoRootDrift Φ
        (M7.contPoint S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)))
        (M7.contPointRootDrift S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)) r) (M7.directionSet r)
        (fun ι => M7.contPointNoise S s.toNNReal s' (shiftedResolvent (H s.toNNReal ω) S s.toNNReal z₁ (g₁ s.toNNReal ω))
          (sideRes (H s.toNNReal ω) S s.toNNReal l z₂ (g₂ s.toNNReal ω)) ι)) : Matrix Λ Λ ℂ) else 0) x y)
      volume sIn t := by
    refine ae_of_all _ fun ω t ht r x y => ?_
    have hD : ContinuousOn (fun s : ℝ≥0 => M7.itoRootDrift Φ
        (M7.contPoint S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)))
        (M7.contPointRootDrift S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) r)
        (M7.directionSet r) (fun ι => M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω))
          (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι) x y) (Icc sIn (σ ω)) :=
      (continuous_apply y).comp_continuousOn ((continuous_apply x).comp_continuousOn
        (QD.Lib.CoeffContinuity.continuousOn_itoRootDrift (M7.directionSet r) (hΦa ω) (hC ω).1 ((hC ω).2.2 r)
          ((hC ω).2.1)))
    have hcut := intervalIntegrable_cut (intervalIntegrable_of_continuousOn hD (h.le_stop ω) le_rfl) t
    refine hcut.congr fun u hu => ?_
    rw [uIoc_of_le (NNReal.coe_le_coe.2 ht)] at hu
    have hsu : sIn ≤ u.toNNReal := by
      have := Real.toNNReal_le_toNNReal hu.1.le
      simpa using this
    by_cases hl : u.toNNReal ≤ σ ω
    · simp only [hsu, hl, and_self, ite_true]
      rfl
    · simp only [hl, and_false, ite_false]
      rfl
  obtain ⟨I, hI, hsum⟩ := exists_groupIncrements hIE hWc grp
    (N := fun ι t ω => Matrix.of (M7.itoNoise Φ
      (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
      (M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)))
    (Dr := fun r t ω => Matrix.of (M7.itoRootDrift Φ
      (M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)))
      (M7.contPointRootDrift S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) r)
      (M7.directionSet r)
      (fun ι => M7.contPointNoise S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
        (sideRes (H t ω) S t l z₂ (g₂ t ω)) ι)))
    (fun ι => h.progressive_itoNoise Φ ι) hBs hDi hIu
  refine ⟨I, hI, ?_⟩
  filter_upwards [hIeq, hsum] with ω h1 h2 t ht1 ht2
  rw [h2 t ht1, h1 t ht1 ht2]

end QD.Lib.FContState
