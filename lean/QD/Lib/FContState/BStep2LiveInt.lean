module

public import QD.Lib.FContState.BStep1Grp

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 2: the root drifts of `Φ(p)` are integrable along every path

proof of Proposition 11.5. The zero sums of a group increment (`groupIncrement_zeroSums_off`) pass the row and column
sums through the time integral of the drift, which needs each entry of the root contributions, cut at `σ`, to be interval
integrable. Under `StateHyp` the coefficients of the state are continuous on `[s_in, σ]` and `Φ` is `C²` along the path, so the
root contributions `itoRootDrift` are continuous there (`StateHyp.rootDrift_intervalIntegrable`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- **The root contributions to the drift of `Φ(p)`, cut at `σ`, are interval integrable along every path.** -/
theorem StateHyp.rootDrift_intervalIntegrable (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) (hz₁ : 0 ≤ z₁.im)
    (hz₂ : 0 ≤ z₂.im) (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ)
    (hΦ : ∀ ω t, sIn ≤ t → t ≤ σ ω → ContDiffAt ℝ 2 Φ (M7.contPoint (walkMatrix c Λ) t s'
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t z₁ (g₁ t ω)) (sideRes (H t ω) (walkMatrix c Λ) t l z₂ (g₂ t ω))))
    (ω : Ω) (t : ℝ≥0) (ht : sIn ≤ t) (r : Root Λ) (x y : Λ) :
    let S := walkMatrix c Λ
    let G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => shiftedResolvent (H u ω) S u z₁ (g₁ u ω)
    let G₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => sideRes (H u ω) S u l z₂ (g₂ u ω)
    IntervalIntegrable (fun u : ℝ => (if u.toNNReal ≤ σ ω then
      (Matrix.of (M7.itoRootDrift Φ (M7.contPoint S u.toNNReal s' (G₁ u.toNNReal) (G₂ u.toNNReal))
        (M7.contPointRootDrift S u.toNNReal s' (G₁ u.toNNReal) (G₂ u.toNNReal) r) (M7.directionSet r)
        (fun ι => M7.contPointNoise S u.toNNReal s' (G₁ u.toNNReal) (G₂ u.toNNReal) ι)) : Matrix Λ Λ ℂ) else 0) x y)
      volume sIn t := by
  intro S G₁ G₂
  have hC := h.continuousOn_coeffs hz₁ hz₂ ω
  have hD : ContinuousOn (fun u : ℝ≥0 => M7.itoRootDrift Φ (M7.contPoint S u s' (G₁ u) (G₂ u))
      (M7.contPointRootDrift S u s' (G₁ u) (G₂ u) r) (M7.directionSet r)
      (fun ι => M7.contPointNoise S u s' (G₁ u) (G₂ u) ι) x y) (Icc sIn (σ ω)) :=
    (continuous_apply y).comp_continuousOn ((continuous_apply x).comp_continuousOn
      (QD.Lib.CoeffContinuity.continuousOn_itoRootDrift (M7.directionSet r) (fun u hu => hΦ ω u hu.1 hu.2) hC.1
        (hC.2.2 r) hC.2.1))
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

end QD.Lib.FContState
