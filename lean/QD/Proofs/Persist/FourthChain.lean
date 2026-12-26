module

public import QD.Proofs.Persist.FourthPiece
public import QD.Proofs.Persist.ChainWindow

/-!
# Persistence: the fourth-power test across all the pieces

Proposition 8.11 (Step 2, (8.32) for the fourth-power test) and
`QD.Persist.chain_window` on `[s_in, s_fin]` with the pieces of `QD.Persist.Setup.fourth_piece`, at a deterministic test vector
`ψ` (a net point, `QD.Persist.net_fourth`): outside an event of conditional probability `(|T| + 1) · 2 exp(-x²/(16V))`, at every
`t ≤ s_ex` the normalized test `Y_t = φ(ori G_t, ψ)/(c_n ξ_t)` satisfies
`Y_t ≤ (ξ_{s_in}/ξ_t) Y_{s_in} + (1/16)(1 - ξ_{s_in}/ξ_t) + K ∫_{s_in}^t h² + 2x(|T| + 1) + ∑_{u ∈ T, u ≤ t} |Y_u - Y^-_u|`,
`Y^-_u` the value before the jump at a correction. The fourth-power test does not depend on `k`, so the window is all of
`[s_in, s_fin]`. The positivity and monotonicity of the deterministic factor `ξ` are hypotheses (`M4RatesClaim`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- `T` lies in `(s_in, s_fin]`, so it is its own window. -/
lemma Setup.filter_T (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre) :
    (T.filter fun u => sIn < u ∧ u ≤ sFin) = T :=
  Finset.filter_true_of_mem fun u hu => hS.hpath.1 u hu

/-- `h²` is integrable on `[s₁, w] ⊆ [s_in, s_fin]`. -/
lemma Setup.intervalIntegrable_hsq (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd
      further T qmax P ℱ W H₀ g₀ H' Hpre g gpre) {s₁ w : ℝ} (hsw : s₁ ≤ w) (hw : w ≤ sFin) :
    IntervalIntegrable (fun s => heightLength (1 - s) η ^ 2) volume s₁ w := by
  refine ContinuousOn.intervalIntegrable (((continuousOn_heightLength (hS.pos_of_le hw)).mono fun s hs => ?_).pow 2)
  rw [uIcc_of_le hsw] at hs
  exact hs.2

/-- **The fourth-power test across all the pieces.** -/
theorem Setup.fourth_chain (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) (hsIF : sIn < sFin)
    (adj : Bool) (x₀ : Λ) (ψ : Fin M → ℂ) {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {B Bv v : ℝ → ℝ} {K V x : ℝ}
    (hK0 : 0 ≤ K) (hV0 : 0 < V) (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let U : Ω → ℝ := fun ω => M4.testU (G₀ ω) x₀ ψ
    let cn : Ω → ℝ := fun ω => fourthCn cont (U ω)
    let ξ : ℝ → ℝ := fun u => fourthXi cont L (hdf u) (hf u)
    let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Fin M → ℂ) → ℝ := fun q =>
      ∑ y, M3.columnWeight (Matrix.of q.1) x₀ q.2 y ^ 2
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (G t ω), ψ) / (cn ω * ξ t)
    let Ypre : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (Gpre t ω), ψ) / (cn ω * ξ t)
    Measurable[ℱ sIn] U →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ sFin → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ sFin → ξ u ≤ ξ u') →
    -- Lemma 8.17 where the bounds hold (`QD.Persist.fourth_ok`)
    (∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t →
      let Ξ : ℝ → ℝ := fun u => if cont then M4.wCont (hdf u) (U ω) else M4.wJump L (hf u)
      (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 8 * hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 8 * hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, ψ)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, ψ)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, ψ)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → B u ≤ 1 / 16 * (3 / 8 * hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume sIn sFin → (∀ s ∈ Icc (sIn : ℝ) sFin, 0 ≤ v s) → ∫ s in (sIn : ℝ)..sFin, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ sIn / ξ t * Y sIn ω + 1 / 16 * (1 - ξ sIn / ξ t) + (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) +
          2 * x * (T.card + 1) + ∑ u ∈ T with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      ((T.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf hdf G₀ G Gpre ok U cn ξ φ Y Ypre hU hξ0 hξ hF hK hBv hvi hv0 hV
  have hsIF' : (sIn : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hsIF.le
  have h := chain_window (P := P) hsIF T (Y := Y) (Ypre := Ypre) hξ0 hξ (hS.intervalIntegrable_hsq hsIF' le_rfl)
    (cf := 1 / 16) hK0 hx0.le (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (A := A)
    (ε := ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) (fun a b ha hab hb hT => by
      have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
      have hb' : (b : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hb
      have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab.le
      have hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) (fun _ : Ω => ψ) := stronglyMeasurable_const
      have hA' : MeasurableSet[ℱ.rightCont a] A := ℱ.le_rightCont a _ (ℱ.mono ha _ hA)
      have hU' : Measurable[ℱ.rightCont a] U := hU.mono ((ℱ.mono ha).trans (ℱ.le_rightCont a)) le_rfl
      have hvi' : IntervalIntegrable v volume a b :=
        hvi.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hsIF']; exact Icc_subset_Icc ha' hb')
      have hv0' : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s := fun s hs => hv0 s ⟨ha'.trans hs.1, hs.2.trans hb'⟩
      have hV' : ∫ s in (a : ℝ)..b, v s ≤ V := by
        refine le_trans ?_ hV
        refine intervalIntegral.integral_mono_interval ha' hab' hb' ?_ hvi
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
        exact hv0 s ⟨hs.1.le, hs.2⟩
      refine le_trans (measure_mono ?_) (hS.fourth_piece ha hab hb hT adj x₀ hp hA' hK0 hV0 hx0 hx hU' hF hK hBv
        hvi' hv0' hV')
      rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
      refine ⟨hωA, t, h1, h2, h3, ?_⟩
      by_cases hc : t = b ∧ b ∈ T
      · simp only [hc, and_self, ↓reduceIte] at hbad ⊢
        obtain ⟨rfl, -⟩ := hc
        exact hbad
      · simp only [hc, ↓reduceIte] at hbad ⊢
        exact hbad)
  rw [hS.filter_T] at h
  exact h

end QD.Persist
