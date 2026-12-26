module

public import QD.Proofs.Persist.ColumnPiece
public import QD.Proofs.Persist.FourthChain

/-!
# Persistence: the column test across the pieces of a window

Proposition 8.11 (Step 2, (8.32) for the column test) ("from the first
correction after which `k` is not tested; (8.32) is used only within these windows") and
`QD.Persist.chain_window` on a window `[s_in, w]` with the pieces of `QD.Persist.Setup.column_piece`, at a deterministic test
vector `ψ` (a net point, `QD.Persist.net_column`), for one family `F` and multi-index `k`; the corrections of the window are
`T_w = {u ∈ T : s_in < u ≤ w}`. The positivity and monotonicity of `ξ = γ_{|k|}² h²` on the window are hypotheses
(`M4RatesClaim`).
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

/-- **The column test across the pieces of a window.** -/
theorem Setup.column_chain (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) {w : ℝ≥0} (hw : sIn < w) (hwF : w ≤ sFin)
    (adj : Bool) (x₀ : Λ) (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ) (ψ : Fin M → ℂ)
    (hWm : Measurable[ℱ sIn] fun ω => M4.weightField (walkMatrix c Λ) (g₀ ω))
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {B Bv v : ℝ → ℝ} {K V x : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let htf : ℝ → ℝ := fun u => if cont then hf u else heightLength (1 - u) 0
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let U : Ω → ℝ := fun ω => M4.testU (G₀ ω) x₀ ψ
    let cn : Ω → ℝ := fun ω => posFactor (U ω)
    let ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * hf u ^ 2
    let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ → ℝ) × (Fin M → ℂ)) → ℝ := fun q =>
      ∑ y, q.2.1 y * M3.columnWeight (orbDisplace k (Matrix.of q.1)) x₀ q.2.2 y
    let p : Ω → (Λ → ℝ) × (Fin M → ℂ) := fun ω => (M4.weightField S (g₀ ω), ψ)
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (G t ω), p ω) / (cn ω * ξ t)
    let Ypre : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (Gpre t ω), p ω) / (cn ω * ξ t)
    let Tw := T.filter fun u => sIn < u ∧ u ≤ w
    Measurable[ℱ sIn] U →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    -- Lemma 8.19 where the bounds hold (`QD.Persist.column_ok`)
    (∀ ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      let Ξ : ℝ → ℝ := fun u => ξ u * U ω
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable (fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w →
      B u ≤ 1 / 16 * (3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume sIn w → (∀ s ∈ Icc (sIn : ℝ) w, 0 ≤ v s) → ∫ s in (sIn : ℝ)..w, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ sIn / ξ t * Y sIn ω + 1 / 16 * (1 - ξ sIn / ξ t) + (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) +
          2 * x * (Tw.card + 1) + ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  intro S z hf htf G₀ G Gpre ok U cn ξ φ p Y Ypre Tw hU hξ0 hξ hF hK hBv hvi hv0 hV
  have hsw : (sIn : ℝ) ≤ w := NNReal.coe_le_coe.2 hw.le
  have hwF' : (w : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hwF
  exact chain_window (P := P) hw T (Y := Y) (Ypre := Ypre) hξ0 hξ (hS.intervalIntegrable_hsq hsw hwF')
    (cf := 1 / 16) hK0 hx0.le (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (A := A)
    (ε := ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) (fun a b ha hab hb hT => by
      have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
      have hb' : (b : ℝ) ≤ w := NNReal.coe_le_coe.2 hb
      have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab.le
      have hm : ℱ sIn ≤ ℱ.rightCont a := (ℱ.mono ha).trans (ℱ.le_rightCont a)
      have hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p :=
        ((hWm.mono hm le_rfl).prodMk measurable_const).stronglyMeasurable
      have hA' : MeasurableSet[ℱ.rightCont a] A := hm _ hA
      have hU' : Measurable[ℱ.rightCont a] U := hU.mono hm le_rfl
      have hvi' : IntervalIntegrable v volume a b :=
        hvi.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hsw]; exact Icc_subset_Icc ha' hb')
      have hv0' : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s := fun s hs => hv0 s ⟨ha'.trans hs.1, hs.2.trans hb'⟩
      have hV' : ∫ s in (a : ℝ)..b, v s ≤ V := by
        refine le_trans ?_ hV
        refine intervalIntegral.integral_mono_interval ha' hab' hb' ?_ hvi
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
        exact hv0 s ⟨hs.1.le, hs.2⟩
      refine le_trans (measure_mono ?_) (hS.column_piece ha hab (hb.trans hwF) hT adj x₀ F k hp hA' hK0 hV0 hx0 hx hU'
        (fun ω t h1 h2 hok => by
          obtain ⟨p1, p2, p3, p4⟩ := hF ω t (ha.trans h1) (lt_of_lt_of_le h2 hb) hok
          exact ⟨fun u hu1 hu2 => p1 u (ha'.trans hu1) (hu2.trans hb'),
            fun t₁ t₂ k1 k12 k2 => p2 t₁ t₂ (ha'.trans k1) k12 (k2.trans hb'), p3, p4⟩)
        (fun u hu1 hu2 => hK u (ha'.trans hu1) (hu2.trans hb')) (fun u hu1 hu2 => hBv u (ha'.trans hu1) (hu2.trans hb')) hvi' hv0' hV')
      rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
      refine ⟨hωA, t, h1, h2, h3, ?_⟩
      by_cases hc : t = b ∧ b ∈ T
      · simp only [hc, and_self, ↓reduceIte] at hbad ⊢
        obtain ⟨rfl, -⟩ := hc
        exact hbad
      · simp only [hc, ↓reduceIte] at hbad ⊢
        exact hbad)

end QD.Persist
