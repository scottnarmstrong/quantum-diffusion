module

public import QD.Proofs.Persist.BlockPiece
public import QD.Proofs.Persist.FourthChain

/-!
# Persistence: the block test across the pieces of a window

Proposition 8.11 (Step 2: "For the block test the same computation applies to the matrix `Y`") (the window of `k`) and.
`QD.Persist.chain_window` on a window `[s_in, w]` with the pieces of
`QD.Persist.Setup.block_piece` (`c_f = 0`), for the scalar test `Re(u^* (G^{[k]})_{xy} u')` at deterministic unit vectors
`u, u'` (pairs of net points, `QD.Persist.net_block`); the corrections of the window are `T_w = {u ∈ T : s_in < u ≤ w}`.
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

/-- **The block test across the pieces of a window.** -/
theorem Setup.block_chain (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) {w : ℝ≥0} (hw : sIn < w) (hwF : w ≤ sFin)
    (adj : Bool) (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ) (hu : M3.IsUnitVec u) (hu' : M3.IsUnitVec u')
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {ξ r Bd Bb v : ℝ → ℝ} {K V x' : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x') (hx : 16 * V ≤ x' ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let φ := blockTest (M := M) k x y
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (G t ω), (u, u')) / (posFactor 1 * ξ t)
    let Ypre : ℝ≥0 → Ω → ℝ := fun t ω => φ (oriL adj (Gpre t ω), (u, u')) / (posFactor 1 * ξ t)
    let Tw := T.filter fun u => sIn < u ∧ u ≤ w
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    -- Lemma 8.20 where the bounds hold (`QD.Persist.block_ok`)
    (∀ ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable r volume t₁ t₂ ∧ ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) x y) ≤
        Bd t * ξ t ∧
      ∀ v v' : Fin M → ℂ, M3.IsUnitVec v → M3.IsUnitVec v' →
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t (G t ω) ι)ᴴ
          else resolventNoise S t (G t ω) ι)) x y *ᵥ v')‖ ^ 2 ≤ Bb t * ξ t ^ 2) →
    (∀ u ∈ Icc (sIn : ℝ) w, 0 ≤ r u) → ContinuousOn r (Icc (sIn : ℝ) w) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → Bd u ≤ K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → hf u ≤ n → Bb u ≤ v u) →
    IntervalIntegrable v volume sIn w → (∀ s ∈ Icc (sIn : ℝ) w, 0 ≤ v s) → ∫ s in (sIn : ℝ)..w, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ sIn / ξ t * Y sIn ω + 0 * (1 - ξ sIn / ξ t) + (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) +
          2 * x' * (Tw.card + 1) + ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A := by
  intro S z hf G Gpre ok φ Y Ypre Tw hξ0 hξ hF hr0 hr hK hBv hvi hv0 hV
  have hsw : (sIn : ℝ) ≤ w := NNReal.coe_le_coe.2 hw.le
  have hwF' : (w : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hwF
  exact chain_window (P := P) hw T (Y := Y) (Ypre := Ypre) hξ0 hξ (hS.intervalIntegrable_hsq hsw hwF')
    (cf := 0) hK0 hx0.le (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (A := A)
    (ε := ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V))))) (fun a b ha hab hb hT => by
      have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
      have hb' : (b : ℝ) ≤ w := NNReal.coe_le_coe.2 hb
      have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab.le
      have hm : ℱ sIn ≤ ℱ.rightCont a := (ℱ.mono ha).trans (ℱ.le_rightCont a)
      have hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) fun _ : Ω => (u, u') := stronglyMeasurable_const
      have hA' : MeasurableSet[ℱ.rightCont a] A := hm _ hA
      have hsub : Icc (a : ℝ) b ⊆ Icc (sIn : ℝ) w := Icc_subset_Icc ha' hb'
      have hvi' : IntervalIntegrable v volume a b :=
        hvi.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hsw]; exact hsub)
      have hv0' : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s := fun s hs => hv0 s (hsub hs)
      have hV' : ∫ s in (a : ℝ)..b, v s ≤ V := by
        refine le_trans ?_ hV
        refine intervalIntegral.integral_mono_interval ha' hab' hb' ?_ hvi
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
        exact hv0 s ⟨hs.1.le, hs.2⟩
      refine le_trans (measure_mono ?_) (hS.block_piece ha hab (hb.trans hwF) hT adj k x y hp (fun _ => ⟨hu, hu'⟩) hA'
        hK0 hV0 hx0 hx
        (fun ω t h1 h2 hok => by
          obtain ⟨p1, p2, p3, p4⟩ := hF ω t (ha.trans h1) (lt_of_lt_of_le h2 hb) hok
          exact ⟨fun u hu1 hu2 => p1 u (ha'.trans hu1) (hu2.trans hb'),
            fun t₁ t₂ k1 k12 k2 => p2 t₁ t₂ (ha'.trans k1) k12 (k2.trans hb'), p3, p4⟩)
        (fun s hs => hr0 s (hsub hs)) (hr.mono hsub)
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
