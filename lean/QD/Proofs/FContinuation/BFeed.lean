module

public import QD.Proofs.FContinuation.BFeedAux
public import QD.Proofs.FContinuation.BFeedStop
public import QD.Proofs.FContinuation.BStep2
public import QD.Proofs.FContinuation.FromStmt
public import QD.Proofs.FContinuation.AInterval
public import QD.Proofs.FContinuation.AUnion

/-!
# Proposition 11.5, part (b): Steps 1–2 at one doubling interval, mesh point and pair, for the data of the statement

proof of Proposition 11.5. Everything that `step1_groups` and `step2_mesh` need except the numerics, and their
outputs written as the estimates `meshEst` (`hsame`, `hopp`, `hreal` of `bErr_of_mesh`/`bErr_of_step2`) at one mesh point.

## The lemma (namespace `QD.FContinuation`)

`feed_mesh hInc hob hstab hIF hito hcont hIE hmax hex haug hrc hlocz hloc hc0 hc1 ha hab hb hCg hq hCd hfur hν0 hν1`, with
`hq : 10¹⁴ < q_*`, `hCd : 100 ≤ C_d`, `hν1 : ν₀ ≤ 10^{-16}` (as `partB_err_union`), gives
`∃ C₁ c₁ C c' C₂ ε₂₀ > 0, ∀ ε₂ ∈ (0, ε₂₀], ∀ N : ℕ, ∃ J₀, ∀ M J ≥ J₀`, then the binders of `FeedBound`
(`BErrUnionShape.lean`) up to `z₁ ∈ U, z₂ ∈ U` (`EventHyp` for `B`), then the free parameters of Step 2:
* `w ≥ 1` (Step 1), the side `L > 0` of the blocks and radii `R₁ ≤ R₂` with `n'/100 ≤ R₁`, `n''/100 ≤ R₂`
  (`n' = radiusNear h_a`, `n'' = radiusFar h_a`) and `h_a ≤ L + 2R₁`;
* `K ≥ 1` with `0 < η → 1 ≤ Kη` and the cube gap with `K` (`cube_gap` gives it for `K ≥ C n²`);
* `u₁ u₂ v₁ v₂ > 0` with the block-local variance conditions of `step2_mesh` (`4L³ · 2M² · ((L + 2R₂)⁶ ε₁²)(s_b - s_a) ≤ v₁`,
  `4L³ · 2M² · (|Λ|² ε₂²)(s_b - s_a) ≤ v₂`, `ε₁ = h_a^{-10⁵}`, `ε₂ = (n + M)^{-N}`);
* the bound `d ≥ 0` of clause (a) and `K_F ≥ 1` of the transfer inverses; `A ∈ ℱ_{s_J}`.

Output, with `h_a = heightLength (1 - s_a) η`, `bnd C' = incrementBound C' (J^{ν₀}) w ((J^{ν₀})² √(max C_d J^{q_b}) h_a^{-1/2})`,
`D = h_a² bnd C₁`, `St = step2Bound C₂ h_a L R₁ R₂ (2K) |Λ| (bnd C) δ₁ δ₂` (`δ_i = 2(u_i + 4L³ε_i(s_b - s_a))`, those of
`step2_mesh`; no factor of `|Λ|` multiplies `δ₁`),
`X = |Λ| (ofReal (C n³ e^{-c'w}) + ofReal (2|Λ| e^{-u₁²/(2v₁)}) + ofReal (2|Λ| e^{-u₂²/(2v₂)}))`:
```
P (A ∩ B ∩ {ω | ∃ s₁ s₂, s_a ≤ s₁ ≤ s₂ ≤ s' ∧ s₂ ≤ σ ω ∧ FeedGood S η z₁ z₂ G_ω s₁ s₂ s' d K_F ∧
    ¬ meshEst S 𝒬 η z₁ z₂ G_ω g_ω s₁ s₂ s' (feedErr (1 - s') η ‖specGap z₁ z̄₂‖ ‖v_*‖ D d St St K_F)})
  ≤ (2 ofReal (C₁ n³ e^{-c₁w}) + 2X) P(A)
```
with `G_ω z t = shiftedResolvent (H' t ω) S t z (gP z t ω)`, `g_ω z t = gP z t ω`, `v_* = vStarPair (mscF z₁) (mscLowF z₂)`.
`FeedGood` (`BFeedPt.lean`) is clause (a) (blocks of `G(s₂) - G(s₁)` at most `d`, both parameters) and at `η = 0` the transfer
inverses of the continued data and `τ'𝒴₂` at most `K_F` (`M7aInversesClaim` (d)); `feedErr` (`BFeedDet.lean`) is
`(τ' + η)D + (d + (τ' + |Δ|)D + St) + (St + d/|v_*| + 3K_F³τ'D)`.

## Proof

The regularized family (`exists_regular`), the hypotheses on the event (`hyp_facts`), the stop with a start input of range one
(`exists_intervalStop_ok₀`); `step1_groups` with `linMap (h_a²)⁻¹` and `K = Unit` for `l = true, false` (`prob_unit`);
`localAt_of_okFC` for `hLive` (every path before `s_b`, `s_b' = s_b`, `doublingStart_eq_of_lt`) and `hEv` (on
`E = B ∖ N` with `σ ≥ s_a`, `s_b' = s_fin`, `okFC_of_hyp` through `hyp_facts`); the floor and `K_g = 2K` (`floor_kg`);
`step2_mesh` for `C°_{τ'}` and, at `η = 0`, `𝒞_{τ'}`; on the event the states are the data of the statement
(`state_facts`), and `meshEst_of_feed`. `M = 0` (empty event) and `s_a = s_b` (`meshEst_self`) are trivial.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.CubeBox

open QD.Lib QD.Lib.RegularStop

/-- A set inside five sets, the last null. -/
lemma measure_le_of_subset₅ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X T₁ T₂ T₃ T₄ T₅ : Set Ω}
    {x₁ x₂ x₃ x₄ : ℝ≥0∞} (h₁ : P T₁ ≤ x₁) (h₂ : P T₂ ≤ x₂) (h₃ : P T₃ ≤ x₃) (h₄ : P T₄ ≤ x₄) (h₅ : P T₅ = 0)
    (hX : X ⊆ T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅) : P X ≤ x₁ + x₂ + x₃ + x₄ := by
  refine (measure_mono hX).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [h₅, add_zero]
  refine (measure_union_le _ _).trans (add_le_add ?_ h₄)
  refine (measure_union_le _ _).trans (add_le_add ?_ h₃)
  exact (measure_union_le _ _).trans (add_le_add h₁ h₂)

/-- **Steps 1–2 at one doubling interval, mesh point and pair, for the data of the statement.** -/
theorem feed_mesh (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hrc : QD.BrownianRightCont.Stmt) (hlocz : QD.M2Localization.Stmt) (hloc : QD.ContinuationLocal.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ} (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd)
    {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀)
    (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ∃ C₁ c₁ C c' C₂ ε₂₀ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < C ∧ 0 < c' ∧ 0 < C₂ ∧ 0 < ε₂₀ ∧
    ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∀ N : ℕ, ∃ J₀ : ℝ, ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J → ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Icc a b) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    (∀ ω, IsRangeOne (H' sJ ω)) →
    ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ),
    IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) → (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) → ∀ B : Set Ω,
    EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B →
    ∀ (k : ℕ) (sa sb : ℝ≥0), sJ ≤ sa → sb ≤ sF →
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
    ∀ s' : ℝ≥0, sa ≤ s' → s' ≤ sb → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
    ∀ w : ℝ, 1 ≤ w → ∀ (L R₁ R₂ : ℕ), 0 < L → R₁ ≤ R₂ →
      M7.radiusNear (heightLength (1 - (sa : ℝ)) η) / 100 ≤ R₁ →
      M7.radiusFar (heightLength (1 - (sa : ℝ)) η) / 100 ≤ R₂ →
      heightLength (1 - (sa : ℝ)) η ≤ (L : ℝ) + 2 * R₁ →
    ∀ K : ℝ, 1 ≤ K → (0 < η → 1 ≤ K * η) →
      (∀ f : Λ → ℂ, ∑ x, f x = 0 →
        ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re) →
    ∀ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ → 0 < u₂ → 0 < v₁ → 0 < v₂ →
      4 * (L : ℝ) ^ 3 * (2 * M ^ 2) *
        ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * (heightLength (1 - (sa : ℝ)) η ^ (-(10 : ℝ) ^ (5 : ℕ))) ^ 2) *
          ((sb : ℝ) - sa) ≤ v₁ →
      4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * ((Fintype.card Λ : ℝ) ^ 2 * (((n : ℝ) + M) ^ (-(N : ℝ))) ^ 2) *
        ((sb : ℝ) - sa) ≤ v₂ →
    ∀ d KF : ℝ, 0 ≤ d → 1 ≤ KF → ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
    let ha0 : ℝ := heightLength (1 - (sa : ℝ)) η
    let bnd : ℝ → ℝ := fun C' => M3.incrementBound C' (J ^ ν₀) w
      ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)))
    let St : ℝ := step2Bound C₂ ha0 L R₁ R₂ (2 * K) (Fintype.card Λ) (bnd C)
      (2 * (u₁ + 4 * (L : ℝ) ^ 3 * ha0 ^ (-(10 : ℝ) ^ (5 : ℕ)) * ((sb : ℝ) - sa)))
      (2 * (u₂ + 4 * (L : ℝ) ^ 3 * ((n : ℝ) + M) ^ (-(N : ℝ)) * ((sb : ℝ) - sa)))
    let X : ℝ≥0∞ := (Fintype.card Λ : ℝ≥0∞) * (ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) +
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) +
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂))))
    P (A ∩ B ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ s' ∧ s₂ ≤ σ ω ∧
        FeedGood (walkMatrix c Λ) η z₁ z₂ (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
          s₁ s₂ s' d KF ∧
        ¬ meshEst (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
          (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂ s'
          (feedErr (1 - (s' : ℝ)) η ‖specGap z₁ (conj z₂)‖ ‖vStarPair (mscF z₁) (mscLowF z₂)‖ (ha0 ^ 2 * bnd C₁) d
            St St KF)}) ≤
      (2 * ENNReal.ofReal (C₁ * (n : ℝ) ^ 3 * Real.exp (-(c₁ * w))) + 2 * X) * P A := by
  have hq1 : 1 ≤ qStar := by
    have : (1 : ℝ) < qStar := lt_of_le_of_lt (by norm_num) hq
    exact_mod_cast this.le
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar := by
    have e : (10 : ℝ) ^ (8 : ℕ) = 10 ^ (-6 : ℤ) * 10 ^ (14 : ℕ) := by norm_num
    rw [e]
    exact mul_lt_mul_of_pos_left hq (by positivity)
  have hν1' : ν₀ ≤ 1 / 10 ^ 16 := by rw [← ten_rpow_neg_sixteen]; exact hν1
  obtain ⟨C₁, c₁, L₁, ε₁, hC₁, hc₁, hε₁, hP1⟩ :=
    step1_groups hInc hob hstab hIF hito hcont hIE hc0 hc1 ha hab hb qStar hq1 Cd (by linarith) further hfur
  obtain ⟨C, c', L₂, εS, C₂, hC, hc', hεS, hC₂, hP2⟩ := step2_mesh hInc hob hstab hIF hito hcont hIE hmax hex haug
    hrc hlocz hc0 hc1 ha hab hb qStar hq1 Cd (by linarith) further hfur
  obtain ⟨εL, hεL, hLoc⟩ := localAt_of_okFC hloc hc0 hc1 ha hab hb hCg hq8 hCd hfur hν0 hν1
  obtain ⟨δ, m, hδ, hm, hmar⟩ := exists_margin ha hab hb
  refine ⟨C₁, c₁, C, c', C₂, min (min ε₁ εS) (min εL (min (δ / 4) (min (m / 4) (1 / 4)))), hC₁, hc₁, hC, hc', hC₂,
    by positivity, fun ε₂ hε0 hε N => ?_⟩
  obtain ⟨J₀, hJ₀⟩ := hLoc ε₂ hε0 (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) N
  refine ⟨max (max L₁ L₂) (max J₀ 2), ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr B hB
    k sa sb hJa hbF hak hbm s' hs' hs'b z₁ hz₁ z₂ hz₂ w hw L R₁ R₂ hL hR hR₁ hR₂ hrL K hK1 hKη hgap
    u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hvv₁ hvv₂ d KF hd hKF A hA ha0 bnd St X
  -- the setting
  obtain ⟨hJ2, -, -, hn1, hMJ, -, hη0, hηJ, hηn, hUim, hU0⟩ := setting_facts hset hUc
  have hJL₁ : L₁ ≤ J := ((le_max_left _ _).trans (le_max_left _ _)).trans hJ
  have hJL₂ : L₂ ≤ J := ((le_max_right _ _).trans (le_max_left _ _)).trans hJ
  have hJJ₀ : J₀ ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have hε₁' : ε₂ ≤ ε₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεS' : ε₂ ≤ εS := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεr : ε₂ ≤ min (δ / 4) (min (m / 4) (1 / 4)) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεδ' : ε₂ ≤ δ / 4 := hεr.trans (min_le_left _ _)
  have hεm : ε₂ ≤ m / 4 := hεr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : ε₂ ≤ 1 / 4 := hεr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεδ : 2 * ε₂ < δ := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hsJ14 : 1 - (sJ : ℝ) ≤ 1 / 4 := hsJ ▸ one_sub_timeOf_le hJ2
  have hsJ2 : 1 / 2 ≤ (sJ : ℝ) := by linarith
  obtain ⟨hF1', hFη'⟩ := finalTime_le_one hn1 η
  have hF1 : (sF : ℝ) ≤ 1 := hsF ▸ hF1'
  have hFη : η = 0 → (sF : ℝ) < 1 := fun h => hsF ▸ hFη' h
  have hbFR : (sb : ℝ) ≤ sF := hbF
  have hJaR : (sJ : ℝ) ≤ sa := hJa
  have hs'R : (sa : ℝ) ≤ s' := hs'
  have hs'bR : (s' : ℝ) ≤ sb := hs'b
  have hb1 : (sb : ℝ) ≤ 1 := hbFR.trans hF1
  have hb1η : η = 0 → (sb : ℝ) < 1 := fun h => hbFR.trans_lt (hFη h)
  have hs'1 : (s' : ℝ) ≤ 1 := hs'bR.trans hb1
  have hs'η : η = 0 → (s' : ℝ) < 1 := fun h => hs'bR.trans_lt (hb1η h)
  have hpos : 0 < 1 - (sF : ℝ) + η := pos_of_le_finalTime hn1 hηn hsF.le
  have hposb : 0 < 1 - (sb : ℝ) + η := by linarith
  have hposa : 0 < 1 - (sa : ℝ) + η := by linarith
  have hhalf0 : J / 2 ≤ heightLength (1 - timeOf J) η := half_le_heightLength_sJ hJ1 hη0 hηJ
  have hhJ0 : 0 < heightLength (1 - timeOf J) η := by linarith
  have hJ0' : 0 < heightLength (1 - (sJ : ℝ)) η := hsJ ▸ hhJ0
  have hhJa : heightLength (1 - timeOf J) η ≤ heightLength (1 - (sa : ℝ)) η := by
    rw [hak, ← hsJ]
    exact le_mul_of_one_le_left hJ0'.le (one_le_pow₀ (by norm_num))
  have hhalf : J / 2 ≤ heightLength (1 - (sa : ℝ)) η := hhalf0.trans hhJa
  have hapos : 0 < ha0 := by change 0 < heightLength (1 - (sa : ℝ)) η; linarith
  have hhh : ∀ t : ℝ≥0, sa ≤ t → t ≤ sb →
      heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - (t : ℝ)) η ∧
        heightLength (1 - (t : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η := fun t h1 h2 =>
    heightLength_doubling (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2) hposb hbm
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  -- the parameters
  obtain ⟨E₁, y₁⟩ := z₁
  obtain ⟨E₂, y₂⟩ := z₂
  have hy₁ : y₁ = η := hUim _ hz₁
  have hy₂ : y₂ = η := hUim _ hz₂
  subst y₁ y₂
  have hE₁ : E₁ ∈ Icc a b := hUre _ hz₁
  have hE₂ : E₂ ∈ Icc a b := hUre _ hz₂
  have hEE : η = 0 → E₁ = E₂ := fun h0 => congrArg Complex.re (hU0 h0 _ hz₁ _ hz₂)
  have hlam₁ := (hmar E₁ hE₁).2.1
  have hlam₂ := (hmar E₂ hE₂).2.1
  -- nonnegativity of the bounds
  have hbnd : ∀ C' : ℝ, 0 < C' → 0 ≤ bnd C' := fun C' hC' => incrementBound_nonneg hC'.le
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hapos.le _))
  have hsab0 : (0 : ℝ) ≤ (sb : ℝ) - sa := by linarith
  have hε1p : 0 ≤ ha0 ^ (-(10 : ℝ) ^ (5 : ℕ)) := Real.rpow_nonneg hapos.le _
  have hε2p : 0 ≤ ((n : ℝ) + M) ^ (-(N : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hSt0 : 0 ≤ St := step2Bound_nonneg L R₁ R₂ hC₂.le (by linarith) (by positivity) (hbnd C hC)
    (by positivity) (by positivity)
  have hD0 : 0 ≤ ha0 ^ 2 * bnd C₁ := mul_nonneg (sq_nonneg _) (hbnd C₁ hC₁)
  have he := feedErr_nonneg (τ := 1 - (s' : ℝ)) (by linarith) hη0
    (norm_nonneg (specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩))) (norm_nonneg (vStarPair (mscF ⟨E₁, η⟩) (mscLowF ⟨E₂, η⟩)))
    hD0 hd hSt0 hSt0 (by linarith : (0 : ℝ) ≤ KF)
  -- `M = 0`: the event is empty
  have hcard : 0 < Λ.card := by rw [QD.Lib.PersistShared.card_cube hΛ]; exact pow_pos (by exact_mod_cast hn1) 3
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hcard
  have : Nonempty Λ := ⟨⟨x₀, hx₀⟩⟩
  by_cases hM0 : M = 0
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨⟨-, hωB⟩, -⟩
    subst hM0
    obtain ⟨a1, -, -, a4, -⟩ := hB ω hωB sJ le_rfl (hσr ω).1 _ hz₁
    exact false_of_M_zero hR0 ⟨x₀, hx₀⟩ a1 a4
  -- `s_a = s_b`: `s₁ = s₂`
  by_cases hsab : sb ≤ sa
  · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro ω ⟨-, s₁, s₂, h1, h2, h3, -, -, hbad⟩
    have e : s₁ = s₂ := le_antisymm h2 (h3.trans (hs'b.trans (hsab.trans h1)))
    subst e
    exact hbad (meshEst_self he)
  push Not at hsab
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hM1 : 1 ≤ M := hMpos
  have hbox : IsBox Λ := isBox_of_isCubeOfSide hΛ hn1
  have hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ ∧
      (η = 0 → z.re ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary z.re).im) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hmar z.re (hUre z hz)
    exact ⟨hUim z hz, h1.le, h2, fun _ => ⟨h1, by linarith⟩⟩
  -- the regularized family, the hypotheses on the event and the stop
  obtain ⟨Nn, hNm, hN0, hW₂, hWc, hoff⟩ := exists_regular haug hrc hW
  obtain ⟨hok, hr, hsel⟩ := hyp_facts hstab hc0 hc1 hbox hc hdeg hMpos hBI hF1 hr₀ (fun ω => (hσr ω).2) hB
  rcases exists_intervalStop_ok₀ hstab hex hc0 hc1 hbox hc hdeg hMpos hR0 hη0 hδ hεδ hε0 hU hU0 𝒢 (by linarith)
      (fun F hF => by linarith [(hfur F hF).2]) hNm hN0 (fun i t => hW₂.2.2.2.1 i t) hWc hoff hBI hr₀ hJa hsab.le hbF
      hF1 hFη (fun _ => by linarith) (k := k) hJ0' hpos hak hbm hσ (fun ω => (hσr ω).2) hok hr with
    hno | ⟨Ht, Ht₀, τ, hτ, hτab, hHm, hHc, hfor, hin, hHt₀r, hev⟩
  · refine le_trans (measure_mono (t := Nn) ?_) (by simp [hN0])
    rintro ω ⟨⟨-, hωB⟩, s₁, s₂, h1, h2, -, h4, -⟩
    by_contra hωN
    exact absurd ((h1.trans h2).trans h4) (not_le.2 (hno ω hωB hωN))
  have hA₂ : MeasurableSet[filt₂ P ℱ sa] A := le_filt₂ P ℱ sa _ (ℱ.mono hJa _ hA)
  have hJb : sJ < sb := hJa.trans_lt hsab
  -- Step 1: the continued data, `l = true` and `l = false`
  have hS1 := fun l => hP1 ν₀ hν0 hν1' J hJL₁ ε₂ hε0 hε₁' Λ n hΛ hbox c hc hdeg M hM1 hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ
    hεδ hlam₁ hlam₂ U 𝒢 hz₁ hz₂ sJ sa s' sb hsJ2 hsJ.ge hJb hJa hs' hs'b hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P
    (filt₂ P ℱ) _ hW₂ τ hτ (fun ω => (hτab ω).1) Ht Ht₀ hHm hHc hfor hin l w hw Unit (fun _ => ())
  obtain ⟨I₁, -, hbig₁, hsum₁⟩ := (hS1 true).2 (linMap Λ (ha0 ^ 2)⁻¹) (Or.inl rfl)
  obtain ⟨I₂, -, hbig₂, hsum₂⟩ := (hS1 false).2 (linMap Λ (ha0 ^ 2)⁻¹) (Or.inl rfl)
  have hL₁ := prob_unit (hbig₁ () A hA₂) hsum₁
  have hL₂ := prob_unit (hbig₂ () A hA₂) hsum₂
  -- Lemma 11.3 along the stop and on the event
  have hakT : heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - timeOf J) η := by rw [← hsJ]; exact hak
  have hbmT : heightLength (1 - (sb : ℝ)) η =
      min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - M7.finalTime n η) η) := by rw [← hsF]; exact hbm
  have hposT : 0 < 1 - M7.finalTime n η + η := by rw [← hsF]; exact hpos
  have hbFT : (sb : ℝ) ≤ M7.finalTime n η := hsF ▸ hbFR
  have hJaT : timeOf J ≤ sa := hsJ ▸ hJaR
  have hreal : η = 0 → E₁ = E₂ ∧ E₁ ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary E₁).im ∧ ε₂ + 2 * (1 - timeOf J) < 1 :=
    fun h0 => ⟨hEE h0, (hmar E₁ hE₁).1, by linarith [(hmar E₁ hE₁).2.2], by rw [← hsJ]; linarith⟩
  have hLA : ∀ (sb' : ℝ) (t : ℝ≥0) (H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), sa ≤ t → t ≤ s' →
      M4.doublingStart (heightLength (1 - timeOf J) η) (heightLength (1 - M7.finalTime n η) η)
          (heightLength (1 - (t : ℝ)) η) =
        M4.doublingStart (heightLength (1 - timeOf J) η) (heightLength (1 - sb') η) (heightLength (1 - (t : ℝ)) η) →
      okFC c n J (J ^ ν₀) ε₂ η U 𝒢 (timeOf J) sb' qStar Cd further t H H₀ → IsRangeOne H → IsRangeOne H₀ →
      LocalAt (walkMatrix c Λ) (cellAverage 𝒢) n M N η ha0 ⟨E₁, η⟩ ⟨E₂, η⟩ t s' (selR c t ⟨E₁, η⟩ H)
        (selR c t ⟨E₂, η⟩ H)ᴴ :=
    fun sb' t H H₀ h1 h2 hdbl hok' hr' hr₀' => hJ₀ M J hJJ₀ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η E₁ E₂ U hη0 hE₁ hE₂ hηJ
      hreal hz₁ hz₂ k sa sb sb' t s' hJaT hbFT hakT hbmT (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2) hs'bR hdbl
      H H₀ hok' hr' hr₀'
  have hLive : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → t ≠ sb →
      LocalAt (walkMatrix c Λ) (cellAverage 𝒢) n M N η ha0 ⟨E₁, η⟩ ⟨E₂, η⟩ t s' (selR c t ⟨E₁, η⟩ (Ht t ω))
        (selR c t ⟨E₂, η⟩ (Ht t ω))ᴴ := by
    intro ω t h1 h2 h3
    have htτ : t ≤ τ ω := h2.trans (min_le_left _ _)
    have hts' : t ≤ s' := h2.trans (min_le_right _ _)
    have htb : (t : ℝ) < sb :=
      lt_of_le_of_ne (NNReal.coe_le_coe.2 (hts'.trans hs'b)) fun h => h3 (NNReal.coe_injective h)
    refine hLA sb t _ _ h1 hts' (doublingStart_eq_of_lt hhJ0 hposT hbFT (NNReal.coe_le_coe.2 h1) htb hakT hbmT) ?_
      (hin ω t h1 htτ).2 (hHt₀r ω)
    rw [← hsJ]
    exact (hin ω t h1 htτ).1
  set E : Set Ω := {ω | ω ∈ B ∧ ω ∉ Nn ∧ sa ≤ σ ω} with hEdef
  have hEv : ∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ min (τ ω) s' →
      LocalAt (walkMatrix c Λ) (cellAverage 𝒢) n M N η ha0 ⟨E₁, η⟩ ⟨E₂, η⟩ t s' (selR c t ⟨E₁, η⟩ (Ht t ω))
        (selR c t ⟨E₂, η⟩ (Ht t ω))ᴴ := by
    rintro ω ⟨hωB, hωN, hσω⟩ t h1 h2
    obtain ⟨hτω, -, hHt⟩ := hev ω hωB hωN hσω
    have htσ : t ≤ σ ω := (h2.trans (min_le_left _ _)).trans (hτω ▸ min_le_left _ _)
    have hts' : t ≤ s' := h2.trans (min_le_right _ _)
    rw [hHt t (hJa.trans h1) ((hts'.trans hs'b).trans hbF)]
    refine hLA _ t _ _ h1 hts' rfl ?_ (hr ω hωB t (hJa.trans h1) htσ) (hr₀ ω)
    have := hok ω hωB t (hJa.trans h1) htσ (sF : ℝ) rfl
    rw [hsJ, hsF] at this
    exact this
  -- the floors and `K_g = 2K`
  have hτ' : 0 ≤ 1 - (s' : ℝ) := by linarith
  have hτ'1 : 1 - (s' : ℝ) ≤ 1 := by linarith [s'.2]
  have hr2 : ha0 ^ 2 * (1 - (s' : ℝ)) ≤ 1 := by
    change heightLength (1 - (sa : ℝ)) η ^ 2 * _ ≤ 1
    rw [HeightLength.heightLength_sq hposa, inv_mul_le_iff₀ hposa]
    linarith
  have hΔη : η ≤ ‖specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩)‖ := le_norm_specGap_conj rfl rfl
  have hb₁ : 0 < ‖specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩)‖ + (1 - (s' : ℝ)) := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs'η h.symm]
  have hΔK : 0 < ‖specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩)‖ → 1 ≤ K * ‖specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩)‖ := by
    intro hpos'
    rcases hη0.lt_or_eq with h | h
    · exact (hKη h).trans (mul_le_mul_of_nonneg_left hΔη (by linarith))
    · have h0 : specGap (⟨E₁, η⟩ : ℂ) (conj ⟨E₂, η⟩) = 0 := by
        have hg := gap_eq (z₁ := ⟨E₁, η⟩) (z₂ := ⟨E₂, η⟩) hη0 rfl (fun h0 => by rw [hEE h0])
        simp only [show ¬ (0 : ℝ) < η from h ▸ lt_irrefl 0, ↓reduceIte] at hg
        exact hg.symm
      rw [h0, norm_zero] at hpos'
      exact absurd hpos' (lt_irrefl _)
  obtain ⟨hfl₁, hKg₁⟩ := floor_kg hc' hdeg hτ' hτ'1 (norm_nonneg _) hb₁ hr2 hK1 hΔK hgap
  -- Step 2 for `C°_{τ'}` and, at a real parameter, `𝒞_{τ'}`
  have hC3 := hP2 ν₀ hν0 hν1' J hJL₂ ε₂ hε0 hεS' Λ n hΛ hbox c hc hdeg M hM1 hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ
    hlam₁ hlam₂ U 𝒢 hz₁ hz₂ sJ sa s' sb hsJ2 hsJ.ge hJb hJa hs' hs'b hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P (filt₂ P ℱ) _
    hW₂ τ hτ (fun ω => (hτab ω).1) Ht Ht₀ hHm hHc hfor hin w hw _ (Or.inl rfl) N L R₁ R₂ hL hR hR₁ hR₂ _ ha0 hapos
    hfl₁ hrL (2 * K) (by linarith) hKg₁ (fun ω t h1 h2 h3 => phiCoefOK_circ (hLive ω t h1 h2 h3)) E
    (fun ω => min (τ ω) s') (fun ω => le_rfl) (fun ω hω t h1 h2 => phiCoefOK_circ (hEv ω hω t h1 h2))
    u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hvv₁ hvv₂ A hA₂
  set Φc : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ := M7.comparisonMap (walkMatrix c Λ) (cellAverage 𝒢)
    (1 - (s' : ℝ)) 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))) with hΦc
  set F₀ : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => Matrix.of (Φc
    (M7.contPoint (walkMatrix c Λ) t s' (selR c t ⟨E₁, η⟩ (Ht t ω)) (selR c t ⟨E₂, η⟩ (Ht t ω))ᴴ)) with hF₀
  have hC4 : P ({ω | η = 0} ∩ (A ∩ E ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ min (τ ω) s' ∧
      ENNReal.ofReal St < relNorm (energyForm (walkMatrix c Λ) (1 - (s' : ℝ)) 0) (F₀ s₂ ω - F₀ s₁ ω)})) ≤ X * P A := by
    by_cases h0 : η = 0
    · refine le_trans (measure_mono inter_subset_right) ?_
      obtain ⟨hfl₀, hKg₀⟩ := floor_kg hc' hdeg hτ' hτ'1 le_rfl (by linarith [hs'η h0]) hr2 hK1
        (fun h => absurd h (lt_irrefl _)) hgap
      have hLc : ∀ ω t, sa ≤ t → t ≤ min (τ ω) s' → t ≠ sb → PhiCoefOK n M N ha0 Φc (walkMatrix c Λ) t s'
          (selR c t ⟨E₁, η⟩ (Ht t ω)) (selR c t ⟨E₂, η⟩ (Ht t ω))ᴴ := fun ω t h1 h2 h3 =>
        phiCoefOK_comp (ζ₁ := ⟨E₁, η⟩) (hLive ω t h1 h2 h3) h0
      have hEc : ∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ min (τ ω) s' → PhiCoefOK n M N ha0 Φc (walkMatrix c Λ) t s'
          (selR c t ⟨E₁, η⟩ (Ht t ω)) (selR c t ⟨E₂, η⟩ (Ht t ω))ᴴ := fun ω hω t h1 h2 =>
        phiCoefOK_comp (ζ₁ := ⟨E₁, η⟩) (hEv ω hω t h1 h2) h0
      exact hP2 ν₀ hν0 hν1' J hJL₂ ε₂ hε0 hεS' Λ n hΛ hbox c hc hdeg M hM1 hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ
        hlam₁ hlam₂ U 𝒢 hz₁ hz₂ sJ sa s' sb hsJ2 hsJ.ge hJb hJa hs' hs'b hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P
        (filt₂ P ℱ) _ hW₂ τ hτ (fun ω => (hτab ω).1) Ht Ht₀ hHm hHc hfor hin w hw Φc (Or.inr ⟨h0, hEE h0, rfl⟩) N L R₁
        R₂ hL hR hR₁ hR₂ _ ha0 hapos hfl₀ hrL (2 * K) (by linarith) hKg₀ hLc E (fun ω => min (τ ω) s')
        (fun ω => le_rfl) hEc u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hvv₁ hvv₂ A hA₂
    · have e : {ω : Ω | η = 0} = ∅ := by ext ω; simp [h0]
      rw [e, empty_inter, measure_empty]
      exact bot_le
  -- the union
  calc _ ≤ ENNReal.ofReal (C₁ * (n : ℝ) ^ 3 * Real.exp (-(c₁ * w))) * P A +
        ENNReal.ofReal (C₁ * (n : ℝ) ^ 3 * Real.exp (-(c₁ * w))) * P A + X * P A + X * P A :=
        measure_le_of_subset₅ hL₁ hL₂ hC3 hC4 hN0 ?_
    _ = (2 * ENNReal.ofReal (C₁ * (n : ℝ) ^ 3 * Real.exp (-(c₁ * w))) + 2 * X) * P A := by ring
  rintro ω ⟨⟨hωA, hωB⟩, s₁, s₂, h1, h2, h3, h4, hgood, hbad⟩
  by_cases hωN : ω ∈ Nn
  · exact Or.inr hωN
  left
  have hσω : sa ≤ σ ω := (h1.trans h2).trans h4
  have hωE : ω ∈ E := ⟨hωB, hωN, hσω⟩
  obtain ⟨hτω, -, hHt⟩ := hev ω hωB hωN hσω
  have hT₂ : s₂ ≤ min (τ ω) s' := le_min (hτω ▸ le_min h4 (h3.trans hs'b)) h3
  by_contra hno
  simp only [mem_union, not_or] at hno
  obtain ⟨⟨⟨hn₁, hn₂⟩, hn₃⟩, hn₄⟩ := hno
  have hst := fun (t : ℝ≥0) (h1t : sa ≤ t) (h2t : t ≤ s₂) =>
    state_facts (s' := (s' : ℝ)) (hin ω t h1t (h2t.trans (hT₂.trans (min_le_left _ _)))).1.1 h1t
      ((h2t.trans h3).trans hs'b) (hHt t (hJa.trans h1t) (((h2t.trans h3).trans hs'b).trans hbF))
      (hsel ω hωB t (hJa.trans h1t) (h2t.trans h4) _ hz₁).symm (hsel ω hωB t (hJa.trans h1t) (h2t.trans h4) _ hz₂).symm
      (solves_of_stabBranch (hB ω hωB t (hJa.trans h1t) (h2t.trans h4) _ hz₁).1)
      (solves_of_stabBranch (hB ω hωB t (hJa.trans h1t) (h2t.trans h4) _ hz₂).1)
  obtain ⟨a₁, b₁, c₁'⟩ := hst s₁ h1 h2
  obtain ⟨a₂, b₂, c₂'⟩ := hst s₂ (h1.trans h2) le_rfl
  have hsol := fun (t : ℝ≥0) (h1t : sa ≤ t) (h2t : t ≤ s₂) (z : ℂ) (hz : z ∈ U) =>
    (solves_of_stabBranch (hB ω hωB t (hJa.trans h1t) (h2t.trans h4) z hz).1).2
  have hY0 : ¬ _ < _ := fun hlt => hn₁ ⟨hωA, s₁, s₂, h1, h2, hT₂, hlt⟩
  have hZ0 : ¬ _ < _ := fun hlt => hn₂ ⟨hωA, s₁, s₂, h1, h2, hT₂, hlt⟩
  have hc0' : ¬ _ < _ := fun hlt => hn₃ ⟨⟨hωA, hωE⟩, s₁, s₂, h1, h2, hT₂, hlt⟩
  simp only [a₁, a₂, b₁, b₂, linMap_sub, Equiv.apply_symm_apply] at hY0 hZ0
  simp only [c₁', c₂'] at hc0'
  refine hbad (meshEst_of_feed (G := fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
    (g := fun z t => gP z t ω) 𝒢 hc' hdeg hMpos hη0 hEE hs'1 hs'η (hsol s₁ h1 h2 _ hz₁) (hsol s₁ h1 h2 _ hz₂)
    (hsol s₂ (h1.trans h2) le_rfl _ hz₁) (hsol s₂ (h1.trans h2) le_rfl _ hz₂) hD0 hd hSt0 hSt0 hKF
    (norm_le_of_smul hapos (not_lt.1 hY0)) (norm_le_of_smul hapos (not_lt.1 hZ0)) (not_lt.1 hc0') (fun h0 => ?_)
    hgood)
  have hcp : ¬ _ < _ := fun hlt => hn₄ ⟨h0, ⟨hωA, hωE⟩, s₁, s₂, h1, h2, hT₂, hlt⟩
  simp only [hF₀, hΦc, c₁', c₂'] at hcp
  exact not_lt.1 hcp

end QD.FContinuation
