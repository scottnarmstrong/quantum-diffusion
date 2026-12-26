module

public import QD.Proofs.M8Distances.Step3PerInterval

/-!
# Lemma 13.8, Step 3: the bound at a sample of the stop from the localized `C°` tail

`sampleBound_of_loc`: `SampleBound` from `LocCircBound`. Constants: `μ₁ = min(R₀, ε₂₀ of the block, continued-pair,
whole-cube and localized tails)`, `q₀` of `LocCircBound`, `L₀` the maximum of the thresholds of the tails, of
`interval_large` and of `LocCircBound`. In the `StopSet`, `event_le_of_tails` (with `δ = ℓ_in^{-0.02}/(2K_corr)`,
`β_Y = ℓ_in^{-0.018}`, `β_C = ℓ_in^{-0.014}/(3C_f K_corr)`, `T = ℓ_in^{-0.014}/(C_f K_corr)`, `h₀ = h(1 - s_a)`) bounds the
event by the four failure sets, each `≤ ε/(4D)`: `StopSet.block_le` at `w = Mℓ_in^{0.001}` with `block_share`,
`StopSet.cont_le` at `w = ℓ_in^{0.001}` with `tail_share`, and for `C°` `StopSet.circ_le` if `3(1 - s_a) < η`, else
`LocCircBound` with the insertion boxes at `s_a`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

/-- **The bound at a sample of the stop from the localized `C°` tail**. See the module docstring. -/
theorem sampleBound_of_loc (hSums : QD.M1Sums.Stmt) (hM2Cont : QD.M2Continuation.Stmt) (hM2Ito : QD.M2Ito.Stmt)
    (hCont : QD.Continuation.Stmt) (hInc : QD.Increments.Stmt) (hStab : QD.Stability.Stmt)
    (hWard : QD.WardPairClaim.Stmt) (hIto : QD.ItoFormula.Stmt) (hItoInt : QD.ItoIntegralExists.Stmt)
    (hloc : LocCircBound) : SampleBound := by
  intro cstar hc0 hc1 a b ha hab hb c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨C, Cf, R₀, hC, hCf, hR₀, hev⟩ := event_le_of_tails hStab hSums hCont hWard hc0 hc1 ha hab hb
  obtain ⟨CB, cB, LB, εB, hCB, hcB, -, hεB, hblock⟩ := StopSet.block_le hInc hc0 hc1 ha hab hb
  obtain ⟨CT, cT, LT, εT, hCT, hcT, -, hεT, hcontT⟩ :=
    StopSet.cont_le hInc hIto hM2Ito hM2Cont hItoInt hc0 hc1 ha hab hb
  obtain ⟨CO, cO, LO, εO, hCO, hcO, -, hεO, hcirc⟩ :=
    StopSet.circ_le hInc hIto hM2Ito hM2Cont hItoInt hc0 hc1 ha hab hb
  obtain ⟨εL, hεL, hloc⟩ := hloc cstar hc0 hc1 a b ha hab hb c₁ C₁ hc₁ hc₁' hC₁ Cf hCf
  refine ⟨min (min R₀ εB) (min (min εT εO) εL), by positivity, fun Cvol hCvol => ?_⟩
  obtain ⟨q₀, hloc⟩ := hloc Cvol hCvol
  refine ⟨q₀, fun Cm Cgrid hCg ε hε => ?_⟩
  obtain ⟨LL, hloc⟩ := hloc Cm Cgrid hCg ε hε
  obtain ⟨LN, hLN, hnum⟩ := interval_large hCB.le hcB hCT.le hcT hCO.le hcO hC.le hCf hCvol.le hε Cm (A' := 0)
  refine ⟨max (max LN LL) (max LB (max LT LO)), ?_⟩
  intro ℓin ℓ hLin hℓinℓ hℓ1 hℓ2 M hM hM2 hn3 Λ hΛ c hc hdeg 𝒢 hgrid E η hE hη hη1 qs hqs sa sb s₁ s' hs0 hsab hsb1
    hs'1 hs₁ hsas₁ h4 hLh Ω mΩ P ℱ W σ H' g μ Hc N RL hSS hμ0 hμ1 hN0 hle hboxes D hD0 hDle
  have hμR : μ ≤ R₀ := hμ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμB : μ ≤ εB := hμ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμT : μ ≤ εT := hμ1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hμO : μ ≤ εO := hμ1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hμL : μ ≤ εL := hμ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLN' : LN ≤ ℓin := ((le_max_left _ _).trans (le_max_left _ _)).trans hLin
  have hLL : LL ≤ ℓin := ((le_max_right _ _).trans (le_max_left _ _)).trans hLin
  have hLB : LB ≤ ℓin := ((le_max_left _ _).trans (le_max_right _ _)).trans hLin
  have hLT : LT ≤ ℓin := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLin
  have hLO : LO ≤ ℓin := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLin
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  obtain ⟨-, -, hblk, hβT, hβO, ⟨hbud1, hbud2, hbud3⟩, -, hshB, hshT⟩ := hnum ℓin ℓ hLN' hℓ1 hℓ2
  have hM0 : 0 < M := hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ (one_le_sideLength hℓ1)
  have hs₁sb : s₁ ≤ sb := by rw [← NNReal.coe_le_coe, hs₁]; exact min_le_right _ _
  have hs₁sb' : (s₁ : ℝ) ≤ sb := hs₁sb
  have hs₁1 : (s₁ : ℝ) < 1 := hs₁sb'.trans_lt hsb1
  have hwin : ∀ t : ℝ≥0, sa ≤ t → t ≤ sb →
      heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * heightLength (1 - (sa : ℝ)) η :=
    fun t h1 h2 => height_window hη h1 h2 hsb1.le h4
  have hwin₁ : ∀ t : ℝ≥0, sa ≤ t → t ≤ s₁ →
      heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * heightLength (1 - (sa : ℝ)) η :=
    fun t h1 h2 => hwin t h1 (h2.trans hs₁sb)
  have hh₀ : 0 < heightLength (1 - (sa : ℝ)) η := by
    have : (sa : ℝ) < 1 := (NNReal.coe_lt_coe.2 hsab).trans hsb1
    exact Real.rpow_pos_of_pos (by linarith) _
  have hK0 : (0 : ℝ) < kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL1
  have hcard : (Fintype.card Λ : ℝ) = (M8.sideLength ℓ : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; push_cast; ring
  have hw : (1 : ℝ) ≤ ℓin ^ (0.001 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hT := hshT D hD0 hDle _ (by positivity) hn3
  have hx₁ := (hblock ℓin hLB μ hμ0 hμB (M8.sideLength ℓ) Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sa sb _ hsab.le
    hsb1.le hwin hSS (M * ℓin ^ (0.001 : ℝ)) _ (one_le_mul_of_one_le_of_one_le hM1 hw) (hblk M (by positivity))).trans
    (ENNReal.ofReal_le_ofReal (hshB M hM1 D hD0 hDle _ (by positivity) (hcard ▸ hn3)))
  have hx₂₃ := hcontT ℓin hLT μ hμ0 hμT (M8.sideLength ℓ) Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sa s₁ _ hsas₁
    hs₁1.le hwin₁ hSS _ _ hw hβT
  have hx₄ : P {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ min (σ ω) s₁ ∧
      ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin)) < relNorm (energyForm (walkMatrix c Λ) (1 - s₁) η)
        (Matrix.of (M7.centredCircMap (walkMatrix c Λ) (cellAverage 𝒢) (1 - s₁) (specGap ⟨E, η⟩ (conj ⟨E, η⟩))
          (vStarPair (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩)))
          (M7.contPoint (walkMatrix c Λ) t s₁ (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))
            (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))ᴴ)) -
        Matrix.of (M7.centredCircMap (walkMatrix c Λ) (cellAverage 𝒢) (1 - s₁) (specGap ⟨E, η⟩ (conj ⟨E, η⟩))
          (vStarPair (scStieltjes ⟨E, η⟩) (scStieltjes (conj ⟨E, η⟩)))
          (M7.contPoint (walkMatrix c Λ) sa s₁ (shiftedResolvent (H' sa ω) (walkMatrix c Λ) sa ⟨E, η⟩ (g sa ω))
            (shiftedResolvent (H' sa ω) (walkMatrix c Λ) sa ⟨E, η⟩ (g sa ω))ᴴ)))} ≤
      ENNReal.ofReal (ε / (4 * D)) := by
    by_cases h3 : 3 * (1 - (sa : ℝ)) < η
    · exact (hcirc ℓin hLO μ hμ0 hμO (M8.sideLength ℓ) Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 qs sa s₁ _ hsas₁
        hs₁1.le hwin₁ hSS _ _ _ hw hβO hbud2 h3).trans (ENNReal.ofReal_le_ofReal hT.2)
    · obtain ⟨N', B, assign, xQ, hB⟩ := hboxes
      exact hloc ℓin ℓ hLL hℓinℓ hℓ2 M hM hM2 hn3 Λ hΛ c hc hdeg 𝒢 hgrid E η hE hη hη1 qs hqs sa s₁ hs0 hsas₁ hs₁1
        (by linarith) (not_lt.1 h3) (fun t h1 h2 => hLh t h1 (h2.trans hs₁sb')) hSS hμ0 hμL B assign xQ hB D hD0 hDle
  exact (hev Λ hbox c hc hdeg 𝒢 E η hE hη hη1 M hM0 (M8.sideLength ℓ) qs ℓin μ hμR Hc N RL sa sb s₁ s' hSS hN0
    hsb1.le hs'1 hs₁ hle ℓin (kCorr ℓ ℓin) _ _ _ _ _ rfl (by positivity) (by positivity) (by positivity) hbud1 hbud3
    (mul_target_far (by linarith)) hh₀ (hwin₁ s₁ hsas₁ le_rfl).1 ⟨E, η⟩ rfl _ _ _ _ hx₁
    ((hx₂₃.1).trans (ENNReal.ofReal_le_ofReal hT.1)) ((hx₂₃.2).trans (ENNReal.ofReal_le_ofReal hT.1)) hx₄).trans
    (four_shares_le hD0 hε le_rfl le_rfl le_rfl le_rfl)

end QD.M8Distances
