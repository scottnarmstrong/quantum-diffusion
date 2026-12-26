module

public import QD.Statements.M8.M8DampingClaim
public import QD.Proofs.M8Distances.DispSample
public import QD.Proofs.M8Distances.DispCorr
public import QD.Proofs.M8Distances.ESplit
public import QD.Proofs.M8Distances.EAssembly
public import QD.Lib.RangeOne
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Stretch.StopPath

/-!
# Lemma 13.8, the strict-bounds step, displacement errors: `StrictDisp`

Helper files: `DispCore.lean` (deterministic
displacement jump with the right-side band from (13.17)), `DispCorr.lean` (`correction_disp_jump`, the jump `ℓ_in^{-700}` in
the statement's constant order), `DispTimes.lean` (`prev_correction`), `DispSample.lean` (`DispCtx.disp_lt`, Step 4 at one sample).

**`strictDisp_holds`** (inputs (13.21), (13.17), Proposition 5.1, `M7aFourierCutoffClaim`, (13.18)): the event `B`
is the damping event of (13.21) with `δ = 1/100` and probability `ε/5`. Off `B`, at a reached `t ∈ [s₀, s_fin]` whose
earlier sides and `t⁻` are good, `DispCtx` holds for every `j ≤ j_fin` with `h̃ ≤ 2h` at `t`: the damping bound (unfolding the
complement of the event), the jump `κ = ℓ_in^{-700} ≤ 1/100` at every correction `c ≤ t` (`correction_disp_jump` with
`H = H'_{c⁻}`, `H₀ = Ĥ_{s₀}`, the rule's data, as in `strictBlocks_holds`), the initial bound `1/4` (Definition 13.1), the bounds
`1/2` of `EarlierGood` and `SideGood`. Constants: `μ_max`, `μ₀max` the minima, `q*₀` the maximum, `M₀ = max(M₀^{damp},
M₀^{jump}, M₀(ℓ_in ≥ 100), 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

/-- `ℓ_in^{-700} ≤ 1/100` for `ℓ_in ≥ 100`. -/
lemma rpow_neg700_le {L : ℝ} (hL : 100 ≤ L) : L ^ (-700 : ℝ) ≤ 1 / 100 := by
  have h1 : L ^ (-700 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : L⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL
  have e : (100 : ℝ)⁻¹ = 1 / 100 := by norm_num
  linarith

/-- **Strict bounds, displacement errors.** -/
theorem strictDisp_holds (hDamp : QD.M8DampingClaim.Stmt) (hJump : QD.M8Jump.Stmt) (hStab : QD.Stability.Stmt)
    (hF : QD.M7aFourierCutoffClaim.Stmt) (hXj : QD.M8XjumpClaim.Stmt) : StrictDisp := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ1, hμ1, hμ1', h1⟩ := hDamp cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ2, hμ2, -, h2⟩ := correction_disp_jump hJump hStab hXj hF cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁
    hc₁' hC₁
  refine ⟨min μ1 μ2, lt_min hμ1 hμ2, (min_le_left _ _).trans hμ1', fun μ hμ hμle => ?_⟩
  obtain ⟨ν1, hν1, hν1', k1⟩ := h1 μ hμ (hμle.trans (min_le_left _ _))
  obtain ⟨ν2, hν2, -, k2⟩ := h2 μ hμ (hμle.trans (min_le_right _ _))
  refine ⟨min ν1 ν2, lt_min hν1 hν2, (min_le_left _ _).trans_lt hν1',
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨Q1, l1⟩ := k1 μ₀ hμ₀ (hμ₀le.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨Q2, l2⟩ := k2 μ₀ hμ₀ (hμ₀le.trans (min_le_right _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨max Q1 Q2, fun qStar hq qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  obtain ⟨M1, m1⟩ := l1 qStar (le_of_max_le_left hq) qin cbox hcbox Cgrid hCgrid (1 / 100) (by norm_num) (ε / 5)
    (by positivity)
  obtain ⟨M2, m2⟩ := l2 qStar (le_of_max_le_right hq) qin cbox hcbox Cgrid hCgrid
  obtain ⟨M3, hM3⟩ := exists_M0_ellIn 100
  refine ⟨max (max M1 M2) (max M3 1), fun M hM Θ ℓ hset hk E hE Λ _ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMn : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hL100 := hM3 M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) b₁ b₂ cbox Θ ℓ hset
  obtain ⟨-, hz, -, hL1, hLℓ, hs0, hsFin⟩ := assembly_setting_facts ha hb hMn hset (by linarith) hE hcube
  have hcj := m2 M hM2 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  intro S 𝒬 ℓin s₀ sFin Ω mΩ P ℱ W hW sF hsF F hFm hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RL RR G0 K
  have hdm := m1 M hM1 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hFm hPF
    ℱ' What Hdot hlaw g₀ Ytilde hYm hrule
  refine ⟨_, hdm, fun ω hωB hcont t ht0 ht1 hRR hEG hSG => ?_⟩
  have hHh : ∀ u, (Hhat ω u).IsHermitian := fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
  have hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := fun s hs =>
    QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs
  have htl : t < 1 := ht1.trans_lt hsFin
  have hRRle : ∀ u, s₀ ≤ u → u ≤ t → RR ω u := fun u hu0 hut => by
    rcases hut.lt_or_eq with h | h
    · exact ⟨QD.Lib.M8DistShared.isReachedLeft_anti h.le hRR.1, (hRR.1.2.2 u hu0 h).1⟩
    · rw [h]
      exact hRR
  intro j hj g hg z G hratio i
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hη0 : 0 < M8.eta ℓ j := hzim ▸ hz j
  have hη3 : M8.eta ℓ j ≤ 3 * (1 - t) := by
    rw [hzim] at hratio
    exact (ratio_iff (by linarith) hη0.le).1 hratio
  have hrat : ∀ u, u ≤ t → heightLength (1 - u) 0 ≤ 2 * heightLength (1 - u) (M8.param E ℓ j).im := fun u hu => by
    rw [hzim]
    exact (ratio_iff (by linarith) hη0.le).2 (by linarith)
  refine DispCtx.disp_lt (κ := ℓin ^ (-700 : ℝ)) (RR := RR ω)
    { hM := by omega
      hc := hc'
      hdeg := hdeg
      hL := hL1
      hLℓ := hLℓ
      hHc := hcont
      hHh := hHh
      hY := hY
      hs0 := hs0
      ht0 := ht0
      htF := ht1
      hF1 := hsFin
      hzim := hzim
      hη0 := hη0
      hη3 := hη3
      hκ0 := Real.rpow_nonneg (by linarith) _
      hκ := rpow_neg700_le hL100
      hdamp := ?_
      hjump := ?_
      hinit := ?_
      hU := ?_
      hUt := ?_
      hEx := ?_
      hRR := hRRle } hg i
  · intro sa sb hint u hsu hub hRu hr i' ga gu ustar hga hgu hus
    by_contra hneg
    exact hωB ⟨sa, sb, hint.1, hint.2.1, hint.2.2.1, hint.2.2.2, j, hj, u, hsu, hub, hRu, hr, i', ga, gu, ustar, hga,
      hgu, hus, hneg⟩
  · intro s hs hs0s hst hrs
    have hRRs := hRRle s hs0s hst
    obtain ⟨G, N, B, assign, xQ, hG, hbox, hYs⟩ := (hrule ω s hs).1 hRRs
    classical
    let gs : ℕ → Λ → ℂ := fun i => if h : i ≤ M8.jFin ℓ ℓin then Classical.choose (hG i h) else 0
    have hgs : ∀ i, i ≤ M8.jFin ℓ ℓin →
        IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) ∧
          G i = shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) :=
      fun i hi => by
        simp only [gs, hi, ↓reduceDIte]
        exact Classical.choose_spec (hG i hi)
    have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL1 hHh hY s
    refine ⟨gs j, (hgs j hj).1, fun g' hg' i' => ?_⟩
    have e : M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) s =
        M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s + ((1 : ℝ) : ℂ) • Ytilde ω s := by
      rw [Complex.ofReal_one, one_smul]
      exact QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL1 hs
    rw [hYs] at e
    rw [e] at hg' ⊢
    have hcor := hcj (Hhat ω s₀) (hHh s₀) (QD.Lib.RangeOne.isRangeOne_sum_direction S _) hRRs.1.1 (g₀ ω)
      hRRs.1.2.1 s hs hs0s (hst.trans ht1) _ hHl hRRs.2 G gs hgs _
      (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).1) _ _)
      (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).2) _ _) N B assign xQ hbox j hj g' hg' hrs i'
      (walkKernel S s (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))))
    rw [(hgs j hj).2] at hcor
    exact hcor
  · intro g' hg' i'
    rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ] at hg' ⊢
    obtain ⟨g'', hg'', hcl⟩ := hRR.1.1.2 j hj
    have e := QD.Lib.UpperUniqueHermitian.upperSolution_unique (by omega) (hHh s₀) hc' hdeg hs0 (ht0.trans htl.le)
      hg' hg''
    subst e
    obtain ⟨-, -, -, -, hdisp⟩ := hcl
    exact hdisp i'
  · intro u hu0 hut g' hg' i'
    exact (hEG u hu0 hut true (hRRle u hu0 hut.le) j hj g' hg').2.2.2 (hrat u hut.le) i'
  · intro hnc g' hg' i'
    rw [QD.Lib.M8Path.comparisonPath_of_not hL1 hnc] at hg' ⊢
    exact (hSG j hj g' hg').2.2.2 (hrat t le_rfl) i'
  · intro u hu0 hut
    obtain ⟨g', hg', -⟩ := (hRR.1.2.2 u hu0 hut).2 j hj
    exact ⟨g', hg'⟩

end QD.M8Distances
