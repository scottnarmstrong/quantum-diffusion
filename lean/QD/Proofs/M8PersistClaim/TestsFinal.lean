module

public import QD.Proofs.M8PersistClaim.TestsMain
public import QD.Lib.PersistShared2

/-!
# Steps 1, 3, 4: the strict tests at the reached sides (§13.5)

`tests_main`: `Shape badTests`. The constants are chosen in the order of the statement from those of Lemma 13.4 (with
`θ = 1/16`), Lemma 13.7, `M8BasicClaim` and Proposition 8.11 (`μ ≤ ε₂₀` and `2μ < δ`, the margin of the branch,
`lam_bound`;
`ℓ_in` beyond `L₀` of Proposition 8.11 and the numerical thresholds `eventually_numerics`). See `TestsMain` for the
argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

/-- **The strict tests at the reached sides**, outside an event of small `P'`-probability. -/
theorem tests_main (hinit : QD.M8Init.Stmt) (hjump : QD.M8Jump.Stmt) (hpersist : QD.Persist.Stmt)
    (hstab : QD.Stability.Stmt) (hbasic : QD.M8BasicClaim.Stmt) : Shape badTests := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μI, hμI, hμI', kI⟩ := hinit cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μJ, hμJ, -, kJ⟩ := hjump cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μB, hμB, -, kB⟩ := hbasic cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  have ha' : -2 < min a 0 := lt_min ha (by norm_num)
  have hab' : min a 0 ≤ max b 0 := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hb' : max b 0 < 2 := max_lt hb (by norm_num)
  obtain ⟨ε₂₀, hε₂₀, kP⟩ := hpersist cstar hc0 hc1 (min a 0) (max b 0) ha' hab' hb'
  obtain ⟨Cf, -, kP1⟩ := kP 1 le_rfl
  obtain ⟨δ, hδ, hδlam⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ E' ∈ Set.Icc (min a 0) (max b 0),
      1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖ :=
    ⟨_, (lam_bound ha hab hb (E := 0) ⟨min_le_right _ _, le_max_right _ _⟩).2.1,
      fun E' hE' => (lam_bound ha hab hb hE').2.2⟩
  refine ⟨min (min (min μI μJ) (min μB ε₂₀)) (δ / 4),
    lt_min (lt_min (lt_min hμI hμJ) (lt_min hμB hε₂₀)) (by positivity),
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans hμI')), fun μ hμ hμle => ?_⟩
  have hμ1 := hμle.trans (min_le_left _ _)
  have hμI2 : μ ≤ μI := hμ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμJ2 : μ ≤ μJ := hμ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμB2 : μ ≤ μB := hμ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμε : μ ≤ ε₂₀ := hμ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεμ : 2 * μ < δ := by have := hμle.trans (min_le_right _ _); linarith
  obtain ⟨nI, hnI, hnI', lI⟩ := kI μ hμ hμI2
  obtain ⟨nJ, hnJ, -, lJ⟩ := kJ μ hμ hμJ2
  obtain ⟨nB, hnB, -, lB⟩ := kB μ hμ hμB2
  refine ⟨min (min nI nJ) nB, lt_min (lt_min hnI hnJ) hnB, lt_of_le_of_lt (min_le_left _ _) ((min_le_left _ _).trans_lt hnI'),
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qI, rI⟩ := lI μ₀ hμ₀ (hμ₀le.trans ((min_le_left _ _).trans (min_le_left _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  obtain ⟨qJ, rJ⟩ := lJ μ₀ hμ₀ (hμ₀le.trans ((min_le_left _ _).trans (min_le_right _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  obtain ⟨qB, rB⟩ := lB μ₀ hμ₀ (hμ₀le.trans (min_le_right _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨qP, hqP, kP2⟩ := kP1 qpol
  refine ⟨max (max qI qJ) (max qB qP), fun qStar hq qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  obtain ⟨MI, uI⟩ := rI qStar (le_of_max_le_left (le_of_max_le_left hq)) qin cbox hcbox Cgrid hCgrid (1 / 16)
    (by norm_num)
  obtain ⟨MJ, uJ⟩ := rJ qStar (le_of_max_le_right (le_of_max_le_left hq)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨Cw, -, MB, uB⟩ := rB qStar (le_of_max_le_left (le_of_max_le_right hq)) qin cbox hcbox Cgrid hCgrid
  have hqP' : qP ≤ qStar := le_of_max_le_right (le_of_max_le_right hq)
  obtain ⟨L₀, -, kP3⟩ := kP2 (6 * Cvol + 9) (by linarith) qStar hqP' 0 []
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_numerics hCvol.le hε)
  refine ⟨max (max (max MI MJ) MB) (max 1 ((max (max L₀ L₁) 256) ^ ((9 / 10 * (10 : ℝ) ^ (-9 : ℤ))⁻¹))),
    fun M hM Θ ℓ hset hcell E hE Λ inst hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have hIu := uI M ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))) Θ ℓ hset hcell
    E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  have hJu := uJ M ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))) Θ ℓ hset hcell
    E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  have hBu := uB M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) Θ ℓ hset hcell
    E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨-, hℓin_le, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hLth : max (max L₀ L₁) 256 ≤ ℓin :=
    le_ellIn hM1 hset (by positivity) ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hL256 : 256 ≤ ℓin := (le_max_right _ _).trans hLth
  have hL₀ℓ : L₀ ≤ ℓin := (le_max_left _ _).trans ((le_max_left _ _).trans hLth)
  obtain ⟨-, hnum1, hnum2⟩ := hL₁ ℓin ((le_max_right _ _).trans ((le_max_left _ _).trans hLth))
  have hL1 : 1 ≤ ℓin := by linarith
  have hlt : ℓin < ℓ := QD.Lib.M8Shared.ellIn_lt hM1 hset (by linarith)
  obtain ⟨hs₀half, hs₀F, hF1⟩ := time_facts hL256 hlt
  have hs0 : 0 ≤ M8.startTime ℓin := by linarith
  have hΘ0 : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
  have hn3 : 0 ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hM2 : 0 ≤ (M : ℝ) ^ 2 := by positivity
  have hJS0 : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := by linarith [hord.1]
  have hℓ2C : ℓ ^ 2 ≤ ℓin ^ Cvol := by linarith
  have hℓC : ℓ ≤ ℓin ^ Cvol := (le_self_pow₀ (hL1.trans hlt.le) (by norm_num)).trans hℓ2C
  have hsIn : ((M8.startTime ℓin).toNNReal : ℝ) = M8.startTime ℓin := Real.coe_toNNReal _ hs0
  have hsF' : (sF : ℝ) = M8.finTime ℓ := hsF
  obtain ⟨T, hT⟩ := exists_corrFinset (ℓ := ℓ) hL1 (M8.startTime ℓin)
  have hcard := card_le_log hL1 hCvol.le hℓC hs0 hT
  have hε0 : (0 : ℝ) ≤ 32 * ℓin ^ (-999 : ℝ) := by positivity
  have hcardε := card_mul_eps_le hL256 (hcard.trans hnum1)
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ
    (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne')
  have hM0 : 0 < M := by omega
  have hcge : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hW' : IsBrownianFamily P[|F] ℱ' What := hlaw.2.1
  have : IsProbabilityMeasure P[|F] := hW'.1
  have hHdot := hlaw.2.2.2.1
  have hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := fun ω s hs =>
    QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs
  have hHerm : ∀ ω (u : ℝ), (hermitianBM S What u.toNNReal ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
  have hqs : 1 ≤ qStar := hqP.trans hqP'
  have hq0 : 0 < qpol := by
    have : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
    exact_mod_cast this
  have hrankb := QD.Lib.M8Shared.card_pow_le hΛ hM1 hL1 hCvol hqpol hJS0
  have hRp : M3.lengthR ℓin (1 / 10 ^ 16) = M8.radius ℓin := lengthR_radius ℓin
  obtain ⟨hR0, hRL, hR2⟩ := radius_facts hL1
  rw [← hRp] at hR0 hRL hR2
  -- the inputs at a sample of the initialized event
  have hIc : ∀ ω, M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
      (hermitianBM S What (M8.startTime ℓin).toNNReal ω) → ∀ g : ℕ → Λ → ℂ,
      (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
        (M8.param E ℓ i) (g i)) →
      (∀ j ≤ M8.jFin ℓ ℓin, M4.JumpTests (1 / 16) S (g j)
        (shiftedResolvent (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin) (M8.param E ℓ j) (g j))
        (shiftedResolvent (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin) (M8.param E ℓ j) (g j))
        ℓin (M8.eta ℓ j) (M8.startTime ℓin) qpol qStar
        (M8.qMax qStar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin)))) ∧
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar (hermitianBM S What (M8.startTime ℓin).toNNReal ω) g
        (M8.startTime ℓin) (hermitianBM S What (M8.startTime ℓin).toNNReal ω)
        (M8.qMax qStar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin))) := fun ω hA g hg =>
    ⟨fun j hj => ((hIu _ (hHerm ω _) (isRangeOne_hermitianBM S What _ ω) hA g hg).1 j hj).1,
      (hIu _ (hHerm ω _) (isRangeOne_hermitianBM S What _ ω) hA g hg).2⟩
  have hJc : ∀ ω, M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
      (hermitianBM S What (M8.startTime ℓin).toNNReal ω) →
      (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
        (M8.param E ℓ i) (g₀ ω i)) →
      JumpChangeFrom S 𝒬 E ℓ ℓin μ qpol qStar c₁ C₁ (hermitianBM S What (M8.startTime ℓin).toNNReal ω) (g₀ ω) :=
    fun ω hA hup t ht h0 h1 H hH hs G gs hG Y' hY1 hY2 N B assign xQ hB j hj gu hgu k hk =>
      ((hJu _ (hHerm ω _) (isRangeOne_hermitianBM S What _ ω) hA (g₀ ω) hup t ht h0 h1 H hH hs G gs hG Y' hY1 hY2
        N B assign xQ hB j hj 1 zero_le_one le_rfl).1 gu hgu).1 k hk
  have hBc : ∀ ω, M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
      (hermitianBM S What (M8.startTime ℓin).toNNReal ω) →
      (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
        (M8.param E ℓ i) (g₀ ω i)) →
      BasicFrom S 𝒬 E ℓ ℓin μ qpol qStar (M8.sideLength ℓ) (M3.lengthR ℓin (1 / 10 ^ 16))
        (hermitianBM S What (M8.startTime ℓin).toNNReal ω) (g₀ ω) := by
    intro ω hA hup t h0 h1 qm H hH hs j hj g hg
    rw [hRp]
    exact ⟨(hBu _ (hHerm ω _) (isRangeOne_hermitianBM S What _ ω) hA (g₀ ω) hup t h0 h1 qm H hH hs j hj g hg).1,
      (hBu _ (hHerm ω _) (isRangeOne_hermitianBM S What _ ω) hA (g₀ ω) hup t h0 h1 qm H hH hs j hj g hg).2.1⟩
  have hKU : ∀ ω, M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
      (hermitianBM S What (M8.startTime ℓin).toNNReal ω) → ∀ j ≤ M8.jFin ℓ ℓin,
      (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
        (M8.param E ℓ i) (g₀ ω i)) →
      (∀ x, M4.weightField S (g₀ ω j) x ≤ M3.lengthR ℓin (1 / 10 ^ 16) ^ 2) ∧ ∀ x₀ ψ, M3.IsUnitVec ψ →
        ℓin⁻¹ ≤ M4.testU (shiftedResolvent (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin)
          (M8.param E ℓ j) (g₀ ω j)) x₀ ψ := by
    intro ω hA j hj hup
    have hb := hBc ω hA hup _ le_rfl hs₀F.le _ _ (hHerm ω _) (hIc ω hA (g₀ ω) hup).2 j hj (g₀ ω j) (hup j hj)
    exact ⟨weightField_le hcge hdeg fun y => (hb.2.2.1 y).2, fun x₀ ψ hψ => testU_ge_of_basic' hR0 hRL hb.1 x₀ hψ⟩
  -- the initialized event
  set A : Set Ω := {ω | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
    (hermitianBM S What (M8.startTime ℓin).toNNReal ω)} with hAdef
  have hbadA : ∀ ω, badTests S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
      (Ytilde ω) (g₀ ω) sFin → ω ∈ A ∧ ∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution
        (hermitianBM S What (M8.startTime ℓin).toNNReal ω) S (M8.startTime ℓin) (M8.param E ℓ i) (g₀ ω i) := by
    rintro ω ⟨t, -, -, side, hR, -⟩
    have hRL : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
        (Ytilde ω) (g₀ ω) t := by
      cases side
      · exact hR
      · exact hR.1
    exact ⟨hRL.1, hRL.2.1⟩
  rcases A.eq_empty_or_nonempty with hAe | ⟨ω', hω'⟩
  · refine le_trans (measure_mono fun ω hω => ?_) (by rw [measure_empty]; exact zero_le : P[|F] ∅ ≤ _)
    have h := (hbadA ω hω).1
    rw [hAe] at h
    exact h
  have hs1 : M8.startTime ℓin ≤ 1 := by linarith
  have hqs₀ : qmaxP qStar T (M8.startTime ℓin).toNNReal =
      M8.qMax qStar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin)) - 3 := by
    rw [qmaxP_of_corr hL1 hT qStar (t := (M8.startTime ℓin).toNNReal) (by rw [hsIn]) (by rw [hsIn]; exact Or.inl rfl),
      hsIn]
  have hAm : MeasurableSet[ℱ' (M8.startTime ℓin).toNNReal] A := by
    have hm := measurable_hatPath (S := S) hW'.2.2.2.1 (M8.startTime ℓin).toNNReal
    rw [hsIn] at hm
    exact hm (QD.Lib.InitialMeasurable.measurableSet_initialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs)
  -- Proposition 8.11 at each `z_j`
  have hPj : ∀ j ≤ M8.jFin ℓ ℓin, P[|F] {ω | PBad c (M8.sideLength ℓ) ℓin (M3.lengthR ℓin (1 / 10 ^ 16)) μ
      (M8.param E ℓ j) (M8.startTime ℓin).toNNReal sF qpol qStar T
      (QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
        (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω))
      (shiftedResolvent (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω) S
        (M8.startTime ℓin) (M8.param E ℓ j) (QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
          (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω)))
      (fun t => inputPath A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω' t ω)} ≤
      ENNReal.ofReal (Real.exp (-(ℓin ^ (4 / 10 ^ 5 : ℝ)))) := by
    intro j hj
    have hηj : 0 < M8.eta ℓ j := QD.Lib.PersistShared2.eta_pos (by linarith) j
    have hηi : 0 < (M8.param E ℓ j).im := by rw [param_im]; exact hηj
    have hη1 : (M8.param E ℓ j).im ≤ 1 := by
      rw [param_im]; exact QD.Lib.M8Shared.eta_le_one hℓ1 (by linarith) hj
    have hset' := isOrbitalSetting_of (A := A) (ℓ := ℓ) (Y := Ytilde) (ω' := ω') hstab hc0 hc1 hc hdeg hM0 hΛ hbox
      hW' (I := Set.Icc (min a 0) (max b 0)) (QD.Lib.M8Shared.param_re_mem hE hF1.le j) hηi hη1 hs₀half hsIn
      (by rw [hsF']; exact hs₀F) (by rw [hsF']; exact hF1.le) (by linarith) hℓin_le hsF' hT hAm hY hYH
    have h := kP3 (1 / 10 ^ 16) (by norm_num) le_rfl ℓin hL₀ℓ μ hμ hμε (M8.sideLength ℓ) Λ c M hM1
      (M8.param E ℓ j).re (M8.param E ℓ j).im (M8.startTime ℓin) (M8.startTime ℓin).toNNReal sF false 0 T
      (qmaxP qStar T) (qStar + 3 * T.card) Ω mΩ P[|F] ℱ' What
      (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω')
      (fun ω => QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
        (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω))
      (inputPath A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω')
      (fun t ω => QD.Lib.BranchSel.branchSel S t (M8.param E ℓ j)
        (inputPath A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω' t ω))
      (preInput A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω')
      (fun t ω => QD.Lib.BranchSel.branchSel S t (M8.param E ℓ j)
        (preInput A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω' t ω))
      hset' (fun h => absurd h Bool.false_ne_true)
      (fun _ => jumpSystem_of T hΛ hM1 hL1 hCvol hqpol hJS0 (by rw [hsF']; exact hF1) hqs)
      (fun _ _ h => QD.Lib.BranchSel.branchSel_spec h) (ae_tendsto_preInput hW' hL1 T)
      (fun _ _ _ h => QD.Lib.BranchSel.branchSel_spec h) (fun h => absurd h Bool.false_ne_true)
      (fun _ => persistP2_of qStar (by linarith) hCvol.le hℓin_le hℓ2C hηi.le hsIn hsF' hcard)
      (fun _ ω => persistP3_sample (Hc := fun ω s => hermitianBM S What s.toNNReal ω) (Hd := fun ω u => Hdot u ω)
        hstab hc0 hc1 hbox hc hdeg hM0 hL1 hℓin_le hF1 hq0 (hrule ω) (fun u => hHdot u ω) (hHerm ω) (hYH ω) hj hηj
        (hJc ω) (hKU ω · j hj) (by positivity) hR2 hrankb hT (Finset.filter_subset _ _)
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hε0).trans hcardε))
      (tests_start_all hω' hsIn fun ω hA => by
        rw [hqs₀]
        exact tests_start hstab hc0 hc1 hbox hc hdeg hM0 hL256 hℓin_le hq0 (hrule ω) (fun u => hHdot u ω) (hHerm ω)
          (hYH ω) hj hηj (fun g hg => (hIc ω hA g hg).1 j hj) (hJc ω hA) (hKU ω hA j hj) (by positivity) hR2 hrankb)
      Set.univ MeasurableSet.univ
    refine (measure_mono ?_).trans (h.trans_eq ?_)
    · intro ω hω
      exact ⟨Set.mem_univ ω, hω⟩
    · rw [measure_univ, mul_one]
  -- the null set where `Ĥ` is not continuous
  have hN : P[|F] {ω | ¬ Continuous fun s : ℝ => hermitianBM S What s.toNNReal ω} = 0 :=
    ae_iff.1 (ae_continuous_hermitianBM hW' S)
  have hcov : {ω | badTests S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
      (Ytilde ω) (g₀ ω) sFin} ⊆ {ω | ¬ Continuous fun s : ℝ => hermitianBM S What s.toNNReal ω} ∪
      ⋃ j ∈ Finset.range (M8.jFin ℓ ℓin + 1), {ω | PBad c (M8.sideLength ℓ) ℓin (M3.lengthR ℓin (1 / 10 ^ 16)) μ
        (M8.param E ℓ j) (M8.startTime ℓin).toNNReal sF qpol qStar T
        (QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
          (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω))
        (shiftedResolvent (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω) S
          (M8.startTime ℓin) (M8.param E ℓ j) (QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
            (initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω)))
        (fun t => inputPath A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) Ytilde ω' t ω)} := by
    intro ω hω
    by_cases hcont : Continuous fun s : ℝ => hermitianBM S What s.toNNReal ω
    · right
      obtain ⟨hA, hup⟩ := hbadA ω hω
      obtain ⟨j, hj, hpb⟩ := pbad_of_badTests hstab hc0 hc1 hbox hc hdeg hM0 hL256 hℓin_le hF1 hq0 hR0 hδ hεμ
        (fun j => (lam_bound ha hab hb (QD.Lib.M8Shared.param_re_mem hE hF1.le j)).1)
        (fun j => hδlam _ (QD.Lib.M8Shared.param_re_mem hE hF1.le j)) hcont (hHerm ω) (hYH ω) (hBc ω hA)
        (fun hup => (hIc ω hA (g₀ ω) hup).2) hsIn hsF' hT hω
      refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
      have e1 : initInput A (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω) ω' ω =
          hermitianBM S What (M8.startTime ℓin).toNNReal ω := initInput_of_mem hA
      have e2 : QD.Lib.BranchSel.branchSel S (M8.startTime ℓin) (M8.param E ℓ j)
          (hermitianBM S What (M8.startTime ℓin).toNNReal ω) = g₀ ω j :=
        branchSel_of_upper hcge hdeg hM0 (hHerm ω _) hs0 hs1 (hup j hj)
      have e3 : (fun t : ℝ≥0 => inputPath A ℓ ℓin (M8.startTime ℓin) (fun ω s => hermitianBM S What s.toNNReal ω)
          Ytilde ω' t ω) = fun t : ℝ≥0 => M8.comparisonPath ℓ ℓin (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) t :=
        funext fun t => inputPath_of_mem hA
      rw [Set.mem_ofPred_eq, e3, e1, e2]
      exact hpb
    · left
      exact hcont
  have hjf := (QD.Lib.M8Shared.jFin_facts hL1 hCvol.le (by linarith) hℓ2C).1
  calc _ ≤ _ := measure_mono hcov
    _ ≤ _ := measure_union_le _ _
    _ ≤ 0 + ∑ j ∈ Finset.range (M8.jFin ℓ ℓin + 1), ENNReal.ofReal (Real.exp (-(ℓin ^ (4 / 10 ^ 5 : ℝ)))) :=
        add_le_add hN.le ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun j hj => hPj j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
    _ = ENNReal.ofReal (((M8.jFin ℓ ℓin + 1 : ℕ) : ℝ) * Real.exp (-(ℓin ^ (4 / 10 ^ 5 : ℝ)))) := by
        rw [zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hnum2)
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end QD.M8PersistClaim
