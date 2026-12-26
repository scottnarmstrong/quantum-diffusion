module

public import QD.Proofs.M8Square.NumFields
public import QD.Proofs.M8Square.DriftGood
public import QD.Proofs.M8Square.Final
public import QD.Lib.EnergyMargin
public import QD.Lib.M8ParamMk

/-!
# Lemma 13.10, item (8): `num_claim`

The constants: `C_f, C_k, C_U, C_V, L₀, ε₀` from `drift_live` at `[min(a,0), max(b,0)]` (`C_f ≥ 1`), `δ` from the energy
margin of `[a, b]`, `A' = max(|a|, |b|)`; `μ_max = min(ε₀, δ/4, 1/16, μ_J)` and `μ₀,max = min(μ/2, μ₀_J)`,
`q_* ≥ max(q_J, 1)` (`μ_J`, `μ₀_J`, `q_J`, `M_J` from `jump_at`); `C = boundConst K`; `M₀` beyond `M_J`, beyond the `M`
with `M^{9·10^{-10}} ≥` the threshold of `LargeL`, and beyond the growth of `ellIn_le_nObs`. `numHyp_of` gives every
field of `NumHyp`.
-/

@[expose] public section

open Filter QD.Lib.M8Shared

namespace QD.M8Square

open QD.Lib.M8SquareShared

variable {d : Det} {K : DriftConsts}

lemma boundConst_pos (hCf : 0 < K.Cf) : 0 < boundConst K := by
  unfold boundConst
  have h2 : 0 < 1 + K.Cf⁻¹ := by have := inv_pos.2 hCf; linarith
  have h3 : 0 ≤ 256 * K.Cf * K.Ck ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hCf.le) (sq_nonneg _)
  have h4 : 0 < 3 * ((1 + K.Cf) * 36 + 256 * K.Cf * K.Ck ^ 2 + 1) + 1 := by nlinarith
  exact add_pos (by nlinarith) (mul_pos h2 h4)

lemma radius_eq : M8.radius d.ℓin = d.ℓin ^ rExp := rfl

lemma radius_inv_le (hR : 2 ≤ d.ℓin ^ rExp) (hθ : d.ℓin ^ (-0.01 : ℝ) ≤ ((d.ℓin ^ rExp) ^ 2)⁻¹ / 10) :
    (M8.radius d.ℓin ^ 2)⁻¹ ≤ (M8.radius d.ℓin)⁻¹ - d.ℓin ^ (-0.01 : ℝ) := by
  rw [radius_eq]
  set R := d.ℓin ^ rExp
  have hx : R⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hx0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  rw [← inv_pow] at hθ ⊢
  nlinarith

lemma log_side_le (hD : DetHyp d) (hM1 : 1 ≤ d.M) (hL0 : 0 < d.ℓin) (hl : d.Cvol * Real.log d.ℓin ≤ d.ℓin ^ rExp) :
    Real.log ((M8.sideLength d.ℓ : ℝ) + d.M) ≤ M8.radius d.ℓin := by
  have hM : (1 : ℝ) ≤ d.M := by exact_mod_cast hM1
  have hpos : 0 < (M8.sideLength d.ℓ : ℝ) + d.M := by linarith [Nat.cast_nonneg (α := ℝ) (M8.sideLength d.ℓ)]
  have h2 := Real.log_le_log hpos (side_add_le hD)
  rw [Real.log_rpow hL0] at h2
  rw [radius_eq]
  linarith

/-- The fields on the energy: `√s_fin E ∈ [min(a,0), max(b,0)]`, `|√s_fin E| ≤ A' < 2`. -/
lemma energy_of (hD : DetHyp d) (hsF1 : d.sFin < 1) (hA : K.A' = max |d.a| |d.b|) :
    √(M8.finTime d.ℓ) * d.E ∈ Set.Icc (min d.a 0) (max d.b 0) ∧ |√(M8.finTime d.ℓ)| ≤ 1 ∧
      |√(M8.finTime d.ℓ) * d.E| ≤ K.A' ∧ K.A' < 2 := by
  have hsq0 : 0 ≤ √(M8.finTime d.ℓ) := Real.sqrt_nonneg _
  have hsq1 : √(M8.finTime d.ℓ) ≤ 1 := by rw [Real.sqrt_le_one]; exact hsF1.le
  have hE' := param_re_mem hD.hE hsF1.le 0
  rw [QD.Lib.M8ParamMk.param_eq_mk] at hE'
  refine ⟨hE', by rw [abs_of_nonneg hsq0]; exact hsq1, ?_, ?_⟩
  · rw [hA, abs_mul, abs_of_nonneg hsq0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsq1).trans (abs_le_max_abs_abs hD.hE.1 hD.hE.2)
  · have := hD.hab
    have := hD.ha
    have := hD.hb
    rw [hA]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **Every field of `NumHyp`.** -/
theorem numHyp_of (hD : DetHyp d) (hCf : 0 < K.Cf) (hCf1 : 1 ≤ K.Cf) (hCk : 0 < K.Ck) (hCU : 0 < K.CU)
    (hCV : 0 < K.CV) (hL₀ : 2 ≤ K.L₀) (hDL : DriftLiveAt d.cstar (min d.a 0) (max d.b 0) K.Cf K.Ck K.CU K.CV K.L₀ K.ε₀)
    (hδ : 0 < K.δ) (hA : K.A' = max |d.a| |d.b|)
    (hmar : ∀ E ∈ Set.Icc d.a d.b, ∀ t : ℝ, |t| ≤ 1 →
      (t * E) ^ 2 < 4 ∧ 1 / 2 + K.δ ≤ ‖(mscBoundary (t * E) * mscBoundary (t * E))⁻¹ - 1 / 2‖)
    (hμε : d.μ ≤ K.ε₀) (hμδ : 2 * d.μ < K.δ) (hqs : 1 ≤ d.qStar) (hC : boundConst K ≤ d.C)
    (hl : LargeL K d.Cvol d.ℓin) (hn : d.ℓin ≤ d.nobs) (hM1 : 1 ≤ d.M) : NumHyp d K := by
  have h28 := hl.h28
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hD.hsetup
  have hL1 : 1 ≤ d.ℓin := by linarith
  have hL0 : 0 < d.ℓin := by linarith
  have hℓ0 : 0 < d.ℓ := by linarith
  have hst : M8.startTime d.ℓin ≤ M8.finTime d.ℓ := by
    have := Real.rpow_le_rpow_of_nonpos hL0 hLℓ (by norm_num : (-2 : ℝ) ≤ 0)
    unfold M8.startTime M8.finTime
    linarith
  obtain ⟨-, -, -, hs₀, hs₀F, hsF1, -, -, -, -, -, hqv, hq1, -, -, -, -⟩ :=
    setting_numbers (Λ := d.Λ) hM1 hD.hsetup h28 hD.hCvol hD.hqpol hD.hord hD.hΛ le_rfl hst (Nat.zero_le d.jfin)
  have hη : ∀ j, 0 < M8.eta d.ℓ j := fun j => mul_pos (by positivity) (Real.rpow_pos_of_pos hℓ0 _)
  have hη1 : ∀ j ≤ d.jfin, M8.eta d.ℓ j ≤ 1 := fun j hj => eta_le_one hℓ1 h28 hj
  obtain ⟨hE', habs, hre, hA2⟩ := energy_of hD hsF1 hA
  obtain ⟨hE4, hlam⟩ := hmar d.E hD.hE _ habs
  obtain ⟨hhn, hhL, hh0⟩ := heights_of hL1 hℓ1 hLℓ hsF1 hn
  have hjf := jfin_le hD hL1 hℓ1
  have hR := hl.hR
  refine
    { hDL := hDL
      hCf := hCf
      hCf1 := hCf1
      hCk := hCk
      hCU := hCU
      hCV := hCV
      hL₀ := hL₀
      hL := hl.hL₀
      hR := (by norm_num : (1 : ℝ) ≤ 2).trans hR
      hμε := hμε
      hμδ := hμδ
      hδ := hδ
      hM := hM1
      hbox := ?_
      hE := hE'
      hA' := hA2
      hre := hre
      hLA := hl.hA
      hE4 := hE4.le
      hlam := hlam
      hη := hη
      hη1 := hη1
      hs₀ := hs₀
      hs₀F := hs₀F
      hsF1 := hsF1
      hq1 := hq1
      hqv := hqv
      hqs1 := hqs
      hυ1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
      hβ := (beta0_le hCU hCV hL1).trans hl.hβ
      hpar := fun j hj => ?_
      hκ := kappa_le hD hCf hCU hCV hl hLℓ
      hC := hC
      hCfL := hl.hCf
      hRL := hl.hR2
      hjL := ?_
      hn1 := by linarith
      hLℓ := hLℓ
      hRb := ?_
      hRi := radius_inv_le hR hl.hθ
      hlog := log_side_le hD hM1 hL0 hl.hlog
      hθ := hl.hθ
      hhn := hhn
      hhL := hhL
      hh0 := hh0 }
  · exact QD.Lib.CubeBox.isBox_of_isCubeOfSide hD.hΛ (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _))
  · exact ⟨d.cstar, min d.a 0, max d.b 0, hD.hc0, hD.hc1, lt_min hD.ha (by norm_num),
      (min_le_right _ _).trans (le_max_right _ _), max_lt hD.hb (by norm_num), ⟨_, hD.hΛ⟩, hD.hcond, hD.hdeg, hM1, hE',
      (hη j).le, hη1 j hj⟩
  · have := hl.hlog
    have := hl.hR2
    nlinarith
  · rw [radius_eq]
    have h2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ d.ℓin ^ rExp)
    rw [sq]
    refine le_trans (add_le_add le_rfl (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))) (le_trans ?_ h2)
    linarith

/-- `M` so large that `ℓ_in ≥ M^{9·10^{-10}}` passes the threshold of `LargeL` and `ℓ_in ≤ n_obs`. -/
lemma exists_large_M (K : DriftConsts) (Cvol cbox : ℝ) (hcbox : 0 < cbox) (hCU : 0 < K.CU) (hCV : 0 < K.CV)
    (hCf : 0 < K.Cf) : ∃ N : ℕ, ∀ M : ℕ, N ≤ M → 1 ≤ M ∧
      (∀ L : ℝ, (M : ℝ) ^ (9 / 10 * (10 : ℝ) ^ (-9 : ℤ)) ≤ L → LargeL K Cvol L) ∧
      2 ≤ (M : ℝ) ^ (0.72 : ℝ) ∧
      ((M : ℝ) ^ (10 : ℝ) ^ (-9 : ℤ) + 1) * (1 + Real.log M) ≤ cbox * (M : ℝ) ^ (0.9 : ℝ) := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_largeL K Cvol hCU hCV hCf)
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_nObs cbox hcbox)).and (eventually_ge_atTop 1)))
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hN M hM
  exact ⟨h4, fun L hL => hL₁ L (h1.trans hL), h2, h3⟩

/-- **`num_claim`.** -/
theorem num_claim (hin : Inputs) : NumClaim FullHyp := by
  obtain ⟨-, -, hBr, -, -, -, hRes, hJump, hWeight, hWard, horb, -, -, hDrift, hInp, hBasic, -⟩ := hin
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨Cf, Ck, CU, CV, L₀, ε₀, hCf, hCf1, hCk, hCU, hCV, hL₀, hε₀, hDL⟩ :=
    exists_driftLiveAt (a := min a 0) (b := max b 0) hWard hBr hDrift hRes hInp hc0 hc1 (lt_min ha (by norm_num))
      ((min_le_right _ _).trans (le_max_right _ _)) (max_lt hb (by norm_num))
  obtain ⟨δ, m, hδ, -, hmar⟩ := QD.Lib.EnergyMargin.exists_margin_Icc ha hab hb
  let K : DriftConsts := ⟨Cf, Ck, CU, CV, L₀, ε₀, δ, max |a| |b|⟩
  obtain ⟨μJ, hμJ, hJ1⟩ := jump_at hJump hWeight hBasic hWard horb cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁
    hc₁' hC₁
  refine ⟨min (min ε₀ (δ / 4)) (min (1 / 16) μJ), lt_min (lt_min hε₀ (by positivity)) (lt_min (by norm_num) hμJ),
    (min_le_right _ _).trans (min_le_left _ _), fun μ hμ0 hμ => ?_⟩
  have hμε : μ ≤ ε₀ := hμ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμδ : μ ≤ δ / 4 := hμ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ16 : μ ≤ 1 / 16 := hμ.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨μ₀J, hμ₀J, hJ2⟩ := hJ1 μ hμ0 (hμ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min (μ / 2) μ₀J, lt_min (half_pos hμ0) hμ₀J, (min_le_left _ _).trans_lt (half_lt_self hμ0),
    fun μ₀ hμ₀0 hμ₀ b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qJ, hJ3⟩ := hJ2 μ₀ hμ₀0 (hμ₀.trans (min_le_right _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨max qJ 1, fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨MJ, hJ4⟩ := hJ3 qStar ((le_max_left _ _).trans hq) qin cbox hcbox Cgrid hCgrid
  refine ⟨boundConst K, boundConst_pos (K := K) hCf, ?_⟩
  obtain ⟨N, hN⟩ := exists_large_M K Cvol cbox hcbox hCU hCV hCf
  refine ⟨max MJ N, fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hMN : N ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  obtain ⟨hM1, hlarge, h72, hgrow⟩ := hN M hMN
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hD : DetHyp ⟨cstar, a, b, Cpr, c₁, C₁, μ, μ₀, b₁, b₂, Cvol, qpol, qStar, qin, cbox, Cgrid, boundConst K, M, Θ,
      ℓ, E, Λ, inferInstance, Λobs, c, 𝒢⟩ :=
    ⟨hc0, hc1, ha, hab, hb, hCpr, hc₁, hc₁', hC₁, hμ0, hμ16, hμ₀0,
      hμ₀.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hμ0)),
      hb₁, hb₁₂, hCvol, hqpol, hcbox, hCgrid, boundConst_pos (K := K) hCf, hset, hcell, hE, hΛ, hobs, hΛobs, hc,
      hdeg, h𝒢, hord⟩
  refine ⟨hD, hJ4 M ((le_max_left _ _).trans hM) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord, K,
    numHyp_of hD hCf hCf1 hCk hCU hCV hL₀ hDL hδ rfl (fun E hE t ht => ⟨(hmar E hE t ht).1, (hmar E hE t ht).2.1⟩)
      hμε (by linarith) ((le_max_right _ _).trans hq) le_rfl
      (hlarge _ (QD.Lib.M8Lengths.ellIn_bounds hM1 hset).1) (ellIn_le_nObs hset hcell hM1r h72 hgrow) hM1⟩

end QD.M8Square
