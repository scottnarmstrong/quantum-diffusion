module

public import QD.Proofs.M8Distances.Step3Reduce
public import QD.Proofs.M8Distances.Step3Numerics
public import QD.Proofs.M8Distances.Step3LocBound
public import QD.Proofs.M8Distances.Step3EventLe
public import QD.Proofs.M8Distances.Step3StopBuild
public import QD.Proofs.M8Distances.Step3Open
public import QD.Proofs.M8Distances.Step3Window
public import QD.Proofs.M8Distances.Step3Large
public import QD.Proofs.M8Distances.Step3LocGeom
public import QD.Lib.CubeBox
public import QD.Lib.SiteFacts
public import QD.Lib.EnergyMargin
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Lengths

/-!
# Lemma 13.8, Step 3: the per-interval bound from the tails at the stop

`perInterval_of_sample` (`hStab`, `hAug`, `hExit`, `hRC`): `PerIntervalBound` from `SampleBound` (the bound at a sample of
the stop). Constants: `SampleBound` is taken on `I' = [min(a, 0), max(b, 0)]` (`E' = √(s_fin)E ∈ I'`, `param_facts`);
`μ_max = min(μ₁, δ/4, 1/4)` (`δ` the margin of `exists_margin_Icc`, for `stop_live`); `q*₀ = ⌈q₀⌉`; `L₀` the maximum of the
threshold of `SampleBound`, of `radius_facts`, of `denom_le`, `28` and `1024/(4 - A'²)` (`A' = max(-a, b)`). At one
`(K, [c', c''), j, s')` (`setting_facts`, `interval_times`): the event lies on `t ∈ (c', c'')` (`event_subset_open`);
`exists_stopSet` gives the null set `N` (with `n = ⌈ℓ⌉` for the good set, `heightLength_le_ell`); at a sample of the event
off `N` (`measure_le_of_sample`), its `StopSet` and the insertion boxes of the correction rule at `c'`
(`exists_boxes_of_reached`) give the bound `ε/D`, `D = 5K_corr(j_fin + 1)|mesh|`, by `SampleBound`. `four_shares_le`: four
shares `ε/(4D)` make `ε/D` (used by `sampleBound_of_loc`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

/-- `h_j(τ) ≤ ℓ` for `τ ≥ 0` (`η_j ≥ ℓ^{-2}`). -/
lemma heightLength_le_ell {ℓ τ : ℝ} {j : ℕ} (hℓ : 1 ≤ ℓ) (hτ : 0 ≤ τ) : heightLength τ (M8.eta ℓ j) ≤ ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have h2 : ℓ ^ (-2 : ℝ) ≤ M8.eta ℓ j := by
    unfold M8.eta
    exact le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ (by norm_num))
  have hp : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have h : (τ + M8.eta ℓ j) ^ (-(1 / 2 : ℝ)) ≤ (ℓ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num)
  rw [← Real.rpow_mul hℓ0.le] at h
  norm_num at h
  exact h

/-- Four shares `ε/(4D)` make `ε/D`. -/
lemma four_shares_le {x₁ x₂ x₃ x₄ : ℝ≥0∞} {ε D : ℝ} (hD : 0 < D) (hε : 0 < ε) (h₁ : x₁ ≤ ENNReal.ofReal (ε / (4 * D)))
    (h₂ : x₂ ≤ ENNReal.ofReal (ε / (4 * D))) (h₃ : x₃ ≤ ENNReal.ofReal (ε / (4 * D)))
    (h₄ : x₄ ≤ ENNReal.ofReal (ε / (4 * D))) : x₁ + x₂ + x₃ + x₄ ≤ ENNReal.ofReal (ε / D) := by
  have h0 : 0 ≤ ε / (4 * D) := by positivity
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-- The orders of the setting: `ℓ_in ≤ ℓ`, `1 ≤ ℓ`, `Θ ≥ 0` and `ℓ², M², n³ ≤ ℓ_in^{C_vol}`. -/
lemma setting_facts {M : ℕ} {b₁ b₂ cbox Θ ℓ Cvol : ℝ} {qpol qStar qin : ℕ} (hM : 1 ≤ M)
    (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ)
    (hord : M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin) :
    M8.ellIn M Θ ≤ ℓ ∧ 1 ≤ ℓ ∧ 0 ≤ Θ ∧ ℓ ^ 2 ≤ M8.ellIn M Θ ^ Cvol ∧ (M : ℝ) ^ 2 ≤ M8.ellIn M Θ ^ Cvol ∧
      (M8.sideLength ℓ : ℝ) ^ 3 ≤ M8.ellIn M Θ ^ Cvol := by
  obtain ⟨-, hℓinℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM hset
  have hΘ0 : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
  have hn0 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have h := hord.1
  refine ⟨hℓinℓ, hℓ1, hΘ0, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (M : ℝ), sq_nonneg ℓ]

/-- The times of one interval: `s₀ ≤ c'`, `c' ≥ 0`, `c'' < 1`, `s' ≤ 1` and `1 - c' ≤ 4(1 - c'')`. -/
lemma interval_times {ℓ ℓin c' c'' s' : ℝ} {Cm : ℕ} (hL1 : 1 ≤ ℓin) (hℓ : ℓin ≤ ℓ)
    (hint : IsCorrectionInterval ℓ ℓin c' c'') (hs' : s' ∈ meshHorizons ℓ ℓin Cm) :
    M8.startTime ℓin ≤ c' ∧ 0 ≤ c' ∧ c'' ≤ M8.finTime ℓ ∧ M8.finTime ℓ < 1 ∧ s' ≤ M8.finTime ℓ ∧
      1 - c' ≤ 4 * (1 - c'') := by
  have hL0 : 0 < ℓin := by linarith
  obtain ⟨hc'C, hc''C, hlt, hcons⟩ := hint
  have hs0c' : M8.startTime ℓin ≤ c' := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL1 hℓ hc'C
  have hsF1 : M8.finTime ℓ < 1 := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < ℓ) (-2 : ℝ)
    unfold M8.finTime
    linarith
  have hs00 : 0 ≤ M8.startTime ℓin := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : (-2 : ℝ) ≤ 0)
    unfold M8.startTime
    linarith
  refine ⟨hs0c', hs00.trans hs0c', QD.Lib.M8GoodSet.le_finTime hL0 hℓ hc''C, hsF1, ?_,
    QD.Lib.M8GoodSet.one_sub_le_four_mul hL0 hℓ hc'C hc''C hlt hcons⟩
  rcases hs' with ⟨-, h⟩ | h
  · exact h
  · exact QD.Lib.M8GoodSet.le_finTime hL0 hℓ h

/-- The parameter `E' = √(s_fin)E`: `|E'| ≤ max(-a, b)` and `E' ∈ [min(a, 0), max(b, 0)]`. -/
lemma param_facts {a b E t : ℝ} (hE : E ∈ Icc a b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t * E| ≤ max (-a) b ∧ t * E ∈ Icc (min a 0) (max b 0) := by
  have hEA : |E| ≤ max (-a) b :=
    abs_le.2 ⟨by linarith [le_max_left (-a) b, hE.1], hE.2.trans (le_max_right _ _)⟩
  refine ⟨?_, mul_mem_Icc_min_max hE ht0 ht1⟩
  rw [abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg E]

/-- **The per-interval bound from the bound at a sample of the stop**. See the module docstring. -/
theorem perInterval_of_sample (hStab : QD.Stability.Stmt) (hAug : QD.AugmentBrownian.Stmt)
    (hExit : QD.ExitStopping.Stmt) (hRC : QD.BrownianRightCont.Stmt) (hsample : SampleBound) : PerIntervalBound := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ₁, hμ₁, hS⟩ := hsample cstar hc0 hc1 (min a 0) (max b 0) (lt_min ha (by norm_num))
    ((min_le_right _ _).trans (le_max_right _ _)) (max_lt hb (by norm_num)) c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨δm, _m, hδm, -, hmarg⟩ := QD.Lib.EnergyMargin.exists_margin_Icc ha hab hb
  refine ⟨min μ₁ (min (δm / 4) (1 / 4)), by positivity, ?_⟩
  intro μ hμ0 hμm μ₀ h0 h01 b₁ b₂ hb1 hb12 Cvol hCvol qpol hq Cm
  have hμ1 : μ ≤ μ₁ := hμm.trans (min_le_left _ _)
  have hμ4 : μ ≤ 1 / 4 := hμm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμδ : 2 * μ < δm := by
    have : μ ≤ δm / 4 := hμm.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  obtain ⟨q₀, hS⟩ := hS Cvol hCvol
  refine ⟨⌈q₀⌉₊, fun qStar hqs qin cbox hcb Cgrid hCg ε hε => ?_⟩
  obtain ⟨LS, hS⟩ := hS Cm Cgrid hCg ε hε
  obtain ⟨LR, -, hR⟩ := radius_facts Cvol
  obtain ⟨LD, -, hDen⟩ := denom_le hCvol.le Cm
  refine ⟨max (max LS (max LR LD)) (max 28 (1024 / (4 - max (-a) b ^ 2))), ?_⟩
  intro M hM Θ ℓ hset hLin hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 hgrid hord S 𝒬 ℓin s₀ sFin jfin Ω mΩ P ℱ
    W hWB sF hsF F hFm hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RL RR Reached Hside G0 K c' c'' hint j hj s'
    hs' hcs'
  obtain ⟨hℓinℓ, hℓ1, hΘ0, hℓ2, hM2, hn3⟩ := setting_facts hM hset hord
  have hLS : LS ≤ ℓin := ((le_max_left _ _).trans (le_max_left _ _)).trans hLin
  have hL28 : 28 ≤ ℓin := ((le_max_left _ _).trans (le_max_right _ _)).trans hLin
  have hLA : 1024 / (4 - max (-a) b ^ 2) ≤ ℓin := ((le_max_right _ _).trans (le_max_right _ _)).trans hLin
  obtain ⟨hRb, hRi, hlogR, -⟩ := hR ℓin ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hLin)
  have hden := hDen ℓin ℓ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hLin) hℓ1 hℓ2
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : 0 < ℓin := by linarith
  obtain ⟨hs0c', hc'0, hc''F, hsF1, hs'F, h4⟩ := interval_times hL1 hℓinℓ hint hs'
  obtain ⟨hc'C, -, hlt, hcons⟩ := hint
  obtain ⟨sa, rfl⟩ : ∃ sa : ℝ≥0, (sa : ℝ) = c' := ⟨⟨c', hc'0⟩, rfl⟩
  obtain ⟨sb, rfl⟩ : ∃ sb : ℝ≥0, (sb : ℝ) = c'' := ⟨⟨c'', hc'0.trans hlt.le⟩, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ≥0, (s₁ : ℝ) = min s' sb := ⟨⟨min s' sb, le_min (hc'0.trans hcs') sb.2⟩, rfl⟩
  have hsb1 : (sb : ℝ) < 1 := hc''F.trans_lt hsF1
  have hsas₁ : sa ≤ s₁ := by rw [← NNReal.coe_le_coe, hs₁]; exact le_min hcs' hlt.le
  have hsq0 : 0 ≤ Real.sqrt sFin := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt sFin ≤ 1 := Real.sqrt_le_one.2 hsF1.le
  obtain ⟨hre, hE'I⟩ := param_facts hE hsq0 hsq1
  have hz : M8.param E ℓ j = ⟨Real.sqrt sFin * E, M8.eta ℓ j⟩ :=
    Complex.ext (by simp [M8.param, sFin]) (by simp [M8.param])
  have hη : 0 < M8.eta ℓ j := by unfold M8.eta; positivity
  have hη1 : M8.eta ℓ j ≤ 1 := QD.Lib.M8Shared.eta_le_one hℓ1 hL28 hj
  have hA : max (-a) b < 2 := max_lt (by linarith) hb
  have hlam := (hmarg E hE (Real.sqrt sFin) (by rw [abs_of_nonneg hsq0]; exact hsq1)).2.1
  have hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian :=
    fun ω s hs => QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ (one_le_sideLength hℓ1)
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hhn : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ (⌈ℓ⌉₊ : ℕ) :=
    fun u _ h2 => (heightLength_le_ell hℓ1 (by linarith)).trans (Nat.le_ceil ℓ)
  have hLh : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j) :=
    fun u h1 h2 => half_le_heightLength hL1 hℓinℓ hj (hs0c'.trans h1) (by linarith)
  have hlog := log_le_radius hord hΘ0 (one_le_sideLength hℓ1) hM hL0 hlogR
  obtain ⟨N, hN0, hNs⟩ := exists_stopSet hStab hAug hRC hExit hc0 hc1 hbox hc hdeg hM 𝒢 (Cpr := Cpr) (qin := qin)
    (μ₀ := μ₀) (Λobs := Λobs) (qpol := qpol) (qstar := qStar) (n := ⌈ℓ⌉₊) (n' := M8.sideLength ℓ) hL1 hℓinℓ hj hz hη
    hη1 hA hre hδm hlam hμδ hμ4 hLA (by positivity) (Nat.cast_nonneg _) hRb hRi hlog hlt hs0c' hsb1.le hcons hhn hLh
    hlaw.2.1 hYm hYH g₀
  have hK0 : (0 : ℝ) < kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL1
  have hmesh : (0 : ℝ) < (meshHorizons ℓ ℓin Cm).ncard := by
    exact_mod_cast one_le_ncard_meshHorizons (ℓ := ℓ) hL1 Cm
  refine (measure_mono (event_subset_open RL _ (fun ω t => M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) hL0.le
    (Nat.cast_nonneg _) (fun ω g₁ g₂ h₁ h₂ => QD.Lib.UpperUniqueHermitian.upperSolution_unique hM
      (QD.Lib.M8Stretch.isHermitian_comparisonPath hL1 (fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω)
        (hYH ω) _) hc' hdeg hc'0 (by linarith) h₁ h₂))).trans ?_
  refine measure_le_of_sample hN0 (fun ωp hωp hωN => ?_)
  obtain ⟨tp, htp1, -, hRLp, -⟩ := hωp
  obtain ⟨W', σ, H', g, hSS, -, hle'⟩ := hNs ωp hωN tp htp1 hRLp
  have key := hS ℓin ℓ hLS hℓinℓ hℓ1 hℓ2 M hM hM2 hn3 Λ hΛ c hc hdeg 𝒢 hgrid (Real.sqrt sFin * E) (M8.eta ℓ j) hE'I hη
    hη1 qStar ((Nat.le_ceil q₀).trans (Nat.cast_le.2 hqs)) sa sb s₁ s' hs0c' hlt hsb1 (hs'F.trans hsF1.le) hs₁ hsas₁ h4
    hLh (fun ω t => M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) N RL hSS hμ0 hμ1 hN0
    (fun ω hω t h1 h2 h3 => ⟨(hle' ω hω t h1 h2 h3).1, fun u hu1 hu2 => (hle' ω hω t h1 h2 h3).2 u hu1 hu2⟩)
    (exists_boxes_of_reached (hrule ωp) hc'C hs0c' htp1 hRLp)
    (5 * (kCorr ℓ ℓin : ℝ) * ((jfin : ℝ) + 1) * ((meshHorizons ℓ ℓin Cm).ncard : ℝ)) (by positivity) hden
  rw [← hz] at key
  exact key

end QD.M8Distances
