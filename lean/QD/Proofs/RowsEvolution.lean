module

public import QD.Proofs.RowsEvolution.Equation
public import QD.Proofs.RowsEvolution.Bounds
public import QD.Proofs.RowsEvolution.Event
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M13.RowsRow
public import QD.Statements.M7.Columns
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M7.Propagation
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M13.RowsWalkClaim
public import QD.Statements.Background.ItoFormula
public import QD.Lib.M9FullCore.DirProb

/-!
# Lemma 18.5: proof of `QD.RowsEvolution.Stmt`

Target:
`QD.RowsEvolution.proof : M2Bracket → M2Ito → M3Drift → RowsRow → Columns → Orbitalbounds → Propagation → M4DriftClaim →
ExistLevel → RowsRankClaim → RowsWalkClaim → ItoFormula → RowsEvolution.Stmt`.

Clause (1), all `Im z_i > 0` (uniform; `M2Ito.Stmt` is not used). `QD.Lib.UpperUniqueHermitian.upperSolution_unique` (with
`QD.Lib.ShiftedImPos`, `QD.Lib.UpperUnique.height_pos`) already gives uniqueness of the upper solution for every `Im z > 0`, also
for `Im z > 1`.
* `RowsEvolution/Calc.lean`: `rowMap` (the row as a polynomial of `(G₁, G₂, ψ₂, ψ₁)`), its first and second derivatives,
  identified with `rowNoise` and `Y S X + rowDrift` (`rowLin_noise`, `rowLin_drift`).
* `RowsEvolution/Pair.lean`: first and second derivatives of a pair of `C²` functions.
* `RowsEvolution/StepTwo.lean`: `step_two`, from a joint Itô decomposition of the two resolvents to the row equation
  (`ItoFormula` with `rowMap` on `univ`, `τ = min σ s_fin`).
* `RowsEvolution/Equation.lean`: `equation`, clause (1) of the statement, from `ItoFormula` alone: `ito_state` for the pair
  `(Ψ₁, Ψ₂)` of `C²` resolvent maps on `U₁ ∩ U₂`, `H₀`, `g_i' = 1_{U_i} φ_i(t, H₀)`, then `step_two`.

Clause (2) (proof of Lemma 18.5, bounds on `M13.RowsEvent`).
* `Drift.lean`: `rowDrift_eq` (Step 1: covariance identity; `V'₂⊗V'₁ = V⊗V - T₂⊗V'₁ - V'₂⊗T₁ - T₂⊗T₁`).
* `DriftNorm.lean`: `sum_norm_rowDrift_le` (`‖Y^d‖₁` by five products of Euclidean norms).
* `Squares.lean`, `Coeff.lean`: sums of squares over the directions from the operator bound of (6.18); `traceCoeff_eq`
  (`f_ι = -⟨G V'_ι G⟩`), `sum_norm_traceCoeff_sq_le` (rank-one (6.18) + fourth-power tests), Jensen for the walk.
* `DriftBound.lean`: `StepTwoData` (site bounds `a`, `‖G‖ ≤ g`, (6.18) constants `K_b, K_r`, fourth-power bound `B`,
  invertibility, (8.12) site bound `w`) and `sum_norm_rowDrift_le_of`:
  `‖Y^d‖₁ ≤ 2wa + 2√(g²τ²K_rB²a²)√(K_ba⁴) + g²τ²K_rB²a²`.
* `NoiseVec.lean`, `NoiseBound.lean`: `StepThreeData` (with (18.5) constant `K_n`) and `sum_norm_rowNoise_pair_sq_le`:
  `∑_ι |Y^m_ι u|² ≤ 4K_nB²(g√θ + aB/√θ)` for every `θ > 0` (Step 3, `θ = h^{-1/2}`). This replaces the `p₁, p₂` of Lemma 18.4:
  the fourth-power tests are used directly, so `RowsRow` is not needed.
* `Ward.lean`, `WardEvent.lean`: `ward_bounds`, `ward_event`: at a branch with `Im g⁰ ≥ R⁻¹`, `|Im g - Im g⁰| ≤ R⁻²/10`,
  `‖G_{xx}‖ ≤ c`: `‖G Pₓ‖, ‖Pₓ G‖ ≤ √(c/δ)`, `‖G‖ ≤ δ⁻¹`, `δ = (9/10)R⁻¹h⁻²` (`QD.Lib.shiftedArg_ward`, `QD.Lib.ward_matrix`);
  `abs_im_siteTrace_sub_le` (`R⁻¹ ≤ Im tr_x G⁰ ≤ R`: `QD.Lib.SiteTraceImBounds.im_siteTrace_bounds`).
* `Gap.lean`: `gap_bound` (`‖𝓘‖ + τ‖X⁺‖ ≤ 6` for `G` and `G^*` from `distSame ≤ 1/4`, `distFromWalk < 3`, `ℓ_in = J`),
  `matOpNorm_sub_le_of_distSame` (`‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`).
* `Bracket.lean`: `bracket_data` (`M2Bracket` at `C₀ = 6`, `γ ≡ 1`, `j = 0`: `K_b = C`, `K_r = C/M`), `rank_data`
  (`RowsRankClaim`: `K_n = C/M`), `isUnit_conjTranspose`.
* `DriftData.lean`: `drift_data` (`M4DriftClaim` at `C_q = 1`, `q_max = 0`, `γ ≡ 1`, `f = 1`: `‖Pₓ𝒲(G')‖, ‖𝒲(G')Pₓ‖ ≤
  C'R^{200}υh³` for `G' ∈ {G, G^*}`, given `M4.BasicBounds`, (8.9), `‖G'‖ ≤ R⁴h²`, `‖PₓG'‖ + ‖G'Pₓ‖ ≤ R⁴h`,
  `M3.FourthPowerHyp υ h G`).
* `Fourth.lean`: `fourth_bound` (`(∑ pₓ²)^{1/2} ≤ R h_d^{1/2}` for `G, G^*` from `M4.ContinuationTests` at `θ = 1`).
* `Local.lean`: `resolvent_bounds`, `ward_numbers`, `local_data` (`StepTwoData`, `StepThreeData` for `G`, `G^*` at one parameter:
  `ward_event`, `gap_bound`, `bracket_data`, `rank_data`, `fourth_bound`, `drift_data` with `M4.BasicBounds`, `υ = R h_d^{1/2}/h`).
* `Arith.lean`: `drift_arith`, `noise_arith`, `powers_le` (`X = h^{10⁻⁸}`, `q = h^{1/4}`: `X^{204}q^{14} ≤ h^{3.7}`,
  `X⁸q^{11} ≤ h^{2.8}`).
* `Large.lean`: `height_facts`, `upsilon_le`, `eventually_large`, `log_le` (`QD.Lib.LengthLarge`).
* `Event.lean`: `event_facts` (on `M13.RowsEvent` at an entry with `η > 0`: the upper solutions `gU` of Definition 10.2 with the
  crude
  bounds, and `PropagationGood` at `s_a = s_J` with the branch `gU` at `s_J`).
* `Bounds.lean`: `ParamFacts`, `entry_bounds`.
* `proof` (below). Inputs `M2Ito`, `M3Drift`, `RowsRow`, `Columns`, `Orbitalbounds`, `Propagation`, `ExistLevel`,
  `RowsWalkClaim` are unused.
-/

@[expose] public section

open Filter
open scoped NNReal

namespace QD.RowsEvolution

/-- The distance bounds of the event are small: `C_dist r² μ + C J^{-0.1} ≤ ε` for `0 ≤ r ≤ 1`, `μ ≤ ε/(2(|C_dist| + 1))`,
`C J^{-0.1} ≤ ε/2`. -/
lemma dist_small {Cdist Cp ρ μ ε Jt : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ ε / (2 * (|Cdist| + 1)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hCp : Cp * Jt ≤ ε / 2) :
    Cdist * ρ * μ + Cp * Jt ≤ ε ∧ Cdist * μ + Cp * Jt ≤ ε := by
  have h1 : |Cdist| * μ ≤ ε / 2 := by
    have hc : 0 < 2 * (|Cdist| + 1) := by positivity
    rw [le_div_iff₀ hc] at hμ
    nlinarith [abs_nonneg Cdist]
  have h2 : Cdist * ρ * μ ≤ |Cdist| * μ := by
    have : Cdist * ρ ≤ |Cdist| := by
      calc Cdist * ρ ≤ |Cdist| * ρ := mul_le_mul_of_nonneg_right (le_abs_self _) hρ0
        _ ≤ |Cdist| * 1 := mul_le_mul_of_nonneg_left hρ1 (abs_nonneg _)
        _ = |Cdist| := mul_one _
    exact mul_le_mul_of_nonneg_right this hμ0.le
  have h3 : Cdist * μ ≤ |Cdist| * μ := mul_le_mul_of_nonneg_right (le_abs_self _) hμ0.le
  constructor <;> linarith

/-- The ratio of the heights at `s_J ≤ s`: `0 ≤ (h(s_J)/h(s))² ≤ 1`. -/
lemma height_ratio {J s η : ℝ} (hJs : timeOf J ≤ s) (hs1 : s ≤ 1) (hη : 0 < η) :
    0 ≤ (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ 2 ∧
      (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ 2 ≤ 1 := by
  have hpos : 0 < 1 - s + η := by linarith
  have h0 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hpos _
  have hJ0 : 0 ≤ heightLength (1 - timeOf J) η := Real.rpow_nonneg (by linarith) _
  have hle : heightLength (1 - timeOf J) η ≤ heightLength (1 - s) η :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
  have hr : heightLength (1 - timeOf J) η / heightLength (1 - s) η ≤ 1 := (div_le_one h0).2 hle
  have hr0 : 0 ≤ heightLength (1 - timeOf J) η / heightLength (1 - s) η := div_nonneg hJ0 h0.le
  exact ⟨sq_nonneg _, pow_le_one₀ hr0 hr⟩

end QD.RowsEvolution

/-- **Lemma 18.5**: clause (1) from `ItoFormula` (`equation`); clause (2) on the event of §18 from
`event_facts` and `entry_bounds` (with `M2Bracket`, `RowsRankClaim`, `M4DriftClaim`). -/
theorem QD.RowsEvolution.proof : QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.RowsRow.Stmt →
    QD.Columns.Stmt → QD.Orbitalbounds.Stmt → QD.Propagation.Stmt → QD.M4DriftClaim.Stmt → QD.ExistLevel.Stmt →
    QD.RowsRankClaim.Stmt → QD.RowsWalkClaim.Stmt → QD.ItoFormula.Stmt → QD.RowsEvolution.Stmt := by
  intro hBr _ _ _ _ _ _ hDr _ hRk _ hIto
  refine ⟨QD.RowsEvolution.equation hIto, ?_⟩
  intro cstar hc0 hc1 a₀ b₀ ha hab hb
  obtain ⟨Kb, Kn, C', L₀, ε₂₀, hKb, hKn, hC', hL₀, hε₀, hent⟩ :=
    QD.RowsEvolution.entry_bounds hBr hRk hDr hc0 hc1 ha hab hb
  refine ⟨1 / 10 ^ 16, 1, by norm_num, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  intro p hp _ _ _ _ hνmax _ Cemp _ _ _ _ a b ha' hab' hb' κ _ _ _ hCpr
  have hν0 : 0 < p.ν₀ := hp.1
  have hB1 := QD.Lib.M9FullCore.one_le_B hp
  set K := max κ.Cd 1 with hKdef
  set ε := min ε₂₀ (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  set A := max (-a₀) b₀ with hAdef
  have hlarge := QD.RowsEvolution.eventually_large (L₀ := L₀) (A := 1024 / (4 - A ^ 2)) (Cp := κ.Cprop) (K := K)
    (Bl := 800 * p.B + 1) hν0 (hνmax.trans (by norm_num)) (lt_min (by linarith : 0 < a - a₀) (by linarith : 0 < b₀ - b))
    (half_pos hε0)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hlarge).and
    ((QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 one_pos).and (eventually_ge_atTop 1)))
  set C := (4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2) + 16 * Kn * K ^ 3 + 1 with hCdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hC0 : 0 < C := by positivity
  refine ⟨C, ε / (2 * (|κ.Cdist| + 1)), M₀, hC0, by positivity, ?_⟩
  intro μ hμ0 hμ1 M hM c hc hdeg j r hlev ν₁ _ Λ _ hΛ 𝒢 E hE 𝓛 Ta _ hentries Hs hHs hev J S sJ n e he hη z₁ hz₁ z₂
    hz₂ up₁ up₂ s hsJ hsF h hJh _ gs hgs G₁ G₂ x₀ y ψ₂ ψ₁ hψ₂ hψ₁ h₁ h₂
  obtain ⟨hlJ, hMJ, hM1⟩ := hM₀ M hM
  obtain ⟨hL, h3, hR2, hJR, hgapJ, h10, hCp, hlogJ, hKJ⟩ := hlJ j
  have hMJ' : (M : ℝ) ≤ J := by have := hMJ j; rwa [Real.rpow_one] at this
  obtain ⟨hT2, hT1, -⟩ := QD.RowsEvolution.timeOf_facts (J := J) (by linarith)
  have hT0 : 0 ≤ timeOf J := by linarith
  have hsJr : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ hT0
  have hJs : timeOf J ≤ s := by rw [← hsJr]; exact_mod_cast hsJ
  have hs1 : (s : ℝ) ≤ 1 := by simpa [M7.finalTime, hη.ne'] using hsF
  -- the entry
  obtain ⟨-, hcase⟩ := hentries e he
  obtain ⟨-, hηJ, hU, -, -⟩ := hcase.resolve_left fun h0 => hη.ne' h0.1
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ10 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hη1 : e.2.1 ≤ 1 := hηJ.trans hJ10
  have hre : ∀ z ∈ e.2.2, z.re ∈ Set.Icc a₀ b₀ := fun z hz => by
    have h1 := abs_le.1 (hU z hz).2
    have h2 := h10.trans (min_le_left _ _)
    have h3 := h10.trans (min_le_right _ _)
    exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  -- the event
  obtain ⟨gU, hfacts⟩ := QD.RowsEvolution.event_facts hev he hη hT0 hT1 (fun z hz => (hU z hz).1)
  obtain ⟨hρ0, hρ1⟩ := QD.RowsEvolution.height_ratio hJs hs1 hη
  have hPF : ∀ z ∈ e.2.2, QD.RowsEvolution.ParamFacts a₀ b₀ S J p.ν₀ ε e.2.1 s (cellAverage 𝒢) (Hs sJ) (Hs s)
      (gU z) (gs z) z κ.Cpr κ.q₀ n κ.qStar κ.Cd κ.further := fun z hz => by
    obtain ⟨hup, hcrude, hrest⟩ := hfacts z hz
    obtain ⟨hb', hdW, hdS, hunit, hT⟩ := hrest s hsJ hs1 gs hgs
    obtain ⟨hd1, hd2⟩ := QD.RowsEvolution.dist_small hμ0 hμ1 hρ0 hρ1 hCp
    refine ⟨(hU z hz).1, hre z hz, hup, hgs z hz, hcrude, hb', ?_, ?_, hunit, hT⟩
    · refine hdS.trans ?_
      rw [mul_assoc κ.Cdist] at hd1 ⊢
      exact hd1
    · refine lt_of_le_of_lt hdW ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
      have : ε ≤ 1 / 4 := min_le_right _ _
      linarith
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hlev.1
  have hlog := QD.RowsEvolution.log_le h3 hB1 hr0 hlev.2 hMJ' hlogJ
  have hn1 : 1 ≤ n := Nat.ceil_pos.2 (by positivity)
  obtain ⟨hdr, hno⟩ := hent p.ν₀ hν0 hνmax J hL ε hε0 (min_le_left _ _) (min_le_right _ _) n Λ hn1 hΛ c hc hdeg M hM1
    e.2.1 s hη hη1 hJs hs1 κ.Cpr κ.q₀ κ.Cd κ.qStar κ.further (cellAverage 𝒢) (Hs sJ) (Hs s) (hHs sJ).1 (hHs s).1
    (by linarith) (by positivity) hR2 hJR hgapJ hlog hKJ hJh (gU z₁) (gs z₁) (gU z₂) (gs z₂) z₁ z₂ (hPF z₁ hz₁)
    (hPF z₂ hz₂) up₁ up₂ x₀ y ψ₂ ψ₁ hψ₂ hψ₁ h₁ h₂
  have hh0 : 0 ≤ h := Real.rpow_nonneg (by linarith) _
  have hc1' : 4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2 ≤ C := by
    have : 0 ≤ 16 * Kn * K ^ 3 := by positivity
    linarith
  have hc2' : 16 * Kn * K ^ 3 ≤ C := by
    have : 0 ≤ 4 * C' * K + 32 * Kb * K + 16 * Kb * K ^ 2 := by positivity
    linarith
  refine ⟨hdr.trans (mul_le_mul_of_nonneg_right hc1' (Real.rpow_nonneg hh0 _)), fun u hu => ?_⟩
  exact (hno u hu).trans (mul_le_mul_of_nonneg_right hc2' (Real.rpow_nonneg hh0 _))
