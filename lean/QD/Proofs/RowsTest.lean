module

public import QD.Proofs.RowsTest.Union
public import QD.Lib.RangeOne
public import QD.Lib.LengthLarge
public import QD.Statements.M13.RowsTest
public import QD.Statements.M13.RowsInitial
public import QD.Statements.M13.RowsEventClaim
public import QD.Statements.M7.Columns
public import QD.Statements.M7.M7aListboundClaim
public import QD.Statements.M7.Propagation
public import QD.Statements.M1.Continuation
public import QD.Statements.M9.Induction
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.SupermartingaleMaximal

/-!
# Proof of Lemma 18.6 (Testing the row) 

`QD.RowsTest.proof`. Uses `M1Majorization`, `RowsEvolution`, `RowsRow`, `RowsLastIntervalClaim`, `ItoFormula`,
`SupermartingaleMaximal`.
The hypotheses `RowsInitial`, `Columns`, `Continuation`, `Propagation`, `Induction`, `M7aListboundClaim`, `ExistLevel` and
`RowsEventClaim` are unused; their content reaches the proof through `M13.RowsEvent`.

## Structure, `QD/Proofs/RowsTest/*.lean`
* Step 1–2: `Algebra`, `Pair` (adapted test `f̃`, drift, variance, martingale part), `Phi`, `Prog`, `Cut`.
* `Tail.tail`, Step 3 at fixed inputs: the exponential martingale bound `P{var ≤ V on [s_b,1], 2x < |mart|} ≤ 4e^{-x²/2K²}`,
  given `V(1 - s_b) ≤ K²`.
* `Norms`, `Drift`, `Local`, `Major`, `ImG`, `Unit`, `TestFn`, `Sizes`, `Net`: the deterministic bounds.
* `Path.path_bounds`: on the event of §18, at each prescribed pair, test, pair of sites and pair of unit inputs,
  `s_J < s_b < 1`, `|drift| ≤ driftBd` and `var ≤ varBd` on `[s_b, 1]`.
* `Final`: `errVal` (the two sides of (18.12)), `errVal_eq_mart` (integrating the cancellation), and `test_of_net`
  (the net bounds give `RowsTestEvent`, `C_t = 4`).
* `Numerics`: everything written as `exp` of linear forms. Proves `r^{-2}τ_b driftBd ≤ J^{-0.2}`,
  `varBd τ_b ≤ (xJ^{-19.3})²` and the bound on the count.
* `Union.core`: the union bound over (entry, z₁, z₂, signs, test, sites, 1/4-net points), with
  `x = r²J^{-0.2}/2` and probability `≤ 4r^{-3}`.
* This file: the constants (`C = 4`, `M₀ = max(M₀ of path_bounds, the level at which the numbers hold)`).
-/

public section

namespace QD.RowsTest

theorem proof : QD.M1Majorization.Stmt → QD.RowsEvolution.Stmt → QD.RowsInitial.Stmt → QD.RowsRow.Stmt →
    QD.Columns.Stmt → QD.Continuation.Stmt → QD.Propagation.Stmt → QD.Induction.Stmt → QD.M7aListboundClaim.Stmt →
    QD.ExistLevel.Stmt → QD.RowsEventClaim.Stmt → QD.RowsLastIntervalClaim.Stmt → QD.ItoFormula.Stmt →
    QD.SupermartingaleMaximal.Stmt → QD.RowsTest.Stmt := by
  intro hMaj hEv _ hRow _ _ _ _ _ _ _ hLI hItoF hVille cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, HP⟩ :=
    path_bounds hMaj hEv hRow hLI cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, ?_⟩
  intro p hp hq hm hq0 hqm hν₀ hγ₂ Cemp hCe hqS hqm' hm₀ cD ν ν₁ ν₂ hcD hν' hRE k a b ha hab hb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨C, μ₁, M₀, hC1, hμ₁, hM₀, HB⟩ :=
    HP p hp hq hm hq0 hqm hν₀ hγ₂ Cemp hCe hqS hqm' hm₀ cD ν ν₁ ν₂ hcD hν' hRE a b ha hab hb κ hκ1 hκ2 hκ3 hκ4
  have hB : 1 ≤ p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith
  have hev : ∀ᶠ J : ℝ in Filter.atTop, 2 * Real.log C + 20 ≤ Real.log J ∧ 40 ≤ J ∧
      200 * p.B * (4 * k + 27) * Real.log J ≤ J ∧ J ^ (-10 : ℝ) ≤ min (a - a₀) (b₀ - b) := by
    have h4 : ∀ᶠ J : ℝ in Filter.atTop, J ^ (-10 : ℝ) ≤ min (a - a₀) (b₀ - b) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).eventually
        (ge_mem_nhds (lt_min (by linarith) (by linarith)))
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log C + 20), Filter.eventually_ge_atTop 40,
      QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (200 * p.B * (4 * k + 27)) one_pos, h4]
      with J h1 h2 h3 h4
    exact ⟨h1, h2, by simpa using h3, h4⟩
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB hev).and
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB one_pos))
  refine ⟨4, μ₁, max M₀ M₁, by norm_num, hμ₁, ?_⟩
  intro μ hμ hμ1 M hM c hc hdeg j r hlev Λ _ hΛ 𝒢 E hE 𝓛 Ta h0 hent
  dsimp only
  intro hL hTa Lf hLf hf Ω mΩ P ℱ W hW
  obtain ⟨hlogC, hJ40, hlog, hmarg⟩ := (hM₁ M (le_of_max_le_right hM)).1 j
  have hMJ := (hM₁ M (le_of_max_le_right hM)).2 j
  rw [Real.rpow_one] at hMJ
  obtain ⟨hν₂0, hν₂1, hν₁0, -, -, hν₁₂⟩ := hRE
  have hν₂' : ν₂ ≤ 1 / 1000 := (hν₂1.trans_le (min_le_right _ _)).le.trans (by norm_num)
  have hM1 : 1 ≤ M := hM₀.trans (le_of_max_le_left hM)
  exact core hEv hItoF hVille hc0 hc1 ha₀ hab₀ hb₀ hc hdeg hM1 rfl hΛ hE h0 hent hL hLf hlev.1 hlev.2 hC1 hlogC hJ40
    hlog hmarg hMJ hp.1.le (hp.2.1.trans (by norm_num)) hν₁0.le (by linarith) hν₂0.le hν₂' (by linarith) hW
    (fun ω hev' e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf' x₀ y v₂ v₁ hv₂ hv₁ =>
      HB μ hμ hμ1 M (le_of_max_le_left hM) c hc hdeg j r hlev Λ hΛ 𝒢 E hE 𝓛 Ta h0 hent hTa
        (fun s => hermitianBM (walkMatrix c Λ) W s ω)
        (fun s => ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩) hev' e he hη
        hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f (hf f hf') x₀ y v₂ v₁ hv₂ hv₁)

end QD.RowsTest
