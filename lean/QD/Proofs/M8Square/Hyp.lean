module

public import QD.Proofs.M8Square.Setting
public import QD.Proofs.M8Square.Grid
public import QD.Lib.M8SquareShared

/-!
# Lemma 13.10, item (8): the hypotheses on the deterministic data after the constants are chosen

`FullHyp d` is what the four probabilistic claims (grid, jump, path, bound) read from the deterministic data `d`:
* `DetHyp d` — the statement's own hypotheses on `d`;
* `JumpHyp d` — the conclusion of `jump_at` at `d` (it holds once `μ ≤ μ_J`, `μ₀ ≤ μ₀_J`, `q_* ≥ q_J`, `M ≥ M_J`);
* `NumHyp d K` for some constants `K : DriftConsts` (`C_f, C_k, C_U, C_V, L₀, ε₀` of `exists_driftLiveAt` on
  `[min a 0, max b 0]`, the margin `δ` and the bound `A'` of `exists_margin_Icc`): the explicit constraints that
  `stretch_pack` reads, and the two numerical inequalities of the absorption (`hκ`) and of the final bound (`hC`).
All of them are chosen and proved in `num_claim` (after the constants are fixed, from the statement's hypotheses).

The concrete grid `gridSet d`: `s₀`, `s_fin`, the correction times `1 - (2^i ℓ_in)^{-2}` (`1 ≤ i`, `2^i ℓ_in < ℓ`), and the
times `hitTime` where `h_j = n_obs` inside `(s₀, s_fin)`. `gridK d = #gridSet d - 1` stretches.
The closed forms read by the bound: `DtotF = 256 C_f C_k² R⁶ n_obs⁵` (`∫_{h ≥ n_obs} 128 C_f C_k² R⁶ h n_obs⁶ ds`, using
`∫_{h ≥ n_obs} h ≤ 2/n_obs`), `βtotF = (1 + 5C_f) β₀ (2 log ℓ + 1)` (`∫ h² ≤ log(2ℓ²)`), `εF = (1 + C_f⁻¹) ℓ_in^{-800}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

/-- The hypotheses of the statement on its deterministic data. -/
structure DetHyp (d : Det) : Prop where
  hc0 : 0 < d.cstar
  hc1 : d.cstar ≤ 1 / 12
  ha : -2 < d.a
  hab : d.a ≤ d.b
  hb : d.b < 2
  hCpr : 1 ≤ d.Cpr
  hc₁ : 0 < d.c₁
  hc₁' : d.c₁ ≤ 1 / 2
  hC₁ : 3 ≤ d.C₁
  hμ : 0 < d.μ
  hμ16 : d.μ ≤ 1 / 16
  hμ₀ : 0 < d.μ₀
  hμ₀μ : d.μ₀ < d.μ
  hb₁ : 2 ≤ d.b₁
  hb₁₂ : d.b₁ ≤ d.b₂
  hCvol : 0 < d.Cvol
  hqpol : 2 * (10 : ℝ) ^ (5 : ℕ) * d.Cvol ≤ d.qpol
  hcbox : 0 < d.cbox
  hCgrid : 0 < d.Cgrid
  hC : 0 < d.C
  hsetup : M8.IsSetup d.M d.b₁ d.b₂ d.cbox d.Θ d.ℓ
  hcell : 1 ≤ M8.cellSide d.Θ
  hE : d.E ∈ Set.Icc d.a d.b
  hΛ : IsCubeOfSide d.Λ (M8.sideLength d.ℓ)
  hobs : d.Λobs ⊆ d.Λ
  hΛobs : IsCubeOfSide d.Λobs (M8.nObs d.M d.Θ d.cbox)
  hcond : ∀ x j, d.cstar ≤ d.c x j
  hdeg : ∀ x, d.c.degree x ≤ 1 / 2
  h𝒢 : (M3.gridDiameter d.𝒢 : ℝ) ≤ d.Cgrid * M8.ellIn d.M d.Θ
  hord : M8.Orders d.M d.Θ d.ℓ (M8.ellIn d.M d.Θ) (M8.sideLength d.ℓ) d.Cvol d.qpol d.qStar d.qin

/-- The conclusion of `jump_at` at the data `d` ((13.29) along every path that follows the rule). -/
def JumpHyp (d : Det) : Prop :=
  ∀ (Hhat Hdot Ytilde : ℝ → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) (g₀ : ℕ → d.Λ → ℂ),
    (∀ u, (Hhat u).IsHermitian ∧ IsRangeOne (Hhat u)) → (∀ u, (Hdot u).IsHermitian ∧ IsRangeOne (Hdot u)) →
    M8.IsCorrectionRule (walkMatrix d.c d.Λ) (cellAverage d.𝒢) d.Cpr d.qin d.μ₀ d.μ d.E d.ℓ (M8.ellIn d.M d.Θ) d.Λobs
      d.qpol d.qStar d.c₁ d.C₁ Hhat Hdot Ytilde g₀ →
    ∀ t : ℝ, M8.IsCorrectionTime d.ℓ (M8.ellIn d.M d.Θ) t → M8.startTime (M8.ellIn d.M d.Θ) ≤ t →
      t ≤ M8.finTime d.ℓ →
      M8.IsReachedRight (walkMatrix d.c d.Λ) (cellAverage d.𝒢) d.Cpr d.qin d.μ₀ d.μ d.E d.ℓ (M8.ellIn d.M d.Θ)
        d.Λobs d.qpol d.qStar Hhat Ytilde g₀ t →
    ∀ j, j ≤ M8.jFin d.ℓ (M8.ellIn d.M d.Θ) → ∀ (gl : ℕ → d.Λ → ℂ) (gr : d.Λ → ℂ),
      (∀ i, i ≤ M8.jFin d.ℓ (M8.ellIn d.M d.Θ) →
        IsUpperSolution (M8.comparisonPathLeft d.ℓ (M8.ellIn d.M d.Θ) Hhat Ytilde t) (walkMatrix d.c d.Λ) t
          (M8.param d.E d.ℓ i) (gl i)) →
      IsUpperSolution (M8.comparisonPath d.ℓ (M8.ellIn d.M d.Θ) Hhat Ytilde t) (walkMatrix d.c d.Λ) t
        (M8.param d.E d.ℓ j) gr →
      let Gl : ℕ → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ := fun i =>
        shiftedResolvent (M8.comparisonPathLeft d.ℓ (M8.ellIn d.M d.Θ) Hhat Ytilde t) (walkMatrix d.c d.Λ) t
          (M8.param d.E d.ℓ i) (gl i)
      let Gr := shiftedResolvent (M8.comparisonPath d.ℓ (M8.ellIn d.M d.Θ) Hhat Ytilde t) (walkMatrix d.c d.Λ) t
        (M8.param d.E d.ℓ j) gr
      let B := M8.ellIn d.M d.Θ ^ 12 * (M8.nObs d.M d.Θ d.cbox : ℝ) ^ (3 / 2 : ℝ) +
        2 * (2 * M8.radius (M8.ellIn d.M d.Θ)) *
          ∑ i ∈ Finset.Icc j (M8.jFin d.ℓ (M8.ellIn d.M d.Θ)), √(M8.boxdataMass d.Λobs (Gl i))
      |√(M8.boxdataMass d.Λobs Gr) - √(M8.boxdataMass d.Λobs (Gl j))| ≤ M8.ellIn d.M d.Θ ^ (-1000 : ℝ) * B ∧
        √(∑ x, ‖M8.boxdataQ₁ d.Λobs Gr x - M8.boxdataQ₁ d.Λobs (Gl j) x‖ ^ 2) ≤
          M8.ellIn d.M d.Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta d.ℓ j) * B ∧
        √(∑ x, ‖M8.boxdataQ₂ d.Λobs Gr x - M8.boxdataQ₂ d.Λobs (Gl j) x‖ ^ 2) ≤
          M8.ellIn d.M d.Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta d.ℓ j) * B

/-- The correction times `1 - (2^i ℓ_in)^{-2}` with `1 ≤ i`, `2^i ℓ_in < ℓ` (all of them: `i < 2^i < ℓ`). -/
noncomputable def corrSet (ℓ ℓin : ℝ) : Finset ℝ :=
  open Classical in
  ((Finset.range ⌈ℓ⌉₊).filter fun i => 1 ≤ i ∧ 2 ^ i * ℓin < ℓ).image fun i => 1 - (2 ^ i * ℓin) ^ (-2 : ℝ)

/-- The time where `h_j = (1 - s + η_j)^{-1/2}` equals `n`. -/
noncomputable def hitTime (ℓ n : ℝ) (j : ℕ) : ℝ := 1 + M8.eta ℓ j - n ^ (-2 : ℝ)

/-- The grid: `s₀`, `s_fin`, the correction times between, and the times `h_j = n_obs` inside `(s₀, s_fin)`. -/
noncomputable def gridSet (d : Det) : Finset ℝ :=
  open Classical in
  {d.s₀, d.sFin} ∪ corrSet d.ℓ d.ℓin ∪
    ((Finset.range (d.jfin + 1)).image (hitTime d.ℓ d.nobs)).filter fun t => d.s₀ < t ∧ t < d.sFin

/-- The number of stretches of the grid. -/
noncomputable def gridK (d : Det) : ℕ := (gridSet d).card - 1

/-- The rate constant `β₀ = (4C_U R^151 + C_V R^154 + C_V R^8) ℓ_in^{-4/100}` of `stretch_pack`. -/
noncomputable def beta0 (d : Det) (K : DriftConsts) : ℝ :=
  (4 * K.CU * M8.radius d.ℓin ^ 151 + K.CV * M8.radius d.ℓin ^ 154 + K.CV * M8.radius d.ℓin ^ 8) *
    d.ℓin ^ (-(4 / 100 : ℝ))

/-- The total of the deterministic drift after `h_j` reaches `n_obs`. -/
noncomputable def DtotF (d : Det) (K : DriftConsts) : ℝ := 256 * K.Cf * K.Ck ^ 2 * M8.radius d.ℓin ^ 6 * d.nobs ^ 5

/-- The total of the rates. -/
noncomputable def βtotF (d : Det) (K : DriftConsts) : ℝ := (1 + 5 * K.Cf) * beta0 d K * (2 * Real.log d.ℓ + 1)

/-- The jump coefficient. -/
noncomputable def εF (d : Det) (K : DriftConsts) : ℝ := (1 + K.Cf⁻¹) * d.ℓin ^ (-800 : ℝ)

/-- The constant of the final bound. -/
noncomputable def boundConst (K : DriftConsts) : ℝ :=
  (1 + K.Cf) * 36 + (1 + K.Cf⁻¹) * (3 * ((1 + K.Cf) * 36 + 256 * K.Cf * K.Ck ^ 2 + 1) + 1)

/-- **The explicit constraints on the constants** (read by `stretch_pack` and the numerics). -/
structure NumHyp (d : Det) (K : DriftConsts) : Prop where
  hDL : DriftLiveAt d.cstar (min d.a 0) (max d.b 0) K.Cf K.Ck K.CU K.CV K.L₀ K.ε₀
  hCf : 0 < K.Cf
  /-- `C_f ≥ 1` (`drift_live` may enlarge the bracket constant): `b + Q_f ≤ φ`, used by the pathwise bound before `i₀` -/
  hCf1 : 1 ≤ K.Cf
  hCk : 0 < K.Ck
  hCU : 0 < K.CU
  hCV : 0 < K.CV
  hL₀ : 2 ≤ K.L₀
  hL : K.L₀ ≤ d.ℓin
  hR : 1 ≤ M8.radius d.ℓin
  hμε : d.μ ≤ K.ε₀
  hμδ : 2 * d.μ < K.δ
  hδ : 0 < K.δ
  hM : 1 ≤ d.M
  hbox : IsBox d.Λ
  hE : √(M8.finTime d.ℓ) * d.E ∈ Set.Icc (min d.a 0) (max d.b 0)
  hA' : K.A' < 2
  hre : |√(M8.finTime d.ℓ) * d.E| ≤ K.A'
  hLA : 1024 / (4 - K.A' ^ 2) ≤ d.ℓin
  hE4 : (√(M8.finTime d.ℓ) * d.E) ^ 2 ≤ 4
  hlam : 1 / 2 + K.δ ≤ ‖(mscBoundary (√(M8.finTime d.ℓ) * d.E) * mscBoundary (√(M8.finTime d.ℓ) * d.E))⁻¹ - 1 / 2‖
  hη : ∀ j, 0 < M8.eta d.ℓ j
  hη1 : ∀ j ≤ d.jfin, M8.eta d.ℓ j ≤ 1
  hs₀ : 1 / 2 ≤ d.s₀
  hs₀F : d.s₀ < d.sFin
  hsF1 : d.sFin < 1
  hq1 : 1 ≤ d.qpol
  hqv : ((d.M : ℝ) * d.Λ.card) ^ (1 / (2 * (d.qpol : ℝ))) ≤ d.ℓin ^ (5 / 10 ^ 6 : ℝ)
  hqs1 : 1 ≤ d.qStar
  hυ1 : d.ℓin ^ (-(4 / 100 : ℝ)) ≤ 1
  hβ : beta0 d K ≤ 1 / 16
  hpar : ∀ j ≤ d.jfin, ItoSetup.ItoParams d.Λ d.M d.c ⟨√(M8.finTime d.ℓ) * d.E, M8.eta d.ℓ j⟩
  hκ : βtotF d K + (2 * gridK d + 1) * εF d K ≤ 1 / 2
  hC : boundConst K ≤ d.C
  /-- the numbers of the expected jump (`jump_coeff_le`) -/
  hCfL : K.Cf ≤ d.ℓin
  hRL : 2 * M8.radius d.ℓin ≤ d.ℓin
  hjL : (d.jfin : ℝ) + 1 ≤ d.ℓin ^ 2
  hn1 : 1 ≤ d.nobs
  /-- the numbers of `start_mem_stretchF`/`freePath_mem_stretchF_stop` (the clause states lie in `stretchF`, `n = sideLength ℓ`) -/
  hLℓ : d.ℓin ≤ d.ℓ
  hRb : M8.radius d.ℓin + d.ℓin ^ (-0.01 : ℝ) ≤ M8.radius d.ℓin ^ 2
  hRi : (M8.radius d.ℓin ^ 2)⁻¹ ≤ (M8.radius d.ℓin)⁻¹ - d.ℓin ^ (-0.01 : ℝ)
  hlog : Real.log ((M8.sideLength d.ℓ : ℝ) + d.M) ≤ M8.radius d.ℓin
  hθ : d.ℓin ^ (-0.01 : ℝ) ≤ (M8.radius d.ℓin ^ 2)⁻¹ / 10
  hhn : ∀ j ≤ d.jfin, ∀ u : ℝ, d.s₀ ≤ u → u ≤ d.sFin → heightLength (1 - u) (M8.eta d.ℓ j) ≤ M8.sideLength d.ℓ
  hhL : ∀ j ≤ d.jfin, ∀ u : ℝ, d.s₀ ≤ u → u ≤ d.sFin → d.ℓin / 2 ≤ heightLength (1 - u) (M8.eta d.ℓ j)
  /-- the operator bound at the start (§13.6, proof of Lemma 13.10): `h_j(s₀) < n_obs` (`h_j(s₀) < ℓ_in ≤ n_obs`, as
`η_j > 0`), so
  the stop of every `j` starts after `s₀` -/
  hh0 : ∀ j ≤ d.jfin, heightLength (1 - d.s₀) (M8.eta d.ℓ j) < d.nobs

/-- **What the probabilistic claims read from the deterministic data.** -/
def FullHyp (d : Det) : Prop := DetHyp d ∧ JumpHyp d ∧ ∃ K : DriftConsts, NumHyp d K

end QD.M8Square
