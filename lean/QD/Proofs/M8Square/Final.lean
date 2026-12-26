module

public import QD.Proofs.M8Square.Hyp
public import QD.Statements.M8.M8DualClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Residual
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8Weight
public import QD.Statements.M4.Ward
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M1.Stability
public import QD.Statements.M3.M3BoxaltClaim
public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.Exist.AugmentBrownian
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.SchattenInequalities
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.ItoIsometry

/-!
# Lemma 13.10, item (9): the final assembly

`proof_of_parts` (no placeholder) derives `QD.M8Square.Stmt` from five named claims, for any predicate `Q` on the deterministic
data (`Det`):
* `NumClaim Q` — the constants: the statement's quantifier prefix, ending in `Q d` (item (8), the choice of `μ_max`, `μ₀_max`,
  `q*₀`, `C`, `M₀`);
* `GridClaim Q` — the concrete grid (item (1'')): on every setting, a `GridPart` (every hypothesis of `absorb_grid` except the
  jump bound, with `Vset` bounded) whose objects are the statement's (`GridIdent`);
* `JumpClaim Q` — the expected jump (item (3')): `JumpPart` for every such grid;
* `PathClaim Q` — the pathwise bound of `f` by the chain (item (6)), off a null set;
* `BoundClaim Q` — the numerics of the final bound (item (8)): `c₀ + c_f·2Y ≤ C R⁸ n_obs⁵`.
Item (7') (`absorb_grid` + `exists_majorant`) is `GridPart.majorant_of_chain` (proved).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8SquareShared

/-- **(Constants)** The statement's quantifier prefix, ending in `Q` of the deterministic data. -/
def NumClaim (Q : Det → Prop) : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ C : ℝ, 0 < C ∧
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    Q ⟨cstar, a, b, Cpr, c₁, C₁, μ, μ₀, b₁, b₂, Cvol, qpol, qStar, qin, cbox, Cgrid, C, M, Θ, ℓ, E, Λ, inferInstance, Λobs, c, 𝒢⟩

/-- The probabilistic conclusion of the statement for the deterministic data `d`. -/
def MainClaim (Q : Det → Prop) : Prop :=
  ∀ d : Det, Q d → ∀ X : Setting d, ∀ j, j ≤ d.jfin → ∀ s : ℝ, d.s₀ ≤ s → s ≤ d.sFin → ∀ side : Bool,
    ∀ (pst : X.Ω → ℝ × Bool) (gst : X.Ω → d.Λ → ℂ), X.PstSpec j s side pst gst →
      ∃ fm : X.Ω → ℝ≥0∞, Measurable fm ∧ (∀ ω, ENNReal.ofReal (X.fval j pst gst ω) ≤ fm ω) ∧
        ∫⁻ ω, fm ω ∂X.P' ≤ ENNReal.ofReal d.Tgt

/-- **The statement from the constants and the probabilistic conclusion.** -/
theorem stmt_of_main {Q : Det → Prop} (hNum : NumClaim Q) (hMain : MainClaim Q) : QD.M8Square.Stmt := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μmax, hμm0, hμm1, hμ⟩ := hNum cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μmax, hμm0, hμm1, fun μ hμ0 hμ1 => ?_⟩
  obtain ⟨μ₀max, h1, h2, hμ₀⟩ := hμ μ hμ0 hμ1
  refine ⟨μ₀max, h1, h2, fun μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qStar₀, hq⟩ := hμ₀ μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨qStar₀, fun qStar hqs qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨C, hC, M₀, hM⟩ := hq qStar hqs qin cbox hcbox Cgrid hCgrid
  refine ⟨C, hC, M₀, fun M hM₀ Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hQ := hM M hM₀ Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  intro S 𝒬 ℓin R s₀ sFin jfin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hLaw g₀ Ytilde hY hrule P' Hhat RL RR Reached Hside SideLt SideLe j hj s hs0 hs1 side pst gst hpst Gst f
  exact hMain _ hQ ⟨Ω, mΩ, P, ℱ, W, hW, sF, hsF, F, hF, hPF, ℱ', What, Hdot, hLaw, g₀, Ytilde, hY, hrule⟩ j hj s hs0 hs1
    side pst gst hpst

/-- The value `φ_j = b + C_f Q_f` at time `t`, input `H` (`stretchVal` at the parameter `z_j`). -/
noncomputable abbrev Det.val (d : Det) (Cf : ℝ) (j : ℕ) (t : ℝ≥0) (H : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) : ℝ :=
  stretchVal d.c d.Λobs Cf (M8.eta d.ℓ j) ⟨√(M8.finTime d.ℓ) * d.E, M8.eta d.ℓ j⟩ t H

/-- The value at the grid point `t`: the right value if a right upper solution at `z_j` exists, else the left
value. On `E'_i` (the clauses at `a_i⁺` hold) a right branch exists, so this is `φ_j(a_i, comparisonPath a_i)`, the start of
`stretch_pack`; where none exists the jump is `0`, and the statement's `f` never reads the right value there (`gst` is an upper
solution at `(pst, side)`). Reached right sides need not carry a right branch for every `j`, so the events cannot require one. -/
noncomputable def Setting.xval {d : Det} (X : Setting d) (Cf : ℝ) (j : ℕ) (t : ℝ≥0) (ω : X.Ω) : ℝ :=
  open Classical in
  if ∃ g, IsUpperSolution (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t) d.S t (M8.param d.E d.ℓ j) g then
    d.val Cf j t (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t)
  else d.val Cf j t (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) t)

/-- **The objects of a grid are the statement's**. -/
structure GridIdent {d : Det} (X : Setting d) (G : GridPart X.P') (Kc : DriftConsts) (ρ : ℕ → X.Ω → ℝ≥0)
    (N₀ : Set X.Ω) : Prop where
  /-- the constants satisfy the constraints of `num_claim` -/
  num : NumHyp d Kc
  jf : G.jf = d.jfin
  mono : Monotone G.a
  a0 : (G.a 0 : ℝ) = d.s₀
  aK : (G.a G.K : ℝ) = d.sFin
  /-- the grid is `gridSet d` -/
  Kdef : G.K = gridK d
  aT : ∀ i, (G.a i : ℝ) = grid (gridSet d) i
  /-- the stop of `j` starts at the first grid point with `h_j ≥ n_obs` -/
  i0K : ∀ j, G.i₀ j ≤ G.K
  i0 : ∀ j i, i < G.K → (G.i₀ j ≤ i ↔ d.nobs ≤ heightLength (1 - (G.a i : ℝ)) (M8.eta d.ℓ j))
  corr : ∀ t : ℝ, M8.IsCorrectionTime d.ℓ d.ℓin t → d.s₀ ≤ t → t ≤ d.sFin → ∃ i ≤ G.K, (G.a i : ℝ) = t
  K0 : G.K₀ = (1 + Kc.Cf) * 36 * d.nobs ^ 5
  X0 : G.X0 = G.K₀
  ε : G.ε = (1 + Kc.Cf⁻¹) * d.ℓin ^ (-800 : ℝ)
  n5 : G.n5 = d.nobs ^ 5
  /-- the stretch constants: the integrated drift and rate of `stretch_pack` from the start of the stop of `j` -/
  D : ∀ j i, G.D j i = if G.i₀ j ≤ i then
    timeIntegral (stretchDrift Kc.Cf Kc.Ck (M8.radius d.ℓin) (M8.eta d.ℓ j) d.Λobs.card) (G.a i) (G.a (i + 1)) else 0
  β : ∀ j i, G.β j i = if G.i₀ j ≤ i then
    timeIntegral (stretchRate Kc.Cf (beta0 d Kc) (M8.eta d.ℓ j)) (G.a i) (G.a (i + 1)) else 0
  Dtot : G.Dtot = DtotF d Kc
  βtot : G.βtot = βtotF d Kc
  /-- the values of the parameters `j ≤ j_fin` (the others are never read) -/
  x : ∀ j ≤ d.jfin, ∀ i ω, G.x j i ω = X.xval Kc.Cf j (G.a i) ω
  /-- `ρ`: the stops of the stretches -/
  hρ : ∀ i ω, G.a i ≤ ρ i ω ∧ ρ i ω ≤ G.a (i + 1)
  w : ∀ j ≤ d.jfin, ∀ k u ω, G.w j k u ω =
    if G.a k ≤ u ∧ u ≤ ρ k ω then d.val Kc.Cf j u (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a k) u ω) else 0
  /-- the stopped value, clamped to the stretch (so that it is integrable for every `u`) -/
  z : ∀ j ≤ d.jfin, ∀ k u ω, G.z j k u ω = d.val Kc.Cf j (max (G.a k) (min u (ρ k ω)))
    (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a k) (max (G.a k) (min u (ρ k ω))) ω)
  y : ∀ j i ω, G.y j i ω = G.z j i (G.a (i + 1)) ω
  hN₀ : X.P' N₀ = 0
  /-- through the end of a stretch the stop is its end, and the value there is the left value -/
  ρE : ∀ i ω, ω ∈ G.E (i + 1) → ω ∉ N₀ → ρ i ω = G.a (i + 1)
  left : ∀ j ≤ d.jfin, ∀ i ω, i < G.K → ω ∈ G.E (i + 1) → ω ∉ N₀ →
    G.y j i ω = d.val Kc.Cf j (G.a (i + 1)) (M8.comparisonPathLeft d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (G.a (i + 1)))
  /-- on successful initialization the events are the reached sides -/
  rr : ∀ ω, X.RL ω d.s₀ → ω ∉ N₀ → ∀ i ≤ G.K, (ω ∈ G.E i ↔ X.RR ω (G.a i))
  run : ∀ ω, X.RL ω d.s₀ → ω ∉ N₀ → ∀ i < G.K, ω ∈ G.E' i → ∀ t : ℝ≥0, G.a i < t → t ≤ ρ i ω → X.RL ω t
  stopL : ∀ ω, X.RL ω d.s₀ → ω ∉ N₀ → ∀ i < G.K, ω ∈ G.E i → ∀ t : ℝ≥0, G.a i < t → t ≤ G.a (i + 1) →
    (ω ∈ G.E' i → ρ i ω < t) → ¬ X.RL ω t
  /-- the stop of a running stretch is after its start, and a stop before its end fails at the right side -/
  stopR : ∀ ω, X.RL ω d.s₀ → ω ∉ N₀ → ∀ i < G.K, ω ∈ G.E' i →
    G.a i < ρ i ω ∧ (ρ i ω < G.a (i + 1) → ¬ X.RR ω (ρ i ω))
  /-- the operator bound along a running stretch while `h_i ≤ n_obs` (`b + Q_f = φ` with `C_f = 1`) -/
  live : ∀ i ≤ d.jfin, ∀ k < G.K, ∀ ω, ω ∉ N₀ → ω ∈ G.E' k → ∀ t : ℝ≥0, G.a k ≤ t → t ≤ ρ k ω →
    heightLength (1 - (t : ℝ)) (M8.eta d.ℓ i) ≤ d.nobs →
    d.val 1 i t (freePath d.S d.ℓ d.ℓin X.What X.Ytilde (G.a k) t ω) ≤ 36 * d.nobs ^ 5

/-- **(Grid)** The concrete grid (item (1'')): every setting carries a grid of the statement's objects. -/
def GridClaim (Q : Det → Prop) : Prop :=
  ∀ d : Det, Q d → ∀ X : Setting d, ∃ (G : GridPart X.P') (Kc : DriftConsts) (ρ : ℕ → X.Ω → ℝ≥0)
    (N₀ : Set X.Ω), GridIdent X G Kc ρ N₀

/-- **(Jump)** The expected jump (item (3')). -/
def JumpClaim (Q : Det → Prop) : Prop :=
  ∀ d : Det, Q d → ∀ X : Setting d, ∀ (G : GridPart X.P') (Kc : DriftConsts) (ρ : ℕ → X.Ω → ℝ≥0) (N₀ : Set X.Ω),
    GridIdent X G Kc ρ N₀ → JumpPart G

/-- **(Path)** The pathwise bound of the stopped value by the chain (item (6)): `c₀ = (1 + C_f)36n_obs⁵` (the operator
bound before `s_j*` and at `s₀⁻`), `c_f = 1 + C_f⁻¹` (`b + Q_f ≤ (1 + C_f⁻¹)φ`); the chain term is `0` before the stop of `j`
starts, and the jump at the last grid point `a_K = s_fin` is added for the target `(s_fin, true)`. -/
def PathClaim (Q : Det → Prop) : Prop :=
  ∀ d : Det, Q d → ∀ X : Setting d, ∀ (G : GridPart X.P') (Kc : DriftConsts) (ρ : ℕ → X.Ω → ℝ≥0) (N₀ : Set X.Ω),
    GridIdent X G Kc ρ N₀ →
    ∀ j, j ≤ d.jfin → ∀ s : ℝ, d.s₀ ≤ s → s ≤ d.sFin → ∀ side : Bool,
    ∀ (pst : X.Ω → ℝ × Bool) (gst : X.Ω → d.Λ → ℂ), X.PstSpec j s side pst gst →
      ∃ k < G.K, ∃ u ∈ Set.Icc (G.a k) (G.a (k + 1)), ∃ N : Set X.Ω, X.P' N = 0 ∧ ∀ ω, ω ∉ N →
        X.fval j pst gst ω ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (G.chainTerm j k u ω + G.jumpK j ω)

/-- **(Bound)** The numerics of the final bound (item (8)). -/
def BoundClaim (Q : Det → Prop) : Prop :=
  ∀ d : Det, Q d → ∀ X : Setting d, ∀ (G : GridPart X.P') (Kc : DriftConsts) (ρ : ℕ → X.Ω → ℝ≥0) (N₀ : Set X.Ω),
    GridIdent X G Kc ρ N₀ →
    (1 + Kc.Cf) * 36 * d.nobs ^ 5 + (1 + Kc.Cf⁻¹) * (2 * G.Y + G.ε * (G.n5 + 2 * G.Y)) ≤ d.Tgt

/-- The probabilistic conclusion from the grid, the jump, the pathwise bound and the numerics. -/
theorem main_of_parts {Q : Det → Prop} (hG : GridClaim Q) (hJ : JumpClaim Q) (hP : PathClaim Q) (hB : BoundClaim Q) :
    MainClaim Q := by
  intro d hQ X j hj s hs0 hs1 side pst gst hpst
  have := X.isProbabilityMeasure_P'
  obtain ⟨G, Kc, ρ, N₀, hI⟩ := hG d hQ X
  obtain ⟨k, hk, u, hu, N, hN, hpath⟩ := hP d hQ X G Kc ρ N₀ hI j hj s hs0 hs1 side pst gst hpst
  have hCf := hI.num.hCf
  exact G.majorant_of_chain (hJ d hQ X G Kc ρ N₀ hI) (hI.jf ▸ hj) (hI.i0K j) hk hu (by positivity) (by positivity) hN hpath
    (hB d hQ X G Kc ρ N₀ hI)

/-- **The final assembly** (no placeholder): the statement from the five named claims. -/
theorem proof_of_parts {Q : Det → Prop} (hNum : NumClaim Q) (hG : GridClaim Q) (hJ : JumpClaim Q) (hP : PathClaim Q)
    (hB : BoundClaim Q) : QD.M8Square.Stmt :=
  stmt_of_main hNum (main_of_parts hG hJ hP hB)

/-- The 23 hypotheses, in order. -/
def Inputs : Prop :=
  QD.M8DualClaim.Stmt ∧
  QD.M1Walk.Stmt ∧
  QD.M2Bracket.Stmt ∧
  QD.M2Ito.Stmt ∧
  QD.M3Drift.Stmt ∧
  QD.M3Noise.Stmt ∧
  QD.M3Residual.Stmt ∧
  QD.M8Jump.Stmt ∧
  QD.M8Weight.Stmt ∧
  QD.Ward.Stmt ∧
  QD.Orbitalbounds.Stmt ∧
  QD.Stability.Stmt ∧
  QD.M3BoxaltClaim.Stmt ∧
  QD.M4DriftClaim.Stmt ∧
  QD.M4InputsClaim.Stmt ∧
  QD.M8BasicClaim.Stmt ∧
  QD.AugmentBrownian.Stmt ∧
  QD.ExitStopping.Stmt ∧
  QD.SchattenInequalities.Stmt ∧
  QD.BrownianRightCont.Stmt ∧
  QD.ItoFormula.Stmt ∧
  QD.ItoIntegralExists.Stmt ∧
  QD.ItoIsometry.Stmt

/-! ### The numerics of the final bound (`Q = FullHyp`) -/

theorem bound_claim : BoundClaim FullHyp := by
  intro d _ X G Kc ρ N₀ hI
  have hn := hI.num
  have hCf := hn.hCf
  have hR := hn.hR
  have hn0 : 0 ≤ d.nobs := Nat.cast_nonneg _
  have hn5 : 0 ≤ d.nobs ^ 5 := pow_nonneg hn0 5
  have hR6 : M8.radius d.ℓin ^ 6 ≤ M8.radius d.ℓin ^ 8 := pow_le_pow_right₀ hR (by norm_num)
  have hR8 : 1 ≤ M8.radius d.ℓin ^ 8 := one_le_pow₀ hR
  have hKε : (2 * (G.K : ℝ) + 1) * G.ε ≤ 1 / 2 := by linarith [G.hκ, G.hβt]
  have hKε0 : 0 ≤ (2 * (G.K : ℝ) + 1) * G.ε := mul_nonneg (by positivity) G.hε
  have hD0 : 0 ≤ DtotF d Kc := by unfold DtotF; have := hn.hCk; positivity
  have hY : G.Y ≤ ((1 + Kc.Cf) * 36 + 256 * Kc.Cf * Kc.Ck ^ 2 + 1) * M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := by
    unfold GridPart.Y
    rw [hI.X0, hI.K0, hI.Dtot, hI.n5]
    have h1 : (2 * (G.K : ℝ) + 1) * G.ε * d.nobs ^ 5 ≤ 1 / 2 * d.nobs ^ 5 := mul_le_mul_of_nonneg_right hKε hn5
    have h2 : DtotF d Kc ≤ 256 * Kc.Cf * Kc.Ck ^ 2 * M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := by
      unfold DtotF
      have : 0 ≤ 256 * Kc.Cf * Kc.Ck ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR6 this) hn5
    have h3 : (1 + Kc.Cf) * 36 * d.nobs ^ 5 ≤ (1 + Kc.Cf) * 36 * M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := by
      have : 0 ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by positivity
      nlinarith
    have h4 : d.nobs ^ 5 ≤ M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := le_mul_of_one_le_left hn5 hR8
    refine max_le ?_ ?_ <;> nlinarith
  have hC := hn.hC
  unfold boundConst at hC
  have hinv : 0 < 1 + Kc.Cf⁻¹ := by positivity
  have hrn : 0 ≤ M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := by positivity
  have h3 : (1 + Kc.Cf) * 36 * d.nobs ^ 5 ≤ (1 + Kc.Cf) * 36 * (M8.radius d.ℓin ^ 8 * d.nobs ^ 5) := by
    have : 0 ≤ (1 + Kc.Cf) * 36 := by positivity
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn5 hR8) this
  have hY0 : 0 ≤ G.Y := G.hK₀.trans (le_max_left _ _)
  have hε2 : G.ε ≤ 1 / 2 := by
    have : G.ε ≤ (2 * (G.K : ℝ) + 1) * G.ε := le_mul_of_one_le_left G.hε (by have : (0 : ℝ) ≤ G.K := G.K.cast_nonneg; linarith)
    linarith
  have hεt : G.ε * (G.n5 + 2 * G.Y) ≤ 1 / 2 * (d.nobs ^ 5 + 2 * G.Y) := by
    rw [hI.n5]
    exact mul_le_mul_of_nonneg_right hε2 (by positivity)
  have h4 : d.nobs ^ 5 ≤ M8.radius d.ℓin ^ 8 * d.nobs ^ 5 := le_mul_of_one_le_left hn5 hR8
  have h5 : (1 + Kc.Cf⁻¹) * (2 * G.Y + G.ε * (G.n5 + 2 * G.Y)) ≤
      (1 + Kc.Cf⁻¹) * (3 * ((1 + Kc.Cf) * 36 + 256 * Kc.Cf * Kc.Ck ^ 2 + 1) + 1) *
        (M8.radius d.ℓin ^ 8 * d.nobs ^ 5) := by
    have hin : 2 * G.Y + G.ε * (G.n5 + 2 * G.Y) ≤
        (3 * ((1 + Kc.Cf) * 36 + 256 * Kc.Cf * Kc.Ck ^ 2 + 1) + 1) * (M8.radius d.ℓin ^ 8 * d.nobs ^ 5) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hin hinv.le
    linarith
  have h6 := mul_le_mul_of_nonneg_right hC hrn
  change _ ≤ d.C * M8.radius d.ℓin ^ (8 : ℕ) * d.nobs ^ (5 : ℕ)
  rw [mul_assoc d.C]
  linarith

end QD.M8Square
