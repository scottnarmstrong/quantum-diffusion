module

public import QD.Defs.M4.Tests
public import QD.Defs.M3.Band
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Definition 8.6, Definition 8.7, Definition 8.9, Definition 8.10; the cases of the sharp bound, `(P1)`–`(P3)`, `ϑ_k`, `w_j`, `Ψ`
(§8)

Sources: (Definition 8.6) (Definition 8.7),
§8.2 (the cases (a)–(c)) (Definition 8.9: (8.9), (8.10), (8.11)) (Definition 8.10) (`(P1)`–`(P3)`), §8.4 (`ϑ_k`), §8.5
(`w_j`) (`Ψ(k₁,k₂,k₃)`, (8.28)).

Data at a time: as in `QD/Defs/M4/Tests.lean`. At the upper parameter `z = E + iη` with semicircle value `m` (passed as in the
definitions:
`QD.scStieltjes z` for `η > 0`, `QD.mscBoundary E` for `η = 0`), `K⁺_s = K_s(z, z̄) = QD.walkKernel S s m (conj m)`,
`K⁺⁺_s = QD.walkKernel S s m m`, `X⁺_s = 𝒳(G, G^*)`, `X⁺⁺_s = 𝒳(G, G)`. The entries of `X⁺` are real and nonnegative (a fact);
where the paper sums them as reals, the real part is taken.
-/

@[expose] public section

open scoped Matrix NNReal ComplexOrder ComplexConjugate

namespace QD.M4

open QD.M3

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Basic, empirical and evolution bounds -/

/-- The basic bounds (8.3) at a time (Definition 8.6 ), with `h = h(s)`: `log(n + M) ≤ R`, `h ≥ L/2`, and
for all sites `R⁻¹ Id ⪯ Im (G_{s₀})_{xx} ⪯ R Id` and `‖G_{xx} - (G_{s₀})_{xx}‖ ≤ R⁻²/10`. -/
def BasicBounds (n : ℕ) (L R h : ℝ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  Real.log ((n : ℝ) + M) ≤ R ∧ L / 2 ≤ h ∧
    ∀ x, Matrix.PosSemidef (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1) ∧
      Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)) ∧
      matOpNorm (block G x x - block G₀ x x) ≤ (R ^ 2)⁻¹ / 10

/-- The additional basic bound for the continuation, (8.4) (Definition 8.6): `‖H'_s - ∑ₓ Pₓ H'_s Pₓ‖ ≤ R²`. -/
def OffDiagonalBound (R : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  matOpNorm (H' - ∑ x, siteProj M x * H' * siteProj M x) ≤ R ^ 2

/-- The empirical bounds (8.5) (Definition 8.7 ), with `C_w ≥ 1` and `c_w ∈ (0, 1]`: for every
box `Λ' ⊆ Λ` of side lengths at least `min(n, J)`, the mean of `(S Im g_{s₀})ₓ^{-1000}` over `Λ'` is at most `C_w`, and the root mean
square of `((S Im g_{s₀})ₓ - C_w)₊` over `Λ'` is at most `c_w`. Side condition statements must assert: `S Im g_{s₀} > 0` on `Λ`
(at a zero weight Lean's `0⁻¹ = 0` replaces the paper's `+∞`, which would weaken the first bound; under (8.3) the weights are
at least `R⁻¹`, §8.1, but the bounds are also read through `QD.M4.PersistP1` and `QD.M4.SharpCaseCont`). -/
def EmpiricalBounds (Cw cw : ℝ) (n : ℕ) (J : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) : Prop :=
  1 ≤ Cw ∧ 0 < cw ∧ cw ≤ 1 ∧
    ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q →
      boxMean Q (fun x => (weightField S g₀ x)⁻¹ ^ 1000) ≤ Cw ∧
        √(boxMean Q (fun x => max (weightField S g₀ x - Cw) 0 ^ 2)) ≤ cw

/-- The conditions of the evolution common to both systems (Definition 8.9 ), with `h = h(s)`: for all
sites `‖G_{xy}‖ ≤ R²`, `R⁻² ≤ Im gₓ ≤ R²`; `‖X⁺_s‖ ≤ 4h²`, `‖X⁺⁺_s - K⁺⁺_s‖ ≤ ε₂h²` ((8.9)); `h ≤ n` and
`‖X⁺_s - K⁺_s‖ ≤ ε₂h²`. -/
def EvolutionCore (S : Matrix Λ Λ ℝ) (s η : ℝ) (m : ℂ) (n : ℕ) (R ε₂ : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop :=
  (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) ∧
    matOpNorm (twoRes G Gᴴ) ≤ 4 * heightLength (1 - s) η ^ 2 ∧
    matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * heightLength (1 - s) η ^ 2 ∧
    heightLength (1 - s) η ≤ n ∧ matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ ε₂ * heightLength (1 - s) η ^ 2

/-- The moment condition (8.10) for the continuation (Definition 8.9): `maxᵢ h^{-200} ‖(X⁺_s - K⁺_s)^{[200eᵢ]}‖ ≤ h²`, with the
unnormalized displacement `Y^{[k]}` (`QD.siteDisplace`). -/
def MomentHyp (S : Matrix Λ Λ ℝ) (s η : ℝ) (m : ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ i : Fin 3, (heightLength (1 - s) η ^ 200)⁻¹ *
      matOpNorm (siteDisplace (Pi.single i 200) (twoRes G Gᴴ - walkKernel S s m (conj m))) ≤ heightLength (1 - s) η ^ 2

/-- The weighted condition (8.11) with jumps (Definition 8.9), with `h = h(s)`, `h̃ = τ^{-1/2}` and the denominators (7.16):
if `h̃ ≤ h L^{10⁻⁸}`, then for `0 < |k| < q_*` and every site `y`,
`∑ₓ (S Im g_{s₀})ₓ |(x - y)^k|²/γ_{|k|}² ((X⁺_s)_{xy} + (X⁺_s)_{yx}) ≤ 3^{-2q_*}/100 · (h̃²)^{1-|k|/q_*} (h²)^{|k|/q_*} Im g_{s₀,y}`. -/
def JumpWeightedHyp (S : Matrix Λ Λ ℝ) (L s η : ℝ) (qstar : ℕ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  heightLength (1 - s) 0 ≤ heightLength (1 - s) η * L ^ (1 / 10 ^ 8 : ℝ) →
    ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qstar → ∀ y : Λ,
      ∑ x, weightField S g₀ x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
          jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs k) ^ 2) *
        (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re ≤
      (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 *
        ((heightLength (1 - s) 0 ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / qstar) *
          (heightLength (1 - s) η ^ 2) ^ ((multiIndexAbs k : ℝ) / qstar)) * (g₀ y).im

/-! ### The exit time (Definition 8.10) -/

/-- The exit time (Definition 8.10 ): the infimum of the times in `[s_in, s_fin]` at which one of the bounds fails
(`ok t` is false), capped at `s_fin`, with `inf ∅ = +∞`. Written as the infimum of the failure times together with `s_fin`, which
is that number (the set is nonempty and bounded below by `s_in`). The predicate `ok t` is supplied by the statements: the basic
bounds, the conditions of the evolution with `ε₂` and the orbital tests at `t` (with the branch, for `η = 0`, required at the
initial input and at the corrections reached, and the value after the jump at a correction). -/
noncomputable def exitTime (sIn sFin : ℝ) (ok : ℝ → Prop) : ℝ :=
  sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ ok t} ∪ {sFin})

/-! ### The three cases of the sharp weighted column bound and the hypotheses of the persistence -/

/-- The cases (b) and (c) of the sharp weighted column bound for the continuation (§8.2), with `τ = 1 - s`: (b)
`τ ≥ η` and `C_w = 0`; (c) `τ < η ≤ J^{-10}`, `C_d ≥ 100` and the empirical bounds with `C_w` and some `c_w ≤ C_d⁻⁴`. (Case (a),
the tests with jumps, takes `C_w = 0`.) -/
def SharpCaseCont (s η J Cd Cw : ℝ) (n : ℕ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) : Prop :=
  (η ≤ 1 - s ∧ Cw = 0) ∨
    (1 - s < η ∧ η ≤ J ^ (-10 : ℝ) ∧ 100 ≤ Cd ∧ ∃ cw, cw ≤ Cd ^ (-4 : ℝ) ∧ EmpiricalBounds Cw cw n J S g₀)

/-- Hypothesis `(P1)` of the persistence for the continuation (§8.2): `η ≤ J^{-10}`, and the empirical bounds hold with
`C_w` and some `c_w ≤ C_d⁻⁴`. -/
def PersistP1 (η J Cd Cw : ℝ) (n : ℕ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) : Prop :=
  η ≤ J ^ (-10 : ℝ) ∧ ∃ cw, cw ≤ Cd ^ (-4 : ℝ) ∧ EmpiricalBounds Cw cw n J S g₀

/-- Hypothesis `(P2)` of the persistence with jumps (§8.2): at most `C_cor log L` inserted corrections,
`q_max - q_* ≤ C_cor log L` (`q_max` the largest order at `s_in`), and `∫_{s_in}^{s_fin} h² ds ≤ C_cor log L` with
`h(t) = (1 - t + η)^{-1/2}`. -/
def PersistP2 (Ccor L η sIn sFin : ℝ) (T : Finset ℝ≥0) (qstar qmaxIn : ℕ) : Prop :=
  (T.card : ℝ) ≤ Ccor * Real.log L ∧ ((qmaxIn : ℝ) - qstar) ≤ Ccor * Real.log L ∧
    dampingTime (fun t => heightLength (1 - t) η) sIn sFin ≤ Ccor * Real.log L

/-- Hypothesis `(P3)` of the persistence with jumps (§8.2), for the corrections `C` in `(s_in, s_ex]`: `Gpre t` and
`Gpost t` are the shifted resolvents just before and after the correction at `t` (left limit and value at `t`), `qmax t` the
largest order after it. For every orientation, site `x₀`, unit vector `ψ` and multi-index `k`, over the corrections after which `k`
is tested (`q_* ≤ |k| ≤ q_max(t)`), the absolute jumps of the normalized fourth-power, column and Schatten tests (the box is `Λ`)
sum to at most `1/8`, and so do, for all sites `x, y`, the norms of the jumps of `G^{(k)}_{xy}/𝖻`. Thresholds at `t` use
`h = h(t)`, `h̃ = τ(t)^{-1/2}`; the denominators are (7.16). -/
def PersistP3 (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η : ℝ) (qpol qstar : ℕ)
    (qmax : ℝ≥0 → ℕ) (C : Finset ℝ≥0) (Gpre Gpost : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ adj : Bool, ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, IsUnitVec ψ → ∀ k : Fin 3 → ℕ,
    let ori : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun G => if adj then Gᴴ else G
    let hh : ℝ≥0 → ℝ := fun t => heightLength (1 - t) η
    let γ : ℝ≥0 → ℕ → ℝ := fun t => jumpDenominators L (heightLength (1 - t) 0) qstar
    let Ck := C.filter fun t => qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t
    ∑ t ∈ Ck, |normFourth (wJump L (hh t)) (ori (Gpost t)) x₀ ψ - normFourth (wJump L (hh t)) (ori (Gpre t)) x₀ ψ| ≤ 1 / 8 ∧
    ∑ t ∈ Ck, |normColumn (hh t) S g₀ G₀ (orbDisplaceNorm (γ t) k (ori (Gpost t))) x₀ ψ -
      normColumn (hh t) S g₀ G₀ (orbDisplaceNorm (γ t) k (ori (Gpre t))) x₀ ψ| ≤ 1 / 8 ∧
    ∑ t ∈ Ck, |normSchatten (fJump L) (hh t) qpol (weightedDisplaced S g₀ (γ t) k (ori (Gpost t))) Λ -
      normSchatten (fJump L) (hh t) qpol (weightedDisplaced S g₀ (γ t) k (ori (Gpre t))) Λ| ≤ 1 / 8 ∧
    ∀ x y : Λ, ∑ t ∈ Ck, matOpNorm (normBlock (bJump L) (orbDisplaceNorm (γ t) k (ori (Gpost t))) x y -
      normBlock (bJump L) (orbDisplaceNorm (γ t) k (ori (Gpre t))) x y) ≤ 1 / 8

/-! ### Quantities of the proofs of §8 cited by later sections -/

/-- `ϑ_k = min(|k|/q, 1)` for a family of order `q` (§8.4). -/
noncomputable def thetaIndex (q : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  min ((multiIndexAbs k : ℝ) / q) 1

/-- `w_j = 24 (1 + C_w) (h̃²)^{1-ϑ_j} (h²)^{ϑ_j}` (§8.5), for a family of order `q`. -/
noncomputable def weightBound (Cw ht h : ℝ) (q : ℕ) (j : Fin 3 → ℕ) : ℝ :=
  24 * (1 + Cw) * ((ht ^ 2) ^ (1 - thetaIndex q j) * (h ^ 2) ^ thetaIndex q j)

/-- `Ψ(k₁, k₂, k₃) = ∑_{x,y,y'} (S Im g_{s₀})ₓ (X⁺_s)_{xy} S_{yy'} p_{y'} |(x-y)^{k₁}|²/γ_{|k₁|}² |(y-y')^{k₂}|²/γ_{|k₂|}²
|(y'-x₀)^{k₃}|²/γ_{|k₃|}²` (§8.5, (8.28)), with `pₓ` the column weights of `G` at `(x₀, ψ)` and `X⁺_s = 𝒳(G, G^*)`. -/
noncomputable def psiTerm (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ)
    (γ : ℕ → ℝ) (k₁ k₂ k₃ : Fin 3 → ℕ) : ℝ :=
  ∑ x, ∑ y, ∑ y', weightField S g₀ x * (twoRes G Gᴴ x y).re * S y y' * columnWeight G x₀ ψ y' *
    ((displacementMonomial k₁ (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k₁) ^ 2) *
    ((displacementMonomial k₂ (y.1 - y'.1) : ℝ) ^ 2 / γ (multiIndexAbs k₂) ^ 2) *
    ((displacementMonomial k₃ (y'.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k₃) ^ 2)

end QD.M4
