module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M8.Setup
public import QD.Defs.M8.Count

/-!
# Lemma 14.8 (transport of the box estimate to the scalar shift): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Transport

/-- **Lemma 14.8** (setting §14.3, §14.5; proof Lemma 14.8).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `j ≥ 1`, `IH(j)`; prefix Σ, `∀ C_G`, `∃ D₀min ∀ D₀`, `∀ C_𝖺 C_𝖾`; `∀ C_cnt, c_box > 0`,
  `Θ = C_cnt log J`; the cube `Λ` of side `n ∈ [J^{80}, 3J^{100}]`, `x₀ ∈ Λ`, `E ∈ I_j` (§14.1).
* "With `L = ℓ_in` and `n_obs` as in (13.1)": `L = QD.M8.ellIn M Θ`, `n_obs = QD.M8.nObs M Θ c_box` (both cases).
* "let `Q = Λ_obs` be an inward cube of side `n_obs` with corner `x₀`": `Q = QD.M8.orientedBox x₀ σ 0 n_obs ⊆ Λ` for signs
  `σᵢ = ±1` (inward: contained in `Λ`).
* "On the normalized cube of (14.5)": the matrix `s_J^{-1/2} H^Λ_{s_J}`; `G₁(E_* + iη_*)` is `QD.matResolvent` of it at
  `QD.normalizedShift J E`.
* "outside probability `C(1 + log Θ)e^{-2Θ}`": `∃ Cp` (after the constants of Proposition 13.2), bound `Cp(1 + log Θ)e^{-2Θ}`.
* "there exists `Y` with `0 ⪯ Y ⪯ L[Im G₁(E_* + iη_*)]_{QQ} + o(1)Id`": `Y = P_Q Y P_Q` (an orbital matrix on `Q`, the convention
  of `QD.M8.BoxBounds`), `Y ⪰ 0`, `L P_Q Im G₁ P_Q + εP_Q - Y ⪰ 0`; `o(1)`: `∀ ε > 0` before `M₀`.
* "It satisfies (13.3) with half the lower trace constant and, in the second case, the same diagonal bound": the trace clauses of
  (13.3) with `c/2`, `C`, and `ℓ_in^{100}`; in the second case (`¬ IsSmallOrbitalCase`) `QD.M8.BoxDiagBound C_diag`.
  The constants `c, C, C_diag` (and `Cp`) of Proposition 13.2: `∃` right after Σ, before `C_G` and `c_box` (Proposition 14.1: `N_*`
  depends only on
  `k_*`, the trace and diagonal constants). The order bound `Y ⪯ ℓ_in[Im G₁(E + iℓ^{-2})]` of
  (13.3) is replaced by the transported bound above (the paper's "satisfies (13.3)" refers to the trace bounds; the order bound is
  the displayed one).

Not vacuous: as `QD.Induction.Stmt`.

Uses: Proposition 14.1/`M9CountstepClaim` ((14.9) supplies the starting estimate of Proposition 13.3 and the second case).
Words of the proof: Proposition 13.2 at `b₁, b₂` with probability `9/10` from Lemma 14.4 (first case) or §M6 (second case); the
comparison of §M8 from `η = ℓ^{-2}` down to `η_*` along the doubling lengths; `L^{50}√(Θ/(Mn_obs))`; exceptions `e^{-2Θ}` once and
`e^{-3Θ} + e^{-4Θ}` per step. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ ctr Ctr Cdiag Cp : ℝ, 0 < ctr ∧
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∀ Ccnt cbox : ℝ, 0 < Ccnt → 0 < cbox →
  ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
    let J := lengthJ M p.B j
    let Θ := countTheta Ccnt J
    let L := M8.ellIn M Θ
    let nobs := M8.nObs M Θ cbox
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → J ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ 3 * J ^ (100 : ℝ) →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ x₀ σ : Fin 3 → ℤ, x₀ ∈ Λ → (∀ i, σ i = 1 ∨ σ i = -1) →
    let Q := M8.orientedBox x₀ σ 0 nobs
    Q ⊆ Λ →
    let G₁ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω =>
      matResolvent ((((Real.sqrt (timeOf J))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)
        (normalizedShift J E)
    let PQ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q
    P {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        PQ * Y * PQ = Y ∧ Y.PosSemidef ∧
        ((L : ℂ) • (PQ * matImPart (G₁ ω) * PQ) + (ε : ℂ) • PQ - Y).PosSemidef ∧
        ctr / 2 * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re ∧
        ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3 ∧
        ((Y * Y).trace).re ≤ L ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5 ∧
        (¬ M8.IsSmallOrbitalCase M Θ → M8.BoxDiagBound Cdiag Q Y)} ≤
      ENNReal.ofReal (Cp * (1 + Real.log Θ) * Real.exp (-2 * Θ))

end QD.M9Transport
