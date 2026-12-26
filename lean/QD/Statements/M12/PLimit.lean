module

public import QD.Defs.M9.Parameters
public import QD.Defs.M12.Coefficients
public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 17.2 (The limit matrix): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral

namespace QD.PLimit

/-- **Proposition 17.2** (setting §17; proof Proposition 17.2).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `IsAdmissibleLaw μ c_* R_dep`, `I = [lo,hi] ⊂ (-2,2)`, "the parameters of Theorem 3.3": only `B`
  occurs; the Theorem 3.3 prefix restricted to the L1 block (`B = p.B`), before the law. `(a_J, ρ_J)`: every `A`
  with `QD.IsCoeffMatrixJ` and `QD.massJ`, for the law `inputLaw μ` and every upper solution choice `sol` at `(s_J, E+iJ^{-10})`.
* "There exist `C, c > 0` independent of `M`": `∃ C c` after the L1 prefix, then `∃ M₀, ∀ M ≥ M₀`. The Hölder exponent `α` ("an
  exponent independent
  of `M`") is also chosen before `M₀`; the Hölder constant may depend on `M`.
* (17.5): `‖a_J - a_{J^B}‖ + |ρ_J - ρ_{J^B}| ≤ CJ^{-c}` with `J^B = J_{j+1}`.
* "The pairs `(a_J, ρ_J)` converge to a deterministic pair `(a_M, ρ_M)`": `∃ aM ρM : I → …` (deterministic: functions of `E`
  chosen before the probability space) with `QD.IsCoeffLimit μ M B E (aM E) (ρM E)` (which also asserts that every `a_{J_j}`
  exists).
* (17.6) first line: `‖𝒟_{M,J} - 𝒟_M‖ + ‖a_J - a_M‖ + |ρ_J - ρ_M| ≤ CJ^{-c}` with `𝒟 = QD.diffusionMatrixOf v_*(E)` of the
  pairs. Second line: `ρ_M(E) = 𝔼Tr[Im G^∞]_{00}(E+i0)/(Mv_*(E))` (joint law `IsConditionalHamiltonian`, selections of the
  calculus and of the boundary block as in `QD.M12Mass`; integrability added) and `|ρ_J - ρ_M| ≤ CJ^{-1/4}`.
* (17.7): `‖a_M(E) - a_M(E')‖ + |ρ_M(E) - ρ_M(E')| ≤ C(J^{-c} + J^{800}|E - E'|)` for `E, E' ∈ I` and every `J = J_j`.
* "In particular, `a_M` and `ρ_M` are Hölder continuous on `I` with an exponent independent of `M`": `∃ α > 0` before `M₀` and,
  for each `M`, `∃ K` with `‖a_M(E) - a_M(E')‖ + |ρ_M(E) - ρ_M(E')| ≤ K|E - E'|^α`.
* "Two choices of the parameters and auxiliary constructions for which Proposition 16.1–Proposition 17.1 hold at the same `M`
  for the same law of `H` give the same limit on their common bulk interval": for two ratios `B, B'` (each eventually) and two
  bulk intervals `I, I'`, for large `M` the limits agree at every `E ∈ I ∩ I'` (the auxiliary constructions — grids, cubes — do
  not enter the encoded `a_J`, so only `B` and `I` vary): a second record `p'` (with `C_emp'`) under the same L1 thresholds.
* `‖·‖ = matOpNorm`.

Satisfiable: admissible laws exist.

Uses: Proposition 3.6 (§3.5 through `QD.AreLimitCoefficients`), Proposition 3.7, Proposition 21.4, Proposition 22.3, Proposition
22.2,
Proposition 21.1, Proposition 3.8, Proposition 18.2, Definition 22.1, Lemma 22.4 (the limit pair, its rate `CJ^{-c}` at power
`201σ`,
§18.5, and the Hölder bound).

Words of the paper's proof: at `r = J^{200B}` both `J` and `J^B` estimate the first line of (17.4) (Proposition 17.1); seven
wave packets and Lemma 17.4; (17.13); geometric series; Lemma 17.5; Proposition 16.1; (17.18) for
nearby energies; Proposition 15.1. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ (μ : Measure Cond) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
  (let B := p.B
  ∃ C c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    let I := Set.Icc lo hi
    let Jl : ℕ → ℝ := lengthJ M B
    ∃ (aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ → ℝ),
      (∀ E ∈ I, IsCoeffLimit μ M B E (aM E) (ρM E)) ∧
      -- (17.5)
      (∀ E ∈ I, ∀ (j : ℕ) (sol sol' : UpperSolMap M) (A A' : Matrix (Fin 3) (Fin 3) ℝ),
        IsUpperSolutionChoice (timeOf (Jl j)) (auxParam E (Jl j)) sol →
        IsUpperSolutionChoice (timeOf (Jl (j + 1))) (auxParam E (Jl (j + 1))) sol' →
        IsCoeffMatrixJ (inputLaw μ) sol E (Jl j) A → IsCoeffMatrixJ (inputLaw μ) sol' E (Jl (j + 1)) A' →
        matOpNorm (A - A') + |massJ (inputLaw μ) sol E (Jl j) - massJ (inputLaw μ) sol' E (Jl (j + 1))| ≤
          C * Jl j ^ (-c)) ∧
      -- (17.6), first line and the rate `J^{-1/4}` of the mass
      (∀ E ∈ I, ∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
        IsUpperSolutionChoice (timeOf (Jl j)) (auxParam E (Jl j)) sol → IsCoeffMatrixJ (inputLaw μ) sol E (Jl j) A →
        let ρJ := massJ (inputLaw μ) sol E (Jl j)
        matOpNorm (diffusionMatrixOf (vStarReal E) ρJ A - diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) +
            matOpNorm (A - aM E) + |ρJ - ρM E| ≤ C * Jl j ^ (-c) ∧
          |ρJ - ρM E| ≤ C * Jl j ^ (-(1 / 4 : ℝ))) ∧
      -- (17.6), second line: the mass as an expectation
      (∀ E ∈ I, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
        P.map c = μ → IsConditionalHamiltonian M P c H →
        ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (H ω)).closure (Φ ω)) →
        ∀ Bf : Ω → Matrix (Fin M) (Fin M) ℂ, (∀ᵐ ω ∂P, IsBoundaryBlock (Φ ω) E 0 0 (Bf ω)) →
          Integrable (fun ω => (matImPart (Bf ω)).trace.re) P ∧
          ρM E = (∫ ω, (matImPart (Bf ω)).trace.re ∂P) / (M * vStarReal E)) ∧
      -- (17.7)
      (∀ E ∈ I, ∀ E' ∈ I, ∀ j : ℕ,
        matOpNorm (aM E - aM E') + |ρM E - ρM E'| ≤ C * (Jl j ^ (-c) + Jl j ^ (800 : ℝ) * |E - E'|)) ∧
      -- Hölder continuity with an exponent independent of `M`
      ∃ K : ℝ, ∀ E ∈ I, ∀ E' ∈ I, matOpNorm (aM E - aM E') + |ρM E - ρM E'| ≤ K * |E - E'| ^ α) ∧
  -- uniqueness of the limit
  ∀ lo' hi' : ℝ, -2 < lo' → lo' ≤ hi' → hi' < 2 →
  ∀ p' : M9.Params, p'.Admissible →
    (∃ k : ℕ, p'.qStar = k) → (∃ k : ℕ, p'.m = k) → (∃ k : ℕ, p'.q₀ = k) → (∃ k : ℕ, p'.qMid = k) →
    p'.ν₀ ≤ ν₀max → p'.γ₂ ≤ γ₂max →
  ∀ Cemp' : ℝ, Cemp₀ p'.ν₀ p'.b p'.b₃ ≤ Cemp' → qStar₀ Cemp' ≤ p'.qStar → p'.qStar ≤ p'.m → m₀ p'.qStar ≤ p'.m →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ E ∈ Set.Icc lo hi ∩ Set.Icc lo' hi', ∀ (a a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ ρ' : ℝ),
      IsCoeffLimit μ M p.B E a ρ → IsCoeffLimit μ M p'.B E a' ρ' → a = a' ∧ ρ = ρ'

end QD.PLimit
