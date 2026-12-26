module

public import QD.Defs.M9.Parameters
public import QD.Defs.M12.Coefficients
public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 17.5: the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral

namespace QD.M12Mass

/-- **Lemma 17.5** (setting §17; proof Lemma 17.5, proof of Proposition 17.2).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "(C1)–(C3) and (H)": `IsAdmissibleLaw μ c_* R_dep`; random `(c, H)` on a probability space with `c` of law `μ`
  and `QD.IsConditionalHamiltonian M P c H` (the joint law, as in `QD.Main`). `ρ_J = QD.massJ (inputLaw μ) sol E J` for every
  upper solution choice `sol`. The Theorem 3.3 prefix restricted to the L1 block (`p.B`), before the law (reading
  of `QD.M10Finite`).
* "For every `M ≥ M_0`, `E ∈ I` and `J = J_j`" with `C` independent of `M, j, E`.
* (17.23) `|ρ_J(E) - 𝔼Tr[Im G^∞]_{00}(E+i0)/(Mv_*(E))| ≤ CJ^{-1/4}`: `G^∞` through a selection `Φ_ω` of the Borel calculus of
  the closure of `hamOp (H ω)` (almost surely a calculus) and `B_ω` of the boundary block `G_{00}(E+i0)` (almost surely a boundary
  block; it exists almost surely by `BoundaryAsClaim`), for every such selection; `[Im G]_{00} = QD.matImPart`; the trace is real.
  Added: `ω ↦ Tr[Im G]_{00}(E+i0)` is integrable (no junk expectation).

Satisfiable: admissible laws and `(c, H)` with the conditional law exist.

Uses: Proposition 17.2 ((17.6) second line `ρ_M = 𝔼Tr[Im G]_{00}/(Mv_*)`, `|ρ_J - ρ_M| ≤ CJ^{-1/4}`), Proposition 3.6.

Words of the paper's proof: comparison of the auxiliary parameter `E + iJ^{-10}` with `E` at time `s_J` (Proposition 12.1);
continuation to time one; (15.3) and the event of Proposition 15.2 at `≤ J^k` centres (`ManycentersClaim`); Proposition 15.1;
Proposition 15.3
moments; stationarity. -/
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
  let B := p.B
  ∀ (μ : Measure Cond) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc lo hi, ∀ j : ℕ,
    let J := lengthJ M B j
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
      P.map c = μ → IsConditionalHamiltonian M P c H →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (H ω)).closure (Φ ω)) →
    ∀ Bf : Ω → Matrix (Fin M) (Fin M) ℂ, (∀ᵐ ω ∂P, IsBoundaryBlock (Φ ω) E 0 0 (Bf ω)) →
      Integrable (fun ω => (matImPart (Bf ω)).trace.re) P ∧
      |massJ (inputLaw μ) sol E J - (∫ ω, (matImPart (Bf ω)).trace.re ∂P) / (M * vStarReal E)| ≤
        C * J ^ (-(1 / 4 : ℝ))

end QD.M12Mass
