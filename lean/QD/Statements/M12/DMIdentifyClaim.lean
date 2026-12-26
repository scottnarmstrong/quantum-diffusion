module

public import QD.Defs.M9.Parameters
public import QD.Defs.M12.Coefficients
public import QD.Defs.Setting.Diffusion
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `DMIdentifyClaim` (proof of Proposition 17.2, the limit pair of Proposition 17.2 is the pair of Proposition 3.6):
the exact statement


-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral

namespace QD.DMIdentifyClaim

/-- **Claim `DMIdentifyClaim`**, proof of Proposition 17.2 ("Proof of Proposition 17.2 and Proposition 3.6", second
assertion : "For the second assertion fix `f_1, f_2 ∈ C^∞_c(ℝ³)`, let `r → ∞` and take a length `J` whose window contains `r`.
Take `z_1 = E + ir^{-2}` and `z_2 = E - ir^{-2}` in (17.4). … replacing both resolvents in the first line of (17.4) by
the infinite-volume ones gives an error tending to zero in probability, as in Step 2. By (17.6) the multipliers
`Φ_{v_*}(ρ_J,a_J;ξ)` … converge to `Φ_{v_*}(ρ_M,a_M;ξ)` … the infinite-volume pairing converges in probability to … `ρ_M∫f_2ū`"),
with (3.4) `𝒟_M = (2v_*/ρ_M)a_M` (§3.5). The limit pair of `QD.IsCoeffLimit` satisfies
`QD.AreLimitCoefficients`, so `QD.diffusionMatrixOf (v_*(E)) ρ_M a_M` is `𝒟_M`.

Clause map (paper clause; Lean form; difference and reason):

* Setting (§17): `IsAdmissibleLaw μ c_* R_dep`, `I = [lo,hi] ⊂ (-2,2)`, "the parameters of Theorem 3.3": the
  Theorem 3.3 prefix restricted to the L1 block (`B = p.B`), after `c_*` and `I` and before the law; `∃ M₀` after
  the law (lets the thresholds depend on the law), `∀ M ≥ M₀`, `E ∈ I`.
* "the limit pair": every `(a, ρ)` with `QD.IsCoeffLimit μ M B E a ρ` (the coefficients at the lengths `J_j = QD.lengthJ M B j`
  converge to `(a, ρ)` for every choice of upper solutions; its existence is Proposition 17.2, which is not a hypothesis here).
* "the infinite-volume pairing converges in probability to `ρ_M∫f_2ū`": for every probability space carrying conductances `c` of
  law `μ` and `H` with `QD.IsConditionalHamiltonian` (the joint law, as in `QD.Coefficients` and `QD.M12Mass`), and every
  selection `Φ` of Borel calculi of the closures of `hamOp (H ω)` (almost surely a calculus): `QD.AreLimitCoefficients P Φ E a ρ`
  (which also asserts `a ≻ 0`, `ρ > 0`), and `QD.diffusionMatrixOf (v_*(E)) ρ a` is a diffusion matrix `𝒟_M(E)`
  (`QD.IsDiffusionMatrix`).

Satisfiable: admissible laws exist; the pair exists by Proposition 17.2.

Uses: Proposition 3.6 (§3.4 to §3.5, the second assertion and (3.4) from Proposition 17.2), the users of `𝒟_M` in §§18–22 through
`diffusionMatrixOf` of the Proposition 17.2 pair.

Words of the paper's proof: `z_{1,2} = E ± ir^{-2}` in (17.4); infinite-volume resolvents by (15.1) as in Step 2;
(17.6); the multipliers `Φ_{v_*}(ρ_J,a_J;ξ)` converge and are uniformly bounded; dominated convergence; Plancherel,
`(2π)^{-3}∫Φ_{v_*}(ρ_M,a_M;ξ)f̂_1(ξ)f̂_2(-ξ)dξ = ρ_M∫f_2ū`. -/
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
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc lo hi,
  ∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ), IsCoeffLimit μ M p.B E a ρ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
    P.map c = μ → IsConditionalHamiltonian M P c H →
  ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (H ω)).closure (Φ ω)) →
    AreLimitCoefficients P Φ E a ρ ∧ IsDiffusionMatrix P Φ E (diffusionMatrixOf (vStarReal E) ρ a)

end QD.DMIdentifyClaim
