module

public import QD.Defs.M13.Solution
public import QD.Defs.M13.Level
public import QD.Defs.M13.Multiplier
public import QD.Defs.M12.Coefficients
public import QD.Defs.M11.Response
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance
public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 18.2 (Rows for two sites): the exact statement
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff Matrix

namespace QD.Rowslattice

/-- **Proposition 18.2** (setting §18; proof Proposition 18.2).

Standing prefix of §§18–22, in this order:
* the law: `μc` with `IsAdmissibleLaw μc cstar Rdep` ((C1)–(C3) for the law of `c`; (H) is the model predicate below);
* "a compact interval `I₀ ⊂ (-2,2)` fixed first": `I₀ = [a₀, b₀]`, `-2 < a₀ ≤ b₀ < 2`;
* "the structural parameters … of Theorem 3.3 on `I₀`": the prefix of Theorem 3.3
  (`QD.Induction.Stmt`) restricted to the items used, in its order: `∃ ν₀max γ₂max > 0`,
  `∃ Cemp₀ qStar₀ m₀` (threshold functions of the earlier items), `∀ p : M9.Params` with `p.Admissible`, the four orders
  integers, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max`, `∀ C_emp ≥ Cemp₀ p.ν₀ p.b p.b₃` with `qStar₀ C_emp ≤ p.qStar ≤ p.m`,
  `m₀ p.qStar ≤ p.m` (the lines of Theorem 3.3; `C_emp` occurs only in these thresholds); `C_pr, C_bulk, C_G, D₀` do not occur
  and are chosen in the proof. The thresholds come after the law and `I₀`. The lengths are `J_j = lengthJ M p.B j`;
* "`c_D` a common lower bound for the powers in Proposition 17.1 and Proposition 17.2, `ν` the exponent of the spectral range"
  (§18):
  `∃ cD ν > 0` after the law, `I₀` and `p`; then every admissible choice of the exponents, `∀ ν₁ ν₂ σ β` with
  `RowExponents cD ν ν₁ ν₂`, `M17Powers ν₁ ν₂ σ` (18.19), `BetaChoice p.B σ β` (§18.5; "We use the exponents `σ`
 `, `β`; Proposition 18.2 uses only `ν₁, ν₂`, and the prefix is kept uniform for composition);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.
* `𝒟_{M,J}(E)` (18.2): `IsDiffusionMatrixJ (inputLaw μc) sol E J D` for every choice `sol` of upper solutions at
  `(s_J, E + iJ^{-10})` (`IsUpperSolutionChoice`); it depends only on the law, so it is quantified inside the assertion.

Clause map (paper clause; Lean form; difference and reason):

* Standing (§18): "Fix `C_supp > 0` and bulk intervals `I ⊂ int I'`": `I = [a, b]` with `a₀ < a ≤ b < b₀` (the larger `I'` of
  the proof also lies in `I₀`); `0 < C_supp`. The cube `Λ` and `J = J_j` with `J^{200} ≤ r < J^{200B}`: `IsLevelOf M p.B r j`,
  `J = lengthJ M p.B j` (the cube enters only the proof).
* "Fix `k ≥ 1` and, at each scale `r`, a deterministic list of at most `r^k` real smooth tests supported in the ball of radius
  `J^{ν₁}` about the origin with `C^{12}` norms at most `J^{ν₁}`": `Lf : ℕ → ℕ → List (R3 → ℝ)` before `HoldsWHP`, indexed by
  `M, r` (`J` depends on `M`), with the conditions at every level `j` of `r` (`C^{12}` norm as in `QD.IsTestFunctionWithin`).
* "With high probability, simultaneously for `E ∈ I`, the pairs in (18.1), the listed tests, `|x|, |y| ≤ C_supp r` and all
  vectors `ψ₂` at `x`, `ψ₁` at `y`": inside the assertion, `∀ Φ` (Borel calculus; one exists), `∀ j` level, `∀ E ∈ I`,
  `∀ z₁ z₂` with `IsRowPair r J ν₁ E z₁ z₂` (both orders and all signs are pairs of this predicate), `∀ f ∈ Lf M r`, `∀ x y`
  with `Site.norm ≤ C_supp r`. The vectors at one site are handled through the `M × M` block: "for all `ψ₂` at `x`, `ψ₁` at `y`,
  `|⟨ψ₂, Tψ₁⟩| ≤ ε‖ψ₁‖‖ψ₂‖`" is `matOpNorm (T_{xy}) ≤ ε` (equivalent).
* "`|r^{-2}⟨ψ₂, G^∞(z₂) f_r G^∞(z₁)ψ₁⟩ - ⟨ψ₂, [Im G^∞]_{xy}(E+i0)ψ₁⟩Ψ_f(x/r)| ≤ J^{-ν₂/10}‖ψ₁‖‖ψ₂‖`": `G^∞(z) = Φ(s ↦ (s-z)⁻¹)`,
  `f_r = siteMultiplier M (f(·/r))`; the block `siteBlock M (G(z₂) ∘ f_r ∘ G(z₁)) x y`; `[Im G^∞]_{xy}(E+i0) = (2i)⁻¹(G_{xy} -
  G_{yx}^*)(E+i0)` with the boundary blocks (they exist); `Ψ_f(x/r) = rowSolutionPair D r z₁ z₂ f (x/r)` (`0` for equal
  signs) with `D = 𝒟_{M,J}(E)` for every choice (one exists); the bound `J^{-ν₂/10}`.

Not vacuous: the hypotheses are satisfiable (`Lf = fun _ _ => []` is allowed, and nonempty lists as well).

Uses: Proposition 21.4 (the four sign pairs at `z₁ = E + δθ ± iη`, `z₂ = E + δθ' ± iη`, `r²η = J^{-ν₁/2}`).

Words of the paper's proof: Lemma 18.7 at `x₀ = x` and `y`; mesh of energies and pairs; Proposition 15.1 to transfer to the
lattice;
Proposition 12.1, Proposition 11.6 and (15.2) for the coefficient; Step 3 interpolation by (18.22) and
(18.16). -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ cD ν : ℝ, 0 < cD ∧ 0 < ν ∧
  ∀ ν₁ ν₂ σ β : ℝ, RowExponents cD ν ν₁ ν₂ → M17Powers ν₁ ν₂ σ → BetaChoice p.B σ β →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ (Csupp : ℝ) (k : ℕ), 0 < Csupp → 1 ≤ k →
  ∀ Lf : ℕ → ℕ → List (R3 → ℝ),
    (∀ (M r j : ℕ), IsLevelOf M p.B r j →
      let J := lengthJ M p.B j
      ((Lf M r).length : ℝ) ≤ (r : ℝ) ^ k ∧
      ∀ f ∈ Lf M r, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ j : ℕ, IsLevelOf M p.B r j →
      let J := lengthJ M p.B j
      ∀ E ∈ Set.Icc a b,
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D) ∧
        ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D →
        ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
        ∀ f ∈ Lf M r,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            let T : Hil M →L[ℂ] Hil M := Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
              siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)
            matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M T x y -
                rowSolutionPair D r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤
              J ^ (-(ν₂ / 10)))

end QD.Rowslattice
