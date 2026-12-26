module

public import QD.Defs.M16.Spread
public import QD.Defs.M13.Level
public import QD.Defs.M12.Coefficients
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance

/-!
# Proposition 22.1 (Proposition 22.2, Critical widths): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.Critical

/-- **Proposition 22.1 (Proposition 22.2)** (Definition 22.1; common proof with Proposition 22.3
proof of Proposition 22.2).

Standing prefix of §§18–22, in this order:
* the law: `μc` with `IsAdmissibleLaw μc cstar Rdep` ((C1)–(C3) for the law of `c`; (H) is the model predicate below);
* "a compact interval `I₀ ⊂ (-2,2)` fixed first": `I₀ = [a₀, b₀]`, `-2 < a₀ ≤ b₀ < 2`;
* "the structural parameters … of Theorem 3.3 on `I₀`": the prefix of Theorem 3.3
  (`QD.Induction.Stmt`) restricted to the items used, in its order: `∃ ν₀max γ₂max > 0`,
  `∃ Cemp₀ qStar₀ m₀` (threshold functions of the earlier items), `∀ p : M9.Params` with `p.Admissible`, the four orders
  integers, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max`, `∀ C_emp ≥ Cemp₀ p.ν₀ p.b p.b₃` with `qStar₀ C_emp ≤ p.qStar ≤ p.m`,
  `m₀ p.qStar ≤ p.m` (the lines of Theorem 3.3; `C_emp` occurs only in these thresholds); `C_pr, C_bulk, C_G, D₀` do not occur
  and are chosen in the proof. The thresholds come after the law and `I₀`. The lengths are `J_j = lengthJ M p.B j`;
* "`c_D` a common lower bound for the powers in Proposition 17.1 and Proposition 17.2, `ν` the exponent of the spectral range" (§18):
  `∃ cD ν > 0` after the law, `I₀` and `p`; then every admissible choice of the exponents, `∀ ν₁ ν₂ σ β` with
  `RowExponents cD ν ν₁ ν₂`, `M17Powers ν₁ ν₂ σ` (18.19), `BetaChoice p.B σ β` (§18.5; "We use the exponents `σ`
  and `β` fixed with (18.19)", §22);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.
* `𝒟_M(E)`: **reading** `diffusionMatrixOf (v_*(E)) ρ_M a_M` for every pair with `IsCoeffLimit μc M p.B E a_M ρ_M` (the pair of
  Proposition 17.2, deterministic, so it can be quantified inside the high-probability assertion, which does not see `P`). That this is
  `IsDiffusionMatrix` (3.4) is a separate statement; existence of the pair is Proposition 17.2.

Clause map (paper clause; Lean form; difference and reason):

* "Fix a bulk interval `I`": `I = [a, b]` with `a₀ < a ≤ b < b₀` (it and the larger intervals of the proof lie in `I₀`,
  §18); "a real nonzero `χ ∈ C^∞_c((-1,1))`": `ContDiff ℝ ∞ χ`, `tsupport χ ⊆ (-1,1)`, `χ ≠ 0`; "`l ∈ ℕ₀`, `C_supp > 0`
  and `T ≥ 0`".
* "There is `c > 0`": `∃ c > 0` after the fixed data. The constants `C(χ,l,p)` of the moments: `∃ Cmom : ℝ → ℝ` at the same
  place (they do not depend on `M`, Lemma 22.4).
* "with high probability, simultaneously for `E ∈ I`, `|x₀| ≤ C_supp r`, local preparations `ψ` of radius `l` about `x₀`,
  `r^{-2} ≤ δ ≤ r^{-2+β}` and `|t| ≤ T`": inside the assertion, for every Borel calculus `Φ` of the closure of `hamOp H` (and one
  exists, so the assertion is not vacuous), `∀ E ∈ I, ∀ x₀, Site.norm x₀ ≤ C_supp r, ∀ ψ, IsLocalPreparation M l x₀ ψ,
  ∀ δ ∈ [r^{-2}, r^{-2+β}]`, and `∀ t, |t| ≤ T` innermost.
* "`Z_H ≥ r^{-1}δ^{2l+1}`": `r⁻¹ δ^{2l+1} ≤ filterMass Φ χ E δ ψ`.
* "and `𝒵 > 0`": `𝒵` presupposes the data of Definition 22.1, which are **Added conclusions**: `A(E)` invertible for `l ≥ 1`
  (`IsUnit (ballMatrix H x₀ l E)`, from Corollary 19.5 / Proposition 19.4 in the proof) and the limit `Y₀ = [Im G]_{𝖢⁺𝖢⁺}(E+i0)` exists
  (`∃ Y₀, IsImBoundaryMatrix Φ E (shellBall x₀ (l+1)) Y₀`; unique); then `0 < spreadMass H x₀ l E δ ψ χ Y₀`.
* "the measure `Γ` is a probability measure with `∫|ω|^p dΓ ≤ C(χ,l,p)` for every `p ≥ 0`": `IsProbabilityMeasure Γ`, and for
  `q ≥ 0` (Lean name of `p`, which is the parameter record) `|ω|^q` integrable with `∫ ≤ Cmom q`.
* "`|Z_H/𝒵 - 1| + d_BL(π_t, ρ_t) + |∫|x|⁴ d(π_t - ρ_t)| ≤ r^{-c}`": `ρ_t` presupposes `𝒟_M(E)` (Definition 22.1: "`𝒟_M` is defined
  on `E + δ[-1,1]`"), a **Added conclusion**: a pair `(a_M, ρ_M)` with `IsCoeffLimit` at `E` exists; then for every pair `(a_M, ρ_M)` of Proposition 17.2 at
  `E`, with
  `D = 𝒟_M(E)`, `π_t = positionLaw Φ χ E δ r t ψ`, `ρ_t = spreadComparison … D r t`: `ρ_t` a probability measure and `|x|⁴`
  integrable against `π_t` and `ρ_t` (the paper's integral of `|x|⁴` against the signed difference presupposes both), and
  the inequality with `r^{-c}`.

Not vacuous: the hypotheses (law, parameters, exponents, data) are satisfiable (`QD.ModelExamples` laws; admissible exponents
exist for every `cD, ν > 0`); the assertion is about an event, so the statement is not vacuous for the model `P` of (H).

Uses: Proposition 3.8 (`Z_H > 0`, `d_BL(π_t,ρ_t) ≤ r^{-c}`, the fourth moments; the rate `c` independent of `M`;
the same `β` as Proposition 22.3), Theorem 3 (`RandomLocal`) through Proposition 3.8.

Words of the paper's proof: events of Corollary 19.5, Lemma 22.6, Proposition 21.4, Proposition 18.2, Proposition 15.2, (18.21); the mass `Z_H` by
Proposition 21.4 with `f ≡ 1` and Plancherel; characteristic functions by Proposition 21.4 at `δ`, Fourier inversion for the partition of
Lemma 22.5 at `R = r^b`; tails and fourth moments by Lemma 22.6 and the moments (22.1). -/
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
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∀ (l : ℕ) (Csupp T : ℝ), 0 < Csupp → 0 ≤ T →
  ∃ (c : ℝ) (Cmom : ℝ → ℝ), 0 < c ∧
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      ∀ δ : ℝ, (r : ℝ) ^ (-2 : ℝ) ≤ δ → δ ≤ (r : ℝ) ^ (-2 + β) →
        (r : ℝ)⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧
        (1 ≤ l → IsUnit (ballMatrix H x₀ l (E : ℂ))) ∧
        ∃ Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀ ∧
          let 𝒵 := spreadMass H x₀ l E δ ψ χ Y₀
          let Γ := spreadLaw H x₀ l E δ ψ χ Y₀
          0 < 𝒵 ∧ IsProbabilityMeasure Γ ∧
          (∀ q : ℝ, 0 ≤ q → Integrable (fun s : ℝ => |s| ^ q) Γ ∧ ∫ s, |s| ^ q ∂Γ ≤ Cmom q) ∧
          (∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM) ∧
          ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM →
          ∀ t : ℝ, |t| ≤ T →
            let π := positionLaw Φ χ E δ r t ψ
            let ρt := spreadComparison H x₀ l E δ ψ χ Y₀ (diffusionMatrixOf (vStarReal E) ρM aM) r t
            IsProbabilityMeasure ρt ∧
            Integrable (fun x : R3 => ‖x‖ ^ 4) π ∧ Integrable (fun x : R3 => ‖x‖ ^ 4) ρt ∧
            |filterMass Φ χ E δ ψ / 𝒵 - 1| + dBL π ρt + |∫ x, ‖x‖ ^ 4 ∂π - ∫ x, ‖x‖ ^ 4 ∂ρt| ≤
              (r : ℝ) ^ (-c))

end QD.Critical
