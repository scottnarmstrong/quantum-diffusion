module

public import QD.Defs.M16.Spread
public import QD.Defs.M13.Level
public import QD.Defs.M12.Coefficients
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance

/-!
# Proposition 22.2 (Proposition 22.3, Wide widths): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.Wide

/-- **Proposition 22.2 (Proposition 22.3)** (Definition 22.1; common proof with Proposition 22.2
 ).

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
  and `β` fixed with (18.19)", §22);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.
* `𝒟_M(E)`: **reading** `diffusionMatrixOf (v_*(E)) ρ_M a_M` for every pair with `IsCoeffLimit μc M p.B E a_M ρ_M` (the pair of
  Proposition 17.2, deterministic, so it can be quantified inside the high-probability assertion, which does not see `P`). That
  this is
  `IsDiffusionMatrix` (3.4) is a separate statement; existence of the pair is Proposition 17.2.

Clause map (paper clause; Lean form; difference and reason):

* "Fix `I, χ, l, C_supp, T` as in Proposition 22.2": as there (`I = [a, b]`, `χ` real nonzero in `C^∞_c((-1,1))`, `l : ℕ`,
  `C_supp > 0`, `T ≥ 0`); "and `0 < δ_max ≤ 1` with `I + [-δ_max, δ_max] ⊂ (-2,2)`": `0 < δmax ≤ 1` and, by the standing
  assumption that the bulk intervals of the proof lie in `I₀` (§18; the proof uses a bulk interval containing
  `I' = I + [-δ_max, δ_max]` in its interior, proof of Proposition 22.2), `a₀ < a - δmax`, `b + δmax < b₀`; this implies the
  paper's condition.
* "There is `c > 0` such that, with high probability, simultaneously for `E ∈ I`, `|x₀| ≤ C_supp r`, local preparations `ψ` of
  radius `l` about `x₀`, `r^{-2+β} ≤ δ ≤ δ_max` and `|t| ≤ T`": as in Proposition 22.2, with `δ ∈ [r^{-2+β}, δmax]`.
* "`Z_H ≥ r^{-1}δ^{2l+1}`": `r⁻¹ δ^{2l+1} ≤ filterMass Φ χ E δ ψ`.
* "`d_BL(π_t, Π_t) + |∫|x|⁴ d(π_t - Π_t)| ≤ r^{-c}`": `Π_t = mixtureComparison Φ μ χ E δ ψ x₀ DM r t` (Definition 22.1) for the
  spectral
  measure `μ = μ_ψ` (`IsSpectralMeasureOfCalculus Φ ψ μ`) and every `DM` equal to `𝒟_M` on `E + δ[-1,1]` (`DM λ =
  diffusionMatrixOf (v_*(λ)) ρ_M a_M` with `IsCoeffLimit μc M p.B λ a_M ρ_M` for `λ ∈ [E - δ, E +
  δ]`; Definition 22.1 "assume that
  `𝒟_M` is defined on `E + δ[-1,1]`" is a additional conclusion: `∀ λ` there, a pair exists). **Added conclusions:** `Π_t` is a
  probability measure (the kernel and `Z_H > 0` make it one; asserted against junk values of `Measure.bind`), and `|x|⁴` is
  integrable against `π_t` and `Π_t`.

Lean name: `mix` for `Π_t` (`Π` is a token).

Not vacuous: as for Proposition 22.2 (satisfiable hypotheses; the assertion is about an event).

Uses: Proposition 3.8 (with `δ_max = δ₀`, `C_supp = T = 1`: `Z_H > 0`, `d_BL(π_t,Π_t) ≤ r^{-c}`, the fourth moment of
`π_t` bounded through that of `Π_t`; the same `β` as Proposition 22.2, the rate independent of `M`).

Words of the paper's proof: events of Corollary 19.5, Lemma 22.6 (`N = 1`, `m = 4`), the lag, Proposition 21.1 (`I⁰ = I'`, time
`T + 1`) and
Lemma 15.6; Proposition 19.3 (a) expands `φ_t` in the shell coefficients; characteristic functions by Proposition 21.1 and the
shell measure
identity; Lemma 22.5 at `R = r^b`, `b = β/200`; the fourth moment through a cutoff at `2r^ε`. -/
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
  ∀ a b δmax : ℝ, a ≤ b → 0 < δmax → δmax ≤ 1 → a₀ < a - δmax → b + δmax < b₀ →
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∀ (l : ℕ) (Csupp T : ℝ), 0 < Csupp → 0 ≤ T →
  ∃ c : ℝ, 0 < c ∧
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      ∀ δ : ℝ, (r : ℝ) ^ (-2 + β) ≤ δ → δ ≤ δmax →
        (r : ℝ)⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧
        (∀ s ∈ Set.Icc (E - δ) (E + δ), ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B s aM ρM) ∧
        ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
        ∀ DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ s ∈ Set.Icc (E - δ) (E + δ), ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
            IsCoeffLimit μc M p.B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM) →
        ∀ t : ℝ, |t| ≤ T →
          let π := positionLaw Φ χ E δ r t ψ
          let mix := mixtureComparison Φ μ χ E δ ψ x₀ DM r t
          IsProbabilityMeasure mix ∧
          Integrable (fun x : R3 => ‖x‖ ^ 4) π ∧ Integrable (fun x : R3 => ‖x‖ ^ 4) mix ∧
          dBL π mix + |∫ x, ‖x‖ ^ 4 ∂π - ∫ x, ‖x‖ ^ 4 ∂mix| ≤ (r : ℝ) ^ (-c))

end QD.Wide
