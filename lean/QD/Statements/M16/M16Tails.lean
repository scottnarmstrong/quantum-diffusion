module

public import QD.Defs.M13.Level
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Defs.Calculus
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance

/-!
# Lemma 22.6 (Tails of the position law): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.M16Tails

/-- **Lemma 22.6** (proof §22.2).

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

Clause map (paper clause; Lean form; difference and reason):

* "Fix the data of Proposition 22.2 or Proposition 22.3": `I = [a, b]`, `χ`, `l`, `C_supp > 0`, `T ≥ 0` and `δ_max` as in
  Proposition 22.3
  (`0 < δmax ≤ 1`, `I + [-δmax, δmax]` inside `I₀`). **Reading:** the widths "of the proposition" are `[r^{-2}, r^{-2+β}]` for
  Proposition 22.2 and `[r^{-2+β}, δ_max]` for Proposition 22.3; the statement takes all `δ ∈ [r^{-2}, δmax]`, which contains both
  (for
  Proposition 22.2 the proof, §22.2, uses `δ_max = min{1, dist(I, ±2)/2}`, and `r^{-2+β} ≤ δ_max` for large `r`, which the
  threshold
  `C` of `HoldsWHP` absorbs). The proof treats all `δ ≥ r^{-2}` at once (proof of Lemma 22.6).
* "`ε > 0`, `N > 0` and `m ≥ 0`": quantified before `HoldsWHP` (fixed data of the assertion; `m` real).
* "With high probability, simultaneously for the centers, preparations, energies, widths and times of the proposition": inside the
  assertion, `∀ Φ` (Borel calculus; one exists), `∀ E ∈ I`, `∀ x₀` with `|x₀| ≤ C_supp r`, `∀ ψ` local preparation of radius `l`
  about `x₀`, `∀ δ ∈ [r^{-2}, δmax]`, `∀ |t| ≤ T`.
* "`Z_H ≥ r^{-β/10⁵} δ^{2l+1}`": `r^{-β/10⁵} δ^{2l+1} ≤ filterMass Φ χ E δ ψ`.
* (22.4) "`∫_{|x|>2r^ε} (1+|x|)^m π_t(dx) ≤ r^{-N}`": `(1 + ‖x‖)^m` integrable on `{2r^ε < ‖x‖}` for `π_t` (against
  the junk value `0`) and the set integral `≤ r^{-N}`.

Not vacuous: as for Proposition 22.2.

Uses: Proposition 22.2 and Proposition 22.3 (common proof, Step 1, proof of Proposition 22.2: `N = 1`, `m = 4`, `ε = c₁/5`; the
mass bound for `δ/Z_H`).

Words of the paper's proof: (20.2) of Proposition 20.1 for `{χ}` with `C₀ = C_supp + 1`, `D = 3`, `ν_t = 1/2`, `N₀ = N + 4l + 2`;
Cauchy–Schwarz over the sites of the ball; Corollary 19.5 gives `Z_H ≥ r^{-β/10⁶} δ^{2l+1}`. -/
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
  ∀ ε N m : ℝ, 0 < ε → 0 < N → 0 ≤ m →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      ∀ δ : ℝ, (r : ℝ) ^ (-2 : ℝ) ≤ δ → δ ≤ δmax →
        (r : ℝ) ^ (-(β / 10 ^ 5)) * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ ∧
        ∀ t : ℝ, |t| ≤ T →
          IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ m) {x | 2 * (r : ℝ) ^ ε < ‖x‖} (positionLaw Φ χ E δ r t ψ) ∧
          ∫ x in {x : R3 | 2 * (r : ℝ) ^ ε < ‖x‖}, (1 + ‖x‖) ^ m ∂positionLaw Φ χ E δ r t ψ ≤ (r : ℝ) ^ (-N))

end QD.M16Tails
