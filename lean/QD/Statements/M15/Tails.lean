module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Model.Conductance
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 20.1 (Time increments and spatial tails): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.Tails

/-- **Proposition 20.1** (fixed data §20; proof Proposition 20.1).

Quantifier order: the law; the fixed data; `∀ ν_t ε m N D`; `∃ M₀`, `∀ M ≥ M₀`, `∃ C` (`C(D,M)`,
which is also the threshold for "each sufficiently large real `r`"), `∀` probability space carrying the model, `∀ r ≥ C`.

Clause map (paper clause; Lean form; difference and reason):

* "Assume (C1)–(C3) and (H)": `IsAdmissibleLaw μc cstar Rdep`; the model: `IsProbabilityMeasure P`, `P.map c = μc`,
  `IsConditionalHamiltonian M P c H`. No structural parameter of Theorem 3.3 enters the statement.
* Fixed data: "`0 ≤ T, C₀ < ∞`, a positive margin and a finite list of smooth profiles supported in a fixed bounded
  interval": `0 ≤ T`, `0 ≤ C₀`, `0 < margin`, `Lb : ℝ`, `L : List (ℝ → ℝ)` with `ContDiff ℝ ∞ χ`, `tsupport χ ⊆ [-Lb, Lb]` (real
  profiles: the users' profiles are real). "A center `E` and a width `δ` are admissible for a profile `χ` if `E + δ supp χ`,
  enlarged by the margin, lies in `(-2,2)`; for a pair, on both profiles": `IsAdmissibleCenter margin χ_i E δ`, `i = 1, 2`.
* "Fix `0 < ν_t < 1`, `ε > 0`, `m ≥ 0`, `N < ∞` and `D > 0`": real `νt, ε, m, N, D` with these constraints.
* "There is `M₀` such that for every fixed `M ≥ M₀` and each sufficiently large real `r`, outside an event of probability at most
  `C(D,M) r^{-D}`": `∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ C, ∀ (Ω, P, c, H)` carrying the model, `∀ r : ℝ, C ≤ r →
  P {w | ¬ assertion} ≤ C r^{-D}` (outer measure of the failure set, as in `QD.HoldsWHP`).
* "simultaneously for all pairs in the list, admissible `E, δ` with `r^{-2} ≤ δ ≤ 1`, sites `|x₀|, |y₀| ≤ C₀ r`, times `|t|, |t'| ≤ T`
  with `|t - t'| ≤ r^{-ν_t}`, and `|q| ≤ r^{ν_t/20}`": inside the assertion, for every Borel calculus `Φ` of the closure (one exists),
  `∀ χ₁ χ₂ ∈ L`, `∀ E δ` admissible for both with `r^{-2} ≤ δ ≤ 1`, `∀ x₀ y₀` with `Site.norm ≤ C₀ r`.
* "`‖(Υ_q(t') - Υ_q(t))_{x₀y₀}‖ ≤ r^{-ν_t/3}`": for `t, t', q` as above, `matOpNorm (siteBlock M (Υ_q(t') - Υ_q(t)) x₀ y₀) ≤
  r^{-νt/3}`, `Υ = upsilonOp Φ χ₁ χ₂ E δ r`.
* (20.2) "for each `F ∈ {F₁, F₂}`, `∑_{|x-x₀| > r^{1+ε}} (1 + |x-x₀|/r)^m ‖(e^{-ir²tH}F(H))_{xx₀}‖²_HS ≤ δ r^{-N}`": for
  `χ ∈ {χ₁, χ₂}` and `|t| ≤ T` (the tail involves only `t`), the summand (`0` for `|x - x₀| ≤ r^{1+ε}`) is summable over `x`
  (against the junk value of `tsum`) and the sum is `≤ δ r^{-N}`. `‖·‖_HS` is `hsNorm` (not divided by `M`, §20).

Not vacuous: the hypotheses are satisfiable (`QD.ModelExamples` laws; `L = []`); the assertion is about an event.

Uses: Proposition 21.1 (`D = 3`, margin `dist(I_F, ±2)/2`, time `T + 2`, `ν_t = β/4`, `ε = β`, `m = 0`, `N = 10`; the
increments for `|ω| ≤ r^{β/4}`), Lemma 22.6 (§22.2, `C₀ = C_supp + 1`, `D = 3`, `ν_t = 1/2`, `N₀ = N + 4l + 2`).

Words of the paper's proof: Lemma 20.3, Lemma 20.4 and Lemma 20.5; Chebyshev/Markov at a fixed
large order and a union bound over meshes of polynomial size. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ T C₀ margin Lb : ℝ, 0 ≤ T → 0 ≤ C₀ → 0 < margin →
  ∀ L : List (ℝ → ℝ), (∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-Lb) Lb) →
  ∀ νt ε m N D : ℝ, 0 < νt → νt < 1 → 0 < ε → 0 ≤ m → 0 < D →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
    IsProbabilityMeasure P → P.map c = μc → IsConditionalHamiltonian M P c H →
  ∀ r : ℝ, C ≤ r →
    P {w | ¬ ((∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ →
      ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ₁ E δ → IsAdmissibleCenter margin χ₂ E δ →
        r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 →
      ∀ x₀ y₀ : Site, Site.norm x₀ ≤ C₀ * r → Site.norm y₀ ≤ C₀ * r →
        (∀ t t' : ℝ, |t| ≤ T → |t'| ≤ T → |t - t'| ≤ r ^ (-νt) → ∀ q : R3, ‖q‖ ≤ r ^ (νt / 20) →
          matOpNorm (siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t' - upsilonOp Φ χ₁ χ₂ E δ r q t) x₀ y₀) ≤
            r ^ (-(νt / 3))) ∧
        ∀ t : ℝ, |t| ≤ T → ∀ χ ∈ [χ₁, χ₂],
          let a : Site → ℝ := fun x =>
            if r ^ (1 + ε) < Site.norm (x - x₀) then
              (1 + Site.norm (x - x₀) / r) ^ m *
                hsNorm (siteBlock M (evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ E δ)) x x₀) ^ 2
            else 0
          Summable a ∧ ∑' x, a x ≤ δ * r ^ (-N))} ≤
      ENNReal.ofReal (C * r ^ (-D))

end QD.Tails
