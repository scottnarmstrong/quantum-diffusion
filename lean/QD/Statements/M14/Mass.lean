module

public import QD.Defs.M14.Shells
public import QD.Defs.M13.Level
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance
public import QD.Defs.Setting.Boundary
public import QD.Defs.Observables.Position

/-!
# Corollary 19.5 (Retained mass at all widths): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.Mass

/-- **Corollary 19.5**.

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
 ` and `β`", §22; `β` enters the exponent of Corollary 19.5);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.

Clause map (paper clause; Lean form; difference and reason):

* "Fix a bulk interval `I`, a real `χ ∈ C_c((-1,1))` not identically zero, `l ∈ ℕ₀`, `C_supp > 0` and `0 < δ_max ≤ 1` with
  `I + [-δ_max, δ_max] ⊂ (-2,2)`": `I = [a, b]`; `χ` continuous, `tsupport χ ⊆ (-1,1)`, `χ ≠ 0`; `l : ℕ`; `0 < C_supp`;
  `0 < δmax ≤ 1`; the bulk interval `I' = I + [-δmax, δmax]` of the proof and the larger `I''` lie in `I₀` (§18):
  `a₀ < a - δmax`, `b + δmax < b₀` (this implies the paper's condition).
* "With high probability, simultaneously for `|x₀| ≤ C_supp r`, the operator `H` satisfies the shell bounds of radius `l` about
  `x₀` on `I + [-δ_max, δ_max]`, with `Y(λ) = [Im G]_{𝖢⁺𝖢⁺}(λ+i0)` and a constant `K` with `K^{3(l+2)³} ≤ r^{β/10⁷}`": inside the
  assertion, `IsShellSetting H` (Definition 19.2 is stated in the setting of Definition 19.1), a calculus exists, and for every
  calculus `Φ` there is one `K ≥ 1` with `K^{3(l+2)³} ≤ r^{β/10⁷}` (one constant for all centres, as in the proof `K = L^{1/50}`)
  such that for all `x₀` with `Site.norm x₀ ≤ C_supp r` some `Y` satisfies `ShellBoundsWith H Φ x₀ l K I' Y` and
  `IsImBoundaryMatrix Φ λ (shellBall x₀ (l+1)) (Y λ)` on `I'`.
* "In particular, for `E ∈ I`, `0 < δ ≤ δ_max` and unit vectors `ψ` on the ball of radius `l` about `x₀`,
  `r^{β/10⁶} ‖χ((H-E)/δ)ψ‖² ≥ max{δ^{2l+1}, δ ∑_{k=0}^{l+1} ‖w_k‖²}`": for those `x₀`, `IsLocalPreparation M l x₀ ψ`,
  `filterMass Φ χ E δ ψ`, `w_k = shellCoeff H x₀ l E δ ψ k` (`A(E)` invertible by (i)), `‖·‖ = vecNorm2`.

Not vacuous: the hypotheses are satisfiable; the assertion is about an event.

Uses: Lemma 22.6 (`Z_H ≥ r^{-β/10⁶}δ^{2l+1}`), Proposition 22.2/Proposition 22.3 (proof of Proposition 22.2: the shell bounds on
`I'`,
`A(E)` invertible, (∗)).

Words of the paper's proof: Proposition 19.4 at `L = J_{j-j₀}` with confidence `D1lag = 1200B^{j₀+1}` for each centre, a union
bound, (18.20) for `K^{3(l+2)³} ≤ r^{β/10⁹}`, and Proposition 19.3 (b). -/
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
  ∀ χ : ℝ → ℝ, Continuous χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∀ (l : ℕ) (Csupp : ℝ), 0 < Csupp →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      IsShellSetting H ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∃ K : ℝ, 1 ≤ K ∧ K ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ (r : ℝ) ^ (β / 10 ^ 7) ∧
      ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
        (∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          ShellBoundsWith H Φ x₀ l K (Set.Icc (a - δmax) (b + δmax)) Y ∧
          ∀ s ∈ Set.Icc (a - δmax) (b + δmax), IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s)) ∧
        ∀ E ∈ Set.Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ δmax → ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
          max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤
            (r : ℝ) ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)

end QD.Mass
