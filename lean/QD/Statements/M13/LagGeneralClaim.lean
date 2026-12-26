module

public import QD.Defs.M13.Level
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance
public import QD.Defs.Setting.Boundary
public import QD.Defs.M14.Shells
public import QD.Defs.Observables.Laws
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `LagGeneralClaim` (the boundary matrix `Y₀` exists on the lag event): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.LagGeneralClaim

/-- **Claim `LagGeneralClaim`**, §18, §18.5 and the proof of Corollary 19.5; used at the proof of Proposition 22.2
("the limit `Y₀` exists on the event of the lag").

The claim: on the event of the lag (Proposition 15.2 at the length `L = J_{j-j₀}` for the sources `|x| ≤ (C_supp + 1)r`), for every
energy of the bulk interval and every centre `|x₀| ≤ C_supp r`, the boundary values `G_{xy}(E+i0)` exist for all sites `x, y` of
the ball `𝖢⁺` of radius `l + 1` about `x₀`, so that `Y₀ = [Im G]_{𝖢⁺𝖢⁺}(E+i0)` of Definition 22.1 exists.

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
 ` and `β`", §22; `β` enters the lag);
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.

Clause map (paper clause; Lean form; difference and reason):

* Fixed data: `I = [a, b]` with `a₀ < a ≤ b < b₀`, `C_supp > 0`, `l : ℕ` (the radius of the preparations; `𝖢⁺` has radius
  `l + 1`, and its sites satisfy `|x| ≤ (C_supp + 1)r` for large `r`, proof of Proposition 22.2).
* "with high probability": `HoldsWHP`; inside, a calculus exists and for every calculus `Φ`, `∀ E ∈ I`, `∀ x₀` with
  `Site.norm x₀ ≤ C_supp r`: `∃ Y₀, IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀` (all boundary blocks on `𝖢⁺` exist and
  `Y₀` is built from them; unique).
* The paper uses the energies of `I' = I + [-δ_max, δ_max]` for Proposition 22.2 (p).wide; the users pass that interval as `I`.

Not vacuous: as for the propositions.

Uses: Proposition 22.2, Proposition 22.3 ("the limit `Y₀` exists on the event of the lag").

Words of the paper's proof: Proposition 15.2 at `L` for every source in the ball (uniform convergence of the blocks as `η ↓ 0`, as
in
the proof of Proposition 19.4). -/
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
  ∀ (Csupp : ℝ) (l : ℕ), 0 < Csupp →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
        ∃ Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀)

end QD.LagGeneralClaim
