module

public import QD.Defs.M17.Filters
public import QD.Defs.M15.Upsilon
public import QD.Defs.M13.Level
public import QD.Defs.M13.Solution
public import QD.Defs.M12.Coefficients
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Conductance
public import QD.Defs.M11.Response
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 21.1 (Wide filters at two sites): the exact statement
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff Matrix

namespace QD.Blocks

/-- **Proposition 21.1** (proof Proposition 21.4).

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
 ` and `β`", §21: "the exponents `ν₁,ν₂,σ,β` are those fixed there");
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.
* `𝒟_M(E)`: **reading** `diffusionMatrixOf (v_*(E)) ρ_M a_M` for every pair with `IsCoeffLimit μc M p.B E a_M ρ_M` (the pair of
  Proposition 17.2, deterministic, so it can be quantified inside the high-probability assertion, which does not see `P`). That this is
  `IsDiffusionMatrix` (3.4) is a separate statement; existence of the pair is Proposition 17.2.

Clause map (paper clause; Lean form; difference and reason):

* "Fix `T, C_supp > 0`, a compact interval `I⁰ ⊂ (-2,2)`": `0 < T`, `0 < Csupp`, `I⁰ = [a, b]` with `a₀ < a ≤ b < b₀` (it and
  the larger intervals `I_F` of the proof lie in `I₀`, §21, §18); "and a finite list of real functions in
  `C^∞_c(ℝ)`": `L : List (ℝ → ℝ)`, each `ContDiff ℝ ∞` with `HasCompactSupport`.
* "A center and a width `(E, δ)` are admissible for a pair from the list if `r^{-2+β} ≤ δ ≤ 1` and
  `E + δ(supp χ₁ ∪ supp χ₂) ⊂ I⁰`": `IsBlocksAdmissible (Icc a b) β r χ₁ χ₂ E δ`.
* "With high probability, simultaneously for ordered pairs from the list, admissible `(E,δ)`, `|t| ≤ T`, `|q| ≤ r^{β/80}` and
  `|x|, |y| ≤ C_supp r`": inside the assertion, `∀ Φ` (Borel calculus; one exists), `∀ χ₁ χ₂ ∈ L`, `∀ E δ` admissible, `∀ t`,
  `|t| ≤ T`, `∀ q : R3`, `‖q‖ ≤ r^{β/80}`, `∀ x y`, `Site.norm ≤ C_supp r`.
* (21.1) "`‖δ Υ_q(t)_{xy} - (e^{iq·x/r}/π) ∫ F₁(λ)F₂(λ) e^{-|t| q·𝒟_M(λ)q} [Im G^∞]_{xy}(λ+i0) dλ‖ ≤ δ r^{-β/16}`":
  `Υ_q(t) = upsilonOp Φ χ₁ χ₂ E δ r q t` ((20.1), `δ > 0` holds by admissibility), its block `siteBlock M · x y`, the operator
  norm `matOpNorm`; `F_i(λ) = χ_i((λ-E)/δ)`. The integrand needs, for `λ` in the integration range `supp F₁ ∩ supp F₂ ⊂ I⁰`
  (§21.1), the boundary blocks and `𝒟_M(λ)`: **Added conclusions** that for `λ ∈ I⁰` the pair of Proposition 17.2 exists and the
  boundary blocks `G_{xy}(λ+i0)` exist for `|x|, |y| ≤ C_supp r`; then for every `DM` equal to `𝒟_M` on `I⁰` and every `Gb`
  equal to the boundary blocks on `I⁰` at these sites, the integrand `F₁F₂ e^{-|t|q·DM q} (2i)⁻¹(Gb_{xy} - Gb_{yx}^*)` is
  integrable entrywise (the matrix integral is the matrix of the entry integrals) and the bound holds. (`DM`, `Gb` are arbitrary off `I⁰`, where `F₁F₂ = 0`.)
  `q·𝒟q` is `quadForm D q`.

Not vacuous: the hypotheses are satisfiable (`L = []` allowed; nonempty lists as well); the assertion is about an event.

Uses: Proposition 3.7 (§3, proof of Proposition 21.1: `δ = 1`, `E = 0`, `T = C_supp = 1`, `I⁰ ⊃ supp F`, the list `{F}`, `b = β/80`,
`c = β/16`), Proposition 22.3 (proof of Proposition 22.2, Step 4: `C_supp + 1`, time `T + 1`, `I⁰ = I'`, the profiles `χ_k`).

Words of the paper's proof: average Proposition 21.4 over the center of an auxiliary filter of width `δ' = r^{-2+β/2}`; (21.5)
by Proposition 15.3 (Markov); Proposition 20.1 for the cutoff; (21.6) by Proposition 21.4 on a frequency mesh; Proposition 20.2 (21.7);
replacing `U` by `W`; Lemma 15.6. -/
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
  ∀ T Csupp : ℝ, 0 < T → 0 < Csupp →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ L : List (ℝ → ℝ), (∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ) →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      (∀ s ∈ Set.Icc a b, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B s aM ρM) ∧
      (∀ s ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        ∃ B : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ s x y B) ∧
      ∀ DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ s ∈ Set.Icc a b, ∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ),
          IsCoeffLimit μc M p.B s aM ρM ∧ DM s = diffusionMatrixOf (vStarReal s) ρM aM) →
      ∀ Gb : ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ,
        (∀ s ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          IsBoundaryBlock Φ s x y (Gb s x y)) →
      ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ E δ : ℝ, IsBlocksAdmissible (Set.Icc a b) β r χ₁ χ₂ E δ →
      ∀ t : ℝ, |t| ≤ T → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ (β / 80) →
      ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        let g : ℝ → Matrix (Fin M) (Fin M) ℂ := fun s =>
          ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm (DM s) q)) : ℝ) : ℂ) •
            ((2 * I)⁻¹ • (Gb s x y - (Gb s y x)ᴴ))
        (∀ o o' : Fin M, Integrable fun s => g s o o') ∧
        matOpNorm ((δ : ℂ) • siteBlock M (upsilonOp Φ χ₁ χ₂ E δ r q t) x y -
            (cexp (I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
              Matrix.of fun o o' => ∫ s, g s o o') ≤
          δ * (r : ℝ) ^ (-(β / 16)))

end QD.Blocks
