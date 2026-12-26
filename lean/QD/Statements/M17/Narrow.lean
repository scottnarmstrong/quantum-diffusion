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
# Proposition 21.4 (Narrow filters at two sites): the exact statement
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff Matrix

namespace QD.Narrow

/-- **Proposition 21.4**.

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
 ` and `β`", §21: "the exponents `ν₁,ν₂,σ,β` are those fixed there");
* "with high probability" (Definition 18.1): `QD.HoldsWHP` with the model `IsProbabilityMeasure P ∧ P.map c = μc ∧
  IsConditionalHamiltonian M P c H` ((H): the conditional law of `H` given `c`); the fixed data are quantified before it, so
  `M₀` depends on them and on the law, `C` also on `M`.
* `𝒟_M(E)`: **reading** `diffusionMatrixOf (v_*(E)) ρ_M a_M` for every pair with `IsCoeffLimit μc M p.B E a_M ρ_M` (the pair of
  Proposition 17.2, deterministic, so it can be quantified inside the high-probability assertion, which does not see `P`). That
  this is
  `IsDiffusionMatrix` (3.4) is a separate statement; existence of the pair is Proposition 17.2.

Clause map (paper clause; Lean form; difference and reason):

* "Fix a bulk interval `I`": `I = [a, b]`, `a₀ < a ≤ b < b₀`; "`C_supp > 0`, `k ≥ 1`"; "a finite list of real functions in
  `C^∞_c((-1,1))`": `L : List (ℝ → ℝ)`, each `ContDiff ℝ ∞`, `tsupport ⊆ (-1,1)`.
* "and at each scale `r` a deterministic list of at most `r^k` real smooth functions `f` on `ℝ³` with `‖f‖_∞ ≤ 1`,
  `supp f ⊂ {|u| ≤ 3J^σ}` and `‖f‖_{C^{12}} ≤ J^{12σ}`": `Lf : ℕ → ℕ → List (R3 → ℝ)`, quantified before `HoldsWHP`
  (deterministic). It is indexed by `M` and `r` because `J = J_j` (`IsLevelOf M p.B r j`) depends on `M`
  through `J₀ = exp(M^{0.9})`; the conditions are required at every `M, r` and level `j` of `r`: `length ≤ r^k`, `ContDiff ℝ ∞ f`,
  `|f| ≤ 1`, `tsupport f ⊆ closedBall 0 (3J^σ)`, `‖D^i f(u)‖ ≤ J^{12σ}` for `i ≤ 12` (the `C^{12}` norm as in
  `QD.IsTestFunctionWithin`). "add `f ≡ 1`": the tests are `(fun _ => 1) :: Lf M r`.
* "With high probability, simultaneously for `E ∈ I`, `J^{-σ} ≤ r²δ ≤ J^σ`, `|t| ≤ J^σ`, ordered pairs `(χ₁,χ₂)` from the
  list, the listed `f` and `|x|, |y| ≤ C_supp r`": inside the assertion, `∀ Φ` (Borel calculus; one exists), `∀ j` level of
  `r`, `J = lengthJ M p.B j`, `∀ E ∈ I`, `∀ δ` with `J^{-σ} ≤ r²δ ≤ J^σ`, `∀ t`, `|t| ≤ J^σ`, `∀ χ₁ χ₂ ∈ L`, `∀ f`,
  `∀ x y` with `Site.norm ≤ C_supp r`.
* The operator `F₁(H)e^{ir²tH}f_r e^{-ir²tH}F₂(H)`: `Φ(F₁) ∘ evol Φ (-(r²t)) ∘ siteMultiplier M (f_r) ∘ evol Φ (r²t) ∘ Φ(F₂)` with
  `F_i = filterFn χ_i E δ` (`F_i(λ) = χ_i((λ - E)/δ)`, §20) and `f_r(x) = f(x/r)` acting by multiplication; its block at
  `(x, y)` is `siteBlock M · x y`; `‖·‖` is the operator norm `matOpNorm` of the `M × M` block.
* "`[Im G^∞]_{xy}(E+i0)`": **Added conclusion** that the boundary blocks `G_{xy}(E+i0)`, `G_{yx}(E+i0)` exist
  (`IsBoundaryBlock`); the block is `(2i)⁻¹(G_{xy} - G_{yx}^*)` (`QD.imBoundaryMatrix`, Proposition 3.4).
* "`𝒟_M(E)`" in `u_f`: a pair of Proposition 17.2 at `E` exists (added) and every such pair is used:
  `D = diffusionMatrixOf (v_*(E)) ρ_M a_M`.
* "`δ/(2π²) ∫ conj(χ̂₁(ω)) χ̂₂(ω) u_f(ω) dω [Im G^∞]_{xy}(E+i0)`, `u_f(ω) = (N(0, 2|t - ω/(r²δ)|𝒟_M(E)) * f)(x/r)`":
  `χ̂ = fourierR χ` (§21.3), `u_f(ω) = heatFlow D f |t - ω/(r²δ)| (x/r)`; the integrand is integrable (the
  integral would be `0` otherwise).
* "`≤ δJ^{-150σ}`": the bound.

Lean name: `s` for the paper's `ω` (notation under `open scoped ContDiff`).

Not vacuous: the hypotheses are satisfiable (`Lf = fun _ _ => []` and `L = []` are allowed; then only `f ≡ 1` and no pairs, so the
assertion is about the existence of a calculus and of `𝒟_M`; nonempty lists are allowed as well).

Uses: Proposition 21.1 (Step 2: the auxiliary profile `f` of Proposition 20.2, characters cut off at `J^σ`, a frequency mesh with
`k = 32`), Proposition 22.2 (profiles `χ₀,…,χ_{l+1}` from `χ`, which lie in `C^∞_c((-1,1))`, and the partition `ζ_Q²`).

Words of the paper's proof: events of Proposition 18.2, Proposition 15.2 (confidence `1200B`), (18.21) with `l = 0`, Lemma 15.6;
Poisson approximation at `η = r^{-2}J^{-ν₁/2}`; the four sign pairs and Proposition 18.2; Lemma 21.2 at `u = x/r`; dropping
`e^{-2r²η|·|}`; replacing `𝒟_{M,J}` by `𝒟_M` by (17.6) and Lemma 21.3; the constant test by Lemma 15.6. -/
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
  ∀ L : List (ℝ → ℝ), (∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo (-1) 1) →
  ∀ Lf : ℕ → ℕ → List (R3 → ℝ),
    (∀ (M r j : ℕ), IsLevelOf M p.B r j →
      let J := lengthJ M p.B j
      ((Lf M r).length : ℝ) ≤ (r : ℝ) ^ k ∧
      ∀ f ∈ Lf M r, ContDiff ℝ ∞ f ∧ (∀ u, |f u| ≤ 1) ∧ tsupport f ⊆ Metric.closedBall 0 (3 * J ^ σ) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ (12 * σ)) →
  HoldsWHP
    (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H)
    (fun M r _ H =>
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ j : ℕ, IsLevelOf M p.B r j →
      let J := lengthJ M p.B j
      ∀ E ∈ Set.Icc a b,
        (∃ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM) ∧
        ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM →
        ∀ δ : ℝ, J ^ (-σ) ≤ (r : ℝ) ^ 2 * δ → (r : ℝ) ^ 2 * δ ≤ J ^ σ →
        ∀ t : ℝ, |t| ≤ J ^ σ →
        ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ f ∈ (fun _ => (1 : ℝ)) :: Lf M r,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          let T : Hil M →L[ℂ] Hil M := Φ (filterFn χ₁ E δ) ∘L evol Φ (-((r : ℝ) ^ 2 * t)) ∘L
            siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L evol Φ ((r : ℝ) ^ 2 * t) ∘L Φ (filterFn χ₂ E δ)
          let g : ℝ → ℂ := fun s =>
            star (fourierR (fun θ => (χ₁ θ : ℂ)) s) * fourierR (fun θ => (χ₂ θ : ℂ)) s *
              (heatFlow (diffusionMatrixOf (vStarReal E) ρM aM) f |t - s / ((r : ℝ) ^ 2 * δ)|
                ((r : ℝ)⁻¹ • Site.toE x) : ℂ)
          Integrable g ∧
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            matOpNorm (siteBlock M T x y -
                ((δ / (2 * Real.pi ^ 2) : ℝ) * ∫ s, g s) • ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤
              δ * J ^ (-(150 * σ)))

end QD.Narrow
