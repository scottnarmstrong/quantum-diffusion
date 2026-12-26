module

public import QD.Defs.Model.Hamiltonian
public import QD.Defs.Model.Homogenized
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Defs.Calculus

/-!
# Theorems 2 and 3 (Theorem 2, Theorem 3) in one joint statement sharing `D_M`

Source: §1: conductances, (C1)–(C3), (H), (1.3), Theorem 2, local preparations, (1.5), (1.6), `d_BL`, Theorem 3. Quantifier
order: that of the paper, with Theorem 3's `∀ χ ∀ l ∃ M_0(law, I, χ, l)` written as one function `M₁ χ l` chosen after the law
and `I`
(equivalent).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral Matrix
open scoped ContDiff

namespace QD.RandomLocal

/-- **Theorems 2 and 3 (Theorem 2 and Theorem 3), jointly**.

Quantifier order: `∀` law `μc` of `c` with `c_*`, `R_dep` satisfying (C1)–(C3), `∀ I`, `∃ M₀ C` and `∃ M₁ : (χ, l) ↦ M₁ χ l`,
[`ā` exists] `∧ ∀ M ≥ M₀`, `∃ D_M` with the deterministic bounds, such that for every probability space carrying `(c, H)` with `law(c) = μc`
and (H): [a.s. Theorem 2] `∧ ∀ χ l, M ≥ M₁ χ l →` [a.s. Theorem 3 for all `C_supp, T, δ_·`].

Why one statement: Theorem 3 says "`D_M` is the matrix of Theorem 2"; the paper defines `D_M` by a construction
in Part II (3.4), not in the statements, so the two theorems are joined with `D_M` under one existential.

Clause map, Theorem 2:
* "Assume (C1)–(C3)" (§1.2): `IsAdmissibleLaw μc cstar R`: `μc` is a probability measure on conductance fields, `c_* ∈ (0,
  1/12]`, `R_dep = R ≥ 1` an integer, (C1) stationarity, (C2) finite range of dependence `R`, (C3) ellipticity with `c_*`.
  In (C2) "distance" is the Euclidean distance, as the paper fixes `|·|` at §1.
  Since `cstar, R` do not occur in the conclusion, `∀ cstar R, IsAdmissibleLaw μc cstar R → …` says "if `μc` satisfies
  (C1)–(C3) for some `c_*`, `R_dep`", and the constants depend only on `μc` and `I` (as the paper says).
* "and (H)": for every probability space `(Ω, P)` (`Ω : Type`), random field `c` and random matrix `H` with
  `P.map c = μc` and `IsConditionalHamiltonian M P c H` (conditionally on `c`, `H` has the law (H) with variances `S_xy/M`).
* "let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2`.
* "There are `M_0, C < ∞`, depending only on the law of `c` and on `I`": `∃ M₀ C` after `μc` and `I`.
* "for every `M ≥ M_0`, there is a deterministic Hölder continuous function `D_M` from `I` to the symmetric `3×3` matrices":
  `∀ M : ℕ, M₀ ≤ M → ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ` with `(D E).IsSymm` on `I` and `IsHolderMatOn D I` (operator
  norm); chosen before the probability space, hence deterministic.
* (1.4) "`C⁻¹ Id_3 ⪯ D_M(E) ⪯ C Id_3`": `IsLoewnerBetween C⁻¹ C (D E)` on `I`. "`‖D_M(E) - √(4-E²) ā‖ ≤ C M^{-1/3}`":
  `∀ A, IsHomogenizedMatrix μc A → ∀ E ∈ I, matOpNorm (D E - √(4-E²) • A) ≤ C * M^{-1/3}`. Difference: `ā` is characterized by
  (1.3) (`ξᵗ ā ξ` = the infimum), so the bound is stated for every symmetric matrix with that quadratic form (uniqueness is
  elementary), and the conclusion contains the conjunct `∃ A, IsHomogenizedMatrix μc A` (existence of `ā`, which the paper
  takes for granted), so that the bound is not vacuous; it is placed before `∀ M`, since `ā` depends
  on the law only. Its existence is also a separate statement.
* "almost surely `H` is essentially self-adjoint on the finitely supported vectors and its closure satisfies (i)–(iii) of
  Theorem 1, with `d_M(λ) Id_3` replaced by `D_M(λ)` in (ii) and `6 d_M(λ)` by `2 Tr D_M(λ)` in (iii)" (Theorem 2): as in
  `QD.Main.Stmt` (see its clause map: Borel calculus `Φ` of the closure, spectral measures by `IsSpectralMeasureOfCalculus`,
  the rank form of multiplicity in (i), `F : ℝ → ℂ` in (iii), the finiteness conjunct of the conclusion in (iii)), with
  `gaussianMixture μ I D` in (ii) and `∫_I 2 Tr D dμ_φ` in (iii).
* Added conclusions under `∀ᵐ w`: every column of `H w` is finitely supported
  (`∀ b, (Function.support fun a => H w a b).Finite`, so `hamOp (H w)` is the matrix `H w` on `finSupp M`),
  and a Borel calculus of the closure exists (`∃ Φ, IsBorelCalculus (hamOp (H w)).closure Φ`). Conclusions, not hypotheses.

Clause map, Theorem 3:
* "Fix … a nonzero real `χ ∈ C^∞_c((-1,1))` and `l ∈ ℕ_0`. There is `M_0 < ∞`, depending only on the law of `c` and on `I`,
  `χ` and `l`": `∃ M₁ : (ℝ → ℝ) → ℕ → ℝ` after `μc` and `I` (so it depends on them and on its arguments `χ, l` only),
  then `∀ χ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-1) 1 → χ ≠ 0 → ∀ l : ℕ, M₁ χ l ≤ M → …`. The theorem's threshold is
  `max M₀ (M₁ χ l)`: the joint statement sits inside `∀ M ≥ M₀`, where `D_M` exists.
* "for every `M ≥ M_0`, almost surely the following holds for all `C_supp, T ∈ [0,∞)` and every family of widths `δ_r > 0` with
  `δ_r → 0` and `r²δ_r → ∞` as `r → ∞`": `∀ᵐ w ∂P, ∀ Φ (Borel calculus of the closure), ∀ Csupp T ≥ 0, ∀ δ : ℝ → ℝ`
  with `0 < δ r` for `r > 0`, `Tendsto δ atTop (𝓝 0)`, `Tendsto (r ↦ r² δ r) atTop atTop`. The block also concludes, under
  its own `∀ᵐ w`, that every column of `H w` is finitely supported and that a Borel calculus `Φ` of the closure exists, so the clauses for every such `Φ` are not vacuous.
* "Define `φ_t, Z_H, π_t` by (1.5) and (1.6) with `δ = δ_r`": `filteredState Φ χ E (δ r) r t ψ`,
  `filterMass Φ χ E (δ r) ψ`, `positionLaw Φ χ E (δ r) r t ψ`.
* "Then, for all large `r`, we have `Z_H > 0` for all `E ∈ I`, all `|x_0| ≤ C_supp r` and all local preparations `ψ` of radius
  `l` about `x_0`": `∀ᶠ r in atTop, ∀ E ∈ I, ∀ x₀, Site.norm x₀ ≤ Csupp * r → ∀ ψ, IsLocalPreparation M l x₀ ψ →
  0 < filterMass … ∧ …`. Difference: the conclusion has the added conjunct `∀ t, |t| ≤ T → HasFiniteSqDisplacement M φ_t x₀`
  (the second moments in (1.7) are finite; a conclusion, never a hypothesis), because the matrix of second moments is a `tsum` with junk value `0`; the paper's second
  limit presupposes these sums are finite.
* (1.7), "`lim_{r→∞} sup_{E, x_0, ψ, |t| ≤ T} d_BL(π_t, N(x_0/r, 2|t| D_M(E))) = 0`" and the same for
  "`‖(1/(r² Z_H)) ∑_x (x - x_0)(x - x_0)ᵗ ‖P_x φ_t‖² - 2|t| D_M(E)‖`" (Theorem 3): `∀ ε > 0, ∀ᶠ r in atTop, ∀ E ∈ I, ∀ x₀` with
  `|x₀| ≤ C_supp r`, `∀ ψ` local preparation, `∀ t, |t| ≤ T →` both quantities are `≤ ε`. This is the limit of the supremum
  being `0`, written without a real supremum (whose junk value could matter for unbounded sets); the suprema "are over the
  same `E, x_0, ψ`".
-/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ M₀ C : ℝ, ∃ M₁ : (ℝ → ℝ) → ℕ → ℝ,
  (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A) ∧
  ∀ M : ℕ, M₀ ≤ M →
  ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ E ∈ Set.Icc a b, (D E).IsSymm) ∧ IsHolderMatOn D (Set.Icc a b) ∧
    (∀ E ∈ Set.Icc a b, IsLoewnerBetween C⁻¹ C (D E)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → ∀ E ∈ Set.Icc a b,
      matOpNorm (D E - Real.sqrt (4 - E ^ 2) • A) ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
      P.map c = μc → IsConditionalHamiltonian M P c H →
      -- Theorem 2
      (∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        IsEssentiallySelfAdjoint (hamOp (H w)) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          -- clause (i)
          ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure) ∧
            IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
          -- clause (ii)
          (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D)) ∧
          -- clause (iii)
          (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ s in Set.Icc a b, 2 * (D s).trace ∂μ)))) ∧
      -- Theorem 3
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
      ∀ l : ℕ, M₁ χ l ≤ M →
      ∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
        ∀ Csupp T : ℝ, 0 ≤ Csupp → 0 ≤ T →
        ∀ δ : ℝ → ℝ, (∀ r : ℝ, 0 < r → 0 < δ r) → Tendsto δ atTop (𝓝 0) →
          Tendsto (fun r : ℝ => r ^ 2 * δ r) atTop atTop →
          (∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
            ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
              0 < filterMass Φ χ E (δ r) ψ ∧
              ∀ t : ℝ, |t| ≤ T → HasFiniteSqDisplacement M (filteredState Φ χ E (δ r) r t ψ) x₀) ∧
          (∀ ε > 0, ∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
            ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ → ∀ t : ℝ, |t| ≤ T →
              dBL (positionLaw Φ χ E (δ r) r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ ε ∧
              matOpNorm ((r ^ 2 * filterMass Φ χ E (δ r) ψ)⁻¹ •
                  secondMomentMatrix M (filteredState Φ χ E (δ r) r t ψ) x₀ - (2 * |t|) • D E) ≤ ε)

end QD.RandomLocal
