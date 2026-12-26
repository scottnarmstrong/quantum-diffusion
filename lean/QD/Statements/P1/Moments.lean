module

public import QD.Defs.Setting.Boundary
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 1.1 (Moments of the resolvent): the exact statement

 .
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral

namespace QD.Moments

/-- **Proposition 1.1**.

Notation (§1.2): `G(z) = (H - z)⁻¹`, read through a Borel calculus `Φ w` of the closure of `H w`
(`QD.latticeResolventBlock (Φ w) z x x = G_{xx}(z)`, an `M × M` matrix); `msc(E+i0) = QD.mscBoundary E`; `‖·‖` is the operator
norm (`QD.matOpNorm` ); `Im A = QD.matImPart A`.

Clause map (paper clause; Lean form; difference and reason):
* "Assume (C1)–(C3) and (H)": `IsAdmissibleLaw μc cstar R`; every probability space `(Ω, P)` carrying `(c, H)` with
  `P.map c = μc` and `IsConditionalHamiltonian M P c H` (as in `QD.RandomLocal.Stmt`).
* "let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2`.
* Constants and order: `M_0(c_*, I, m)` and `C(c_*, I, m)` depend only on `c_*, I, m`;
  `C(c_*, I)` of the second bound depends only on `c_*, I`. Lean: `∀ cstar ∈ (0, 1/12], ∀ I, ∃ C₂, ∀ m ≥ 1, ∃ M₀ C₁, ∀ M ≥ M₀`,
  and only then the law `μc` (with this `c_*` and any `R_dep`) and the probability space. So `C₂` is independent of `m`, the
  property that the source check records as shown only in Step 3 of the proof of Proposition 15.3. `m` is real
  (`m ≥ 1`; the paper does not restrict it to integers, and the real reading is stronger).
* Presupposed and added as conclusions (as in `QD.Main.Stmt`): almost surely every column of `H w` is finitely supported and a
  Borel calculus of the closure exists (so `G` exists and the clauses for every `Φ` are not vacuous).
* "almost surely the limits `G_{xx}(E+i0) := lim_{η↓0} G_{xx}(E+iη)` exist for all `E ∈ I` and `x ∈ ℤ³`" (Lemma 15.5): for every
  family `Φ` of calculi (a.s.), `∀ᵐ w, ∀ x, ∀ E ∈ I, ∃ B, IsBoundaryBlock (Φ w) E x x B`.
* The expectations read `G_{xx}(E+i0)` at `η = 0`: for every family `G0 : Ω → Site → ℝ → Matrix` of boundary values (a.s.
  `IsBoundaryBlock (Φ w) E x x (G0 w x E)` for `x ∈ ℤ³`, `E ∈ I`; unique a.s.), `𝒢 w x E η` is `G0 w x E` at `η = 0` and
  `G_{xx}(E+iη)` for `η > 0`.
* First bound: "`𝔼[sup_{E ∈ I, 0 ≤ η ≤ exp(-12M^{0.9})} (‖G_{xx}(E+iη)‖ + ‖(Im G_{xx}(E+iη))⁻¹‖)^m] ≤ C(c_*,I,m)`", for
  every site `x`: the lower Lebesgue integral of the `ℝ≥0∞`-valued supremum is `≤ C₁`, and the supremum is a.e.-measurable
  (added conclusion: the paper's expectation presupposes it; with only the lower integral the bound would be weaker). No junk:
  for `η > 0`, `Im G_{xx}(E+iη) = η P_x G^*G P_x` is positive definite, so its inverse is the true inverse; at `η = 0` a singular
  `Im G_{xx}(E+i0)` would make the supremum over `η > 0` infinite (continuity of the inverse), so the bound excludes it.
* Second bound (Lemma 15.5): "`𝔼[sup_{E ∈ I} |M⁻¹ Tr G_{xx}(E+i0) - msc(E+i0)|] ≤ C(c_*,I) M^{-0.46}`": the same form, with
  `C₂ * M^{-0.46}` (real power).

Uses: Lemma 20.3, Proposition 21.1, Proposition 20.1 (all through the conditional form, Proposition 15.3, which
states the same bounds conditionally on `c`); the statement is the unconditional consequence (proof of Proposition 3.4,
"Integrating the
conditional statements over the law of `c`"). The joint proof with Proposition 3.4 takes the limits from Proposition 15.2 (its
a.s. existence clause, `BoundaryAsClaim`) and the bounds and the `m`-independence of `C(c_*, I)` from Proposition 15.3.

Not vacuous: constant conductances `1/12` (`QD.ModelExamples.const_isAdmissibleLaw`), the canonical spaces. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C₂ : ℝ, ∀ m : ℝ, 1 ≤ m → ∃ M₀ C₁ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (μc : Measure Cond) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
    P.map c = μc → IsConditionalHamiltonian M P c H →
    (∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
      ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
      -- the limits exist almost surely
      (∀ᵐ w ∂P, ∀ x : Site, ∀ E ∈ Set.Icc a b, ∃ B : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock (Φ w) E x x B) ∧
      ∀ G0 : Ω → Site → ℝ → Matrix (Fin M) (Fin M) ℂ,
        (∀ᵐ w ∂P, ∀ x : Site, ∀ E ∈ Set.Icc a b, IsBoundaryBlock (Φ w) E x x (G0 w x E)) →
        let 𝒢 : Ω → Site → ℝ → ℝ → Matrix (Fin M) (Fin M) ℂ := fun w x E η =>
          if η = 0 then G0 w x E else latticeResolventBlock (Φ w) ((E : ℂ) + (η : ℂ) * Complex.I) x x
        let h : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))
        ∀ x : Site,
          -- the first bound of (1.8)
          (AEMeasurable (fun w => ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 h,
              ENNReal.ofReal ((matOpNorm (𝒢 w x E η) + matOpNorm (matImPart (𝒢 w x E η))⁻¹) ^ m)) P ∧
            ∫⁻ w, (⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 h,
              ENNReal.ofReal ((matOpNorm (𝒢 w x E η) + matOpNorm (matImPart (𝒢 w x E η))⁻¹) ^ m)) ∂P ≤
              ENNReal.ofReal C₁) ∧
          -- the second bound of (1.8)
          (AEMeasurable (fun w => ⨆ E ∈ Set.Icc a b,
              ENNReal.ofReal ‖(M : ℂ)⁻¹ * (G0 w x E).trace - mscBoundary E‖) P ∧
            ∫⁻ w, (⨆ E ∈ Set.Icc a b, ENNReal.ofReal ‖(M : ℂ)⁻¹ * (G0 w x E).trace - mscBoundary E‖) ∂P ≤
              ENNReal.ofReal (C₂ * (M : ℝ) ^ (-0.46 : ℝ)))

end QD.Moments
