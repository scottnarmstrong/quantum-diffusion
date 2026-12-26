module

public import QD.Defs.Setting.Boundary
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Proposition 3.4 (Boundary values): the exact statement

 .
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ComplexConjugate ComplexOrder

namespace QD.Boundaryvalues

/-- **Proposition 3.4**.

Clause map (paper clause; Lean form; difference and reason):
* "Let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2` (a point is allowed, as in
  `QD.Main.Stmt`).
* "There exists `M_0(c_*, I) < ∞`": `∀ cstar ∈ (0, 1/12]` first, then `I`, then `∃ M₀`. The constant `c_*` of (C3) is
  the only datum of the field the threshold may depend on.
* "for every `M ≥ M_0` and every deterministic field `c` satisfying (C3)": `∀ M : ℕ, M₀ ≤ M → ∀ c : Cond` with
  `∀ x j, cstar ≤ c x j` and `∀ x, c.degree x ≤ 1/2` (encoding of (C3) for one field).
* The law of `H` (standing assumption (H), with `c` deterministic, §15): for every probability space `(Ω, P)` (`Ω : Type`)
  and random matrix `H` with `Measurable H` and `P.map H = hamLaw M c` (`hamLaw M c` is the law (H) given `c`).
* "almost surely" (Lemma 15.5): `∀ᵐ w ∂P, …`.
* Added conclusion: every column of `H w` is finitely supported, so `hamOp (H w)` is the
  matrix `H w` on `finSupp M`. A conclusion, not a hypothesis.
* (i) "`H` is essentially self-adjoint on the finitely supported vectors": `IsEssentiallySelfAdjoint (hamOp (H w))`.
* Added conclusion (as in `QD.Main.Stmt`, repair B F2): a Borel calculus `Φ` of the closure exists, so the clauses below, stated
  for every such `Φ`, are not vacuous. `G(z) = (H - z)⁻¹` is read through `Φ` (`QD.latticeResolventBlock Φ z x y = G_{xy}(z)`).
* (ii) "for all `x, y` the limit `G_{xy}(E+i0) := lim_{η↓0} G_{xy}(E+iη)` exists uniformly in `E ∈ I`":
  `∃ G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ` with `TendstoUniformlyOn (η, E) ↦ G_{xy}(E+iη)` to `G0 x y` along
  `𝓝[>] 0` on `I`, for all `x, y` (`G0 x y E` is then `IsBoundaryBlock Φ E x y`). **Added conclusion:**
  `ContinuousOn (G0 x y) I`. It follows from the uniform limit of the continuous maps `E ↦ G_{xy}(E+iη)`; the deduction
  uses it ("with a continuous density", proof of Theorem 1; positivity of the density near every `E ∈ I` ), and it makes the
  density below integrable on `I`.
* (ii) "and `μ_ψ(dE) = π⁻¹ Im⟨ψ, G(E+i0)ψ⟩ dE` on `I` for every finitely supported `ψ`" (proof of Theorem 3): for `ψ ∈ finSupp M`
  and every
  `μ` with `IsSpectralMeasureOfCalculus Φ ψ μ` (the paper's `μ_ψ`, §1.1), `μ.restrict I` is Lebesgue measure on `I` with
  density `E ↦ π⁻¹ Im q(E)`, where `q(E) = ⟨ψ, G(E+i0)ψ⟩ = ∑_{(x,o),(y,o')} conj(ψ_{x,o}) G0 x y E o o' ψ_{y,o'}` (a sum with
  finitely many nonzero terms, as `ψ` is finitely supported). Difference: the conjunct `0 ≤ Im q(E)` on `I` is added, because the
  density is written with `ENNReal.ofReal`, which would clip a negative value to `0` (a junk reading); the paper's identity
  presupposes it.
* (iii) "for every `k ∈ ℕ` there are sites `x_1, …, x_k` such that the matrix with the blocks
  `[Im G]_{x_i x_{i'}}(E+i0) := (G_{x_i x_{i'}} - G^*_{x_{i'} x_i})(E+i0)/(2i)` is positive definite for every `E ∈ I`"
  (Proposition 1.1):
  `∀ k : ℕ, ∃ S : Finset Site, S.card = k ∧ ∀ E ∈ I, (imBoundaryMatrix (fun x y : S => G0 x y E)).PosDef` (`QD.imBoundaryMatrix`
  is exactly the block matrix `(B_{xx'} - B_{x'x}^*)/(2i)`). The sites are distinct (a `Finset` of card
  `k`); with a repeated site the matrix could not be positive definite, so this is the paper's meaning. `k = 0` is trivially
  included.
* "For `k = 1` every site has this property": `∀ x, ∀ E ∈ I, (imBoundaryMatrix (S := {x}) …).PosDef`.

Uses (used_by): Proposition 3.7 (`G(λ+i0)` "given by Proposition 3.4 on a compact interval
containing `supp F`", §3.5), Theorem 1, Theorem 2 (deduction : (i) is the essential self-adjointness; (ii) on
`I'` gives (4.2) with a continuous density, hence pure a.c. spectrum; (iii) with `k = 1` gives `I ⊆` spectrum,
with all `k` the infinite multiplicity, by polarization of (4.2)). The deduction applies the proposition
conditionally on `c` ("We apply Proposition 3.4 on `I'`, conditionally on `c`").

**the random-field form.** The conclusions for one matrix are collected in
`Good : Mat M → Prop` (the clauses above, for `A = H w`, byte for byte), and the statement has two conjuncts with the same
`M₀(c_*, I)`: the paper's deterministic form, and the random-field form — for every law `μc` with (C1)–(C3) for this `c_*` and
every space carrying `(cf, H)` with `P.map cf = μc` and `IsConditionalHamiltonian M P cf H`, `∀ᵐ w ∂P, Good (H w)`. Passing
from the first to the second needs the measurability of `{A | Good A}` (outer null sets do not integrate over the law of `c`),
which the paper does not print; its users (Theorem 2 clause (i), Proposition 3.7, both with random `c`) consume the second form
with no glue, so it is stated directly rather than as a measurable good set (which only the proof would use). Theorem 1 uses
either form (constant field, `QD.AhomConstantClaim.Stmt`).

Not vacuous: `cstar = 1/12`, `I = {0}`, the constant field `1/12` (`QD.ModelExamples.const_isElliptic`), the canonical space
`(Mat M, hamLaw M c, id)`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  -- the conclusions for one matrix `A` (a sample of `H`)
  let Good : Mat M → Prop := fun A => (
    (∀ b : Site × Fin M, (Function.support fun a => A a b).Finite) ∧
    -- (i)
    IsEssentiallySelfAdjoint (hamOp A) ∧
    (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp A).closure Φ) ∧
    ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp A).closure Φ →
      ∃ G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ,
        -- (ii) the boundary values, uniformly in `E ∈ I`, and their continuity
        (∀ x y : Site,
          TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y)
            (G0 x y) (𝓝[>] 0) (Set.Icc a b) ∧
          ContinuousOn (G0 x y) (Set.Icc a b)) ∧
        -- (ii) the spectral density of a finitely supported vector
        (∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
          let q : ℝ → ℂ := fun E =>
            ∑' p : (Site × Fin M) × (Site × Fin M), conj (ψ p.1) * G0 p.1.1 p.2.1 E p.1.2 p.2.2 * ψ p.2
          (∀ E ∈ Set.Icc a b, 0 ≤ (q E).im) ∧
          μ.restrict (Set.Icc a b) =
            (volume.restrict (Set.Icc a b)).withDensity fun E => ENNReal.ofReal (Real.pi⁻¹ * (q E).im)) ∧
        -- (iii) positivity on `k` sites, and on every single site
        (∀ k : ℕ, ∃ S : Finset Site, S.card = k ∧
          ∀ E ∈ Set.Icc a b, (imBoundaryMatrix fun x y : S => G0 x.1 y.1 E).PosDef) ∧
        ∀ x : Site, ∀ E ∈ Set.Icc a b, (imBoundaryMatrix fun x' y' : ({x} : Finset Site) => G0 x'.1 y'.1 E).PosDef)
  -- the deterministic field of the paper, `c` with (C3)
  (∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M),
      Measurable H → P.map H = hamLaw M c → ∀ᵐ w ∂P, Good (H w)) ∧
  -- the random field, "conditionally on `c`" (proof of Theorem 1)
  ∀ (μc : Measure Cond) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
    P.map cf = μc → IsConditionalHamiltonian M P cf H → ∀ᵐ w ∂P, Good (H w)

end QD.Boundaryvalues
