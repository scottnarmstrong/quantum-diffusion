module

public import QD.Defs.Setting.Boundary
public import QD.Defs.Observables.Position
public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 20.3 (Spatial moments of columns): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.IncrementsColumns

/-- **Lemma 20.3** (standing text §20.1; proof Lemma 20.3).

Quantifier order: `∀ c_*`, bulk interval `I`, support bound `Lb`, order `k`; `∃ M₀`; `∀ M ≥ M₀`; `∃ C`; `∀` field `c` with (C3),
site `x₀`, `η`, `E`, filter. **Reading:** one could place `∃C` after `x₀` and `η`; the paper says the constants
"may depend on `c_*`, the bulk interval, the fixed margins and profile bounds, the indicated orders and `M`" and "are uniform in
the field, the site and the level", and a constant depending on `η` would void the powers of `η`; so `C` comes before the field,
`x₀`, `η`.

Clause map (paper clause; Lean form; difference and reason):

* "Fix a field satisfying (C3) and take `H` as in (H)": `c : Cond` with `c_xy ≥ c_*` and `∑_y c_xy ≤ 1/2` (the repository's (C3)
  form for a deterministic field, as in `QD.PCut`); `E_H` is the integral against `hamLaw M c` (the conditional law of (H)).
  Functions of `H` are read through a Borel calculus chosen for each sample: `Φf : Mat M → (ℝ → ℂ) → …` with
  `IsBorelCalculus (hamOp A).closure (Φf A)` for `hamLaw`-almost every `A` (every such family; the calculus is unique on the
  bounded functions used here, so the integrands do not depend on the choice a.e.).
* "`I`" (§20.1: "a bulk interval `I` containing the admissible spectral supports"): `I = [a, b]`, `-2 < a ≤ b < 2`.
* "For every integer `k ≥ 0` and all sufficiently large `M`, at every site `x₀` and for `0 < η ≤ 1`": as above.
* (20.4) "`sup_{E∈I} E_H M^{-1} ∑_x (1+|x-x₀|)^{2k} ‖G^∞_{xx₀}(E+iη)‖²_HS ≤ Cη^{-1}` (`k = 0`), `Cη^{-k-3/2}`
  (`k ≥ 1`)": `∀ E ∈ I` (the supremum); `G_{xx₀}(z) = latticeResolventBlock (Φf A) z x x₀`, `|·|` is `Site.norm`, `‖·‖_HS` is
  `hsNorm`. **Added conclusions:** the sum is finite a.e. (`Summable`) and the integrand is integrable (otherwise `tsum` and the
  integral would be junk `0`). The bound is `C η^{-1}` if `k = 0` and `C η^{-k-3/2}` otherwise.
* "The same bound holds for the adjoint": the same with the blocks of the adjoint operator `G(z)^*`.
* (20.5) "For `supp F ⊂ I`, `E_H M^{-1} ∑_x (1+|x-x₀|)^{2k} ‖F(H)_{xx₀}‖²_HS ≤ C‖χ‖²_{C^4} δ` (`k = 0`),
  `C‖χ‖²_{C^{k+4}} δ^{1/2-k}` (`k ≥ 1`), with `C` uniform for `χ` supported in a fixed bounded interval": `F = filterFn χ E δ`
  with `0 < δ ≤ 1` (§20.1) and `χ` real smooth with `tsupport χ ⊆ [-Lb, Lb]` (`Lb` before `M₀` and `C`); `supp F ⊂ I` is
  `E + δθ ∈ I` for `θ ∈ tsupport χ`. The norm `‖χ‖_{C^j}` (`j = 4` for `k = 0`, `j = k + 4` otherwise) enters through every
  `K ≥ 0` bounding `|χ^{(i)}|` for `i ≤ j` (equivalent to the bound with the norm). Added: summability and integrability.

Not vacuous: the hypotheses are satisfiable (a constant field `c ≡ c_*` with `6c_* ≤ 1/2`; calculi exist a.s.).

Uses: Lemma 20.4 ((20.5)), Lemma 20.5 (order
zero), and the proof of Proposition 20.1.

Words of the paper's proof: Ward identity and Proposition 15.3 for `k = 0`; for `k ≥ 1` a run of Theorem 3.3 on `I₀` with a
further
family of Proposition 11.6 (`q₁ ≥ 2k + 4`), item (G5), Proposition 11.1, Proposition 11.6 and Proposition 15.1 on cubes, annular
sums; for
(20.5) an almost analytic extension of order `k + 3` and the Cauchy–Green formula (Helffer–Sjöstrand). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (Lb : ℝ) (k : ℕ),
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ,
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ Φf : Mat M → (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
    (∀ᵐ A ∂hamLaw M c, UnboundedSpectral.IsBorelCalculus (hamOp A).closure (Φf A)) →
  ∀ x₀ : Site,
    let wt : Site → ℝ := fun x => (1 + Site.norm (x - x₀)) ^ (2 * k)
    -- (20.4) and its adjoint
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ E ∈ Set.Icc a b,
      let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
      let bd : ℝ := if k = 0 then C * η⁻¹ else C * η ^ (-((k : ℝ) + 3 / 2))
      let s₁ : Mat M → Site → ℝ := fun A x => wt x * hsNorm (latticeResolventBlock (Φf A) z x x₀) ^ 2
      let s₂ : Mat M → Site → ℝ := fun A x =>
        wt x * hsNorm (siteBlock M (ContinuousLinearMap.adjoint (Φf A fun s => ((s : ℂ) - z)⁻¹)) x x₀) ^ 2
      ((∀ᵐ A ∂hamLaw M c, Summable (s₁ A)) ∧ Integrable (fun A => (M : ℝ)⁻¹ * ∑' x, s₁ A x) (hamLaw M c) ∧
        ∫ A, (M : ℝ)⁻¹ * ∑' x, s₁ A x ∂hamLaw M c ≤ bd) ∧
      ((∀ᵐ A ∂hamLaw M c, Summable (s₂ A)) ∧ Integrable (fun A => (M : ℝ)⁻¹ * ∑' x, s₂ A x) (hamLaw M c) ∧
        ∫ A, (M : ℝ)⁻¹ * ∑' x, s₂ A x ∂hamLaw M c ≤ bd)) ∧
    -- (20.5)
    ∀ (χ : ℝ → ℝ) (E δ K : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-Lb) Lb → 0 < δ → δ ≤ 1 →
      (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) →
      (∀ i ≤ (if k = 0 then 4 else k + 4), ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
      let s₃ : Mat M → Site → ℝ := fun A x => wt x * hsNorm (siteBlock M (Φf A (filterFn χ E δ)) x x₀) ^ 2
      (∀ᵐ A ∂hamLaw M c, Summable (s₃ A)) ∧ Integrable (fun A => (M : ℝ)⁻¹ * ∑' x, s₃ A x) (hamLaw M c) ∧
        ∫ A, (M : ℝ)⁻¹ * ∑' x, s₃ A x ∂hamLaw M c ≤
          if k = 0 then C * K ^ 2 * δ else C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ))

end QD.IncrementsColumns
