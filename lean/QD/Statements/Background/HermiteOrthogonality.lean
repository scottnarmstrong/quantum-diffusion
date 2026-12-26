module

public import QD.Defs.M5.Gaussian
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Orthogonality of products of Hermite polynomials under the standard Gaussian measure
-/

@[expose] public section

open MeasureTheory

namespace QD.HermiteOrthogonality

/-- **Products of the monic (probabilists') Hermite polynomials `H_α(x) = ∏ᵢ H_{αᵢ}(xᵢ)` are orthogonal in `L²(γ)` for the
standard Gaussian `γ`, with `‖H_α‖² = α! = ∏ᵢ αᵢ!`.**

Source: the orthogonality of Hermite polynomials; e.g. S. Janson, *Gaussian Hilbert Spaces* (CUP 1997), Ch. 3 (Hermite
polynomials and Wick products); or any text on Gaussian analysis: `∫ H_m H_n dγ₁ = n! δ_{mn}` for `H_n = (x - d/dx)^n 1` and `γ₁ = N(0,1)`
(integration by parts, `∫ f' dγ₁ = ∫ x f dγ₁`), and the product formula by Fubini over independent coordinates.

The paper's sentence (proof of Lemma 9.7, proof of Lemma 9.7): "In real Gaussian variables the resulting
squared norm is exactly that of the projection of `p` onto the Hermite polynomials of total degree `k`. Indeed, the products of
the monic Hermite polynomials have the corresponding leading monomials and are orthogonal with squared norms `ι!` by Gaussian
integration by parts. Terms of lower degree do not contribute."

Clause map (source clause; Lean form; difference and reason):
* "the monic Hermite polynomials": Mathlib's `Polynomial.hermite n : ℤ[X]` (probabilists', `H_{n+1} = X H_n - H_n'`, monic of
  degree `n`: `Polynomial.hermite_monic`, `Polynomial.degree_hermite`), evaluated at a real point by `Polynomial.aeval`.
* "products … indexed by `ι`": for a multi-index `α : κ → ℕ`, `x ↦ ∏ᵢ H_{α i}(x i)` on `κ → ℝ`, `κ` a finite type (`Type`).
* "real Gaussian variables": `stdGaussianVec κ` (independent standard real Gaussians).
* "orthogonal with squared norms `ι!`": `∫ H_α H_β dγ = if α = β then ∏ᵢ (α i)! else 0`, together with the integrability of
  `H_α H_β` (stated, so that the `0` for `α ≠ β` is not the Bochner integral's junk value for non-integrable functions).
* "have the corresponding leading monomials": the leading-term facts are in Mathlib (`Polynomial.coeff_hermite_self`) and are
  not restated. The consequence the paper draws ("the squared norm of the projection onto total degree `k` is `∑_{|ι|=k} ι! |u_ι|²`
  for the top-degree coefficients `u_ι`; lower terms do not contribute") is the paper's own step in Lemma 9.7.

Uses: proof of Lemma 9.7, the only use; through it Proposition 9.9,
Proposition 13.3, §§8, 14.

Satisfiable and not vacuous: no hypothesis; the integrals are of explicit polynomials, integrable under `γ`, and the right side
is not a default value. -/
def Stmt : Prop :=
  ∀ (κ : Type) [Fintype κ] (α β : κ → ℕ),
    Integrable (fun x : κ → ℝ => (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i))) (stdGaussianVec κ) ∧
      ∫ x : κ → ℝ, (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i)) ∂stdGaussianVec κ =
        if α = β then ∏ i, ((α i).factorial : ℝ) else 0

/-- The first Hermite polynomial is `X`, so `H_{e_i}(x) = x i`. -/
example (x : ℝ) : Polynomial.aeval x (Polynomial.hermite 1) = x := by
  simp

end QD.HermiteOrthogonality
