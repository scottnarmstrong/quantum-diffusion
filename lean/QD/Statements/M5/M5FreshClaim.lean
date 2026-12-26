module

public import QD.Defs.M5.Gaussian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `M5FreshClaim` (the form (9.13) by Schur complementation; multiaffine minors): the exact statement

Source: §9.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5FreshClaim

/-- **Text claim `M5FreshClaim`**, §9.3.

Setting: a finite index set `ι` of coordinates, a set `𝒜` of selected coordinates, `Im z > 0` (a scalar spectral parameter).
The matrix is `H' = H₀ + diag(x)`, where `H₀` is Hermitian with zero diagonal entries on `𝒜` ("all the other entries have been
fixed") and `x ∈ ℝ^𝒜` are the selected diagonal entries (placed on `𝒜`, zero elsewhere).

Clause map (paper clause; Lean form; difference and reason):

* "For the compression of a scalar resolvent to the selected coordinates, Schur complementation gives precisely the form in
  (9.13) when all the other entries have been fixed": there is `Ψ` (depending only on `H₀`, `z`, `𝒜`: it is chosen before
  `x`) with `Im Ψ ⪯ 0` such that for every `x`, `Y = (H' - z)⁻¹_{𝒜𝒜}` is invertible and `Y⁻¹ = diag(x) + Ψ` (Proposition 9.5's
  hypothesis).
* "A complementary minor of the matrix being inverted is also multiaffine in the selected diagonal entries": for every minor of
  `H' - z` (rows `r`, columns `c`, `k × k`) there is a multiaffine polynomial `P` in the variables `𝒜` (`QD.IsMultiaffine`) with
  `P(x) = det((H₀ + diag(x) - z)_{rc})` for every `x`. (Every minor qualifies; complementary minors are a case.)
* "The estimate (9.12) needs no sign for this polynomial. If it vanishes identically after conditioning, it also vanishes
  after the shift": the first is the hypothesis-free form of Proposition 9.5; the second is trivial and not restated.
* "Both statements apply to a random choice of coordinates made with the conditioning information, provided the indicated
  conditional Gaussian law holds": Proposition 9.5 is stated for every deterministic choice of the means, deviations, polynomial and
  `Ψ`; under the conditional law it applies to each value of the conditioning information (regular conditional distribution), which
  is how a random choice measurable in that information is handled. Not restated here.

Satisfiable and not vacuous: `H₀ = 0`, `z = i`: `Ψ = -i Id`, `P = ∏`-type minors of `diag(x) - i`.

Uses: Lemma 13.11 (§13), Lemma 14.7 (§14), with Proposition 9.5.

Words of the paper: Schur complementation; each diagonal entry occurs at most once in each term of a minor. -/
def Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H₀ : Matrix ι ι ℂ), H₀.IsHermitian → ∀ A : Finset ι, (∀ a ∈ A, H₀ a a = 0) →
    ∀ z : ℂ, 0 < z.im →
    let H : (A → ℝ) → Matrix ι ι ℂ := fun x =>
      H₀ + Matrix.diagonal fun i => if h : i ∈ A then ((x ⟨i, h⟩ : ℝ) : ℂ) else 0
    (∃ Ψ : Matrix A A ℂ, (-matImPart Ψ).PosSemidef ∧ ∀ x : A → ℝ,
      IsUnit (compressedResolvent (H x) z A) ∧
        (compressedResolvent (H x) z A)⁻¹ = Matrix.diagonal (fun a => ((x a : ℝ) : ℂ)) + Ψ) ∧
    ∀ (k : ℕ) (r c : Fin k ↪ ι), ∃ P : MvPolynomial A ℂ, IsMultiaffine P ∧ ∀ x : A → ℝ,
      MvPolynomial.eval (fun a => ((x a : ℝ) : ℂ)) P = ((H x - z • (1 : Matrix ι ι ℂ)).submatrix r c).det

end QD.M5FreshClaim
