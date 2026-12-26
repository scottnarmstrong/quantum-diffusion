module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# The Cauchy–Binet formula
-/

@[expose] public section

namespace QD.CauchyBinet

/-- **Cauchy–Binet: `det(AB) = ∑_{|S| = k} det A_{·S} det B_{S·}` for `A : k × n`, `B : n × k`, in the order-free form
`∑_{f : κ ↪ n} det A_{·f} det B_{f·} = k! det(AB)`.**

Source: the Cauchy–Binet formula; e.g. R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed., CUP 2013), §0.8.7; F. R.
Gantmacher, *The Theory of Matrices* I, §I.2. For a commutative ring `R`, `A : Matrix κ n R`, `B : Matrix n κ R` with `card κ = k`:
`det(AB) = ∑_{S ⊆ n, |S| = k} det A_{·,S} det B_{S,·}` (both minors with the columns, resp. rows, of `S` in one fixed order).

The paper's sentences: (proof of Lemma 9.8) "In the Cauchy–Binet expansion of the Gram determinant in the
eigenbasis, retain the term for these columns"; "By Cauchy–Binet the squared maximal minors of the isometry `Υ` sum to
one"; (§9.6) "By Cauchy–Binet we can choose a set `𝒥₀` of `q` rows with `|det(Υ₀)_{𝒥₀,·}| ≥ binom(k_Ω, q)^{-1/2}`" (9.25);
(proof of Proposition 9.9) "Cauchy–Binet and Jacobi's identity give, for signs fixed by the row and column order,
`p = ∑_{|𝒜|=k} ± …`";
(proof of Lemma 19.6) "By Cauchy–Binet there is a set of `k_out M` rows on which the determinant has modulus at least …";
 "By Cauchy–Binet and Jacobi's complementary minor identity …".

Clause map (source clause; Lean form; difference and reason):
* the ring: `R : Type` with `[CommRing R]` (the paper uses `ℂ`); index types `κ n : Type`, finite, with decidable equality.
* "`∑` over `k`-subsets `S` in a fixed order": `∑ f : κ ↪ n` over all injections, i.e. over all subsets with all their orders.
  Reordering the columns of `A_{·S}` and the rows of `B_{S·}` by the same permutation multiplies both minors by its sign, so the
  product is unchanged and each subset is counted `k!` times: hence the factor `(card κ)!` on the right. This form needs no
  order on `n` (sites × orbitals have none; the paper fixes one only for signs).
* "`det(AB)`": `(A * B).det`; `A.submatrix id f` is `A_{·,f(κ)}` and `B.submatrix f id` is `B_{f(κ),·}`.
* If `card κ > card n` both sides vanish (no injection; rank). For `κ` empty both sides are `1`.

Uses: proof of Lemma 9.8, §9.6, proof of Proposition 9.9 (proofs of (9.3), (9.25), Proposition 9.9),
proof of Lemma 19.6 (Step 3 of the exterior count of §14); the proof of `QD.ExteriorPowerFormula` (third clause).

Satisfiable and not vacuous: an identity for all matrices (no hypothesis); both sides are polynomial in the entries, with no
junk value.

Not in Mathlib at the pin. -/
def Stmt : Prop :=
  ∀ (R : Type) [CommRing R] (κ n : Type) [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (A : Matrix κ n R) (B : Matrix n κ R),
    ∑ f : κ ↪ n, (A.submatrix id f).det * (B.submatrix f id).det = ((Fintype.card κ).factorial : R) * (A * B).det

/-- The square case `κ = n` of the formula reads `n! det A det B = n! det(AB)` (each bijection `f` contributes
`det A det B`); here with `κ = n = Fin 1`. -/
example (A B : Matrix (Fin 1) (Fin 1) ℤ) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

end QD.CauchyBinet
