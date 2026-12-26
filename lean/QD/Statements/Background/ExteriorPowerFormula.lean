module

public import QD.Defs.M5.Linear
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# The exterior power formula `‖⋀ᵏ Z‖ = ∏_{j ≤ k} s_j(Z)` and its consequences used in §§9–14

`s_{j+1}(Z)` is written `(Matrix.toEuclideanLin Z).singularValues j` (Mathlib: decreasing, zero-indexed, `0` beyond the
dimension), so `∏ j ∈ Finset.range k, …` is `∏_{j=1}^k s_j(Z) = ‖⋀ᵏ Z‖`.
-/

@[expose] public section

open scoped Matrix

namespace QD.ExteriorPowerFormula

/-- **Products of the leading singular values: Horn's inequality, the bound for compressions and minors, the bound by minors,
and `ς(Z) = max_k ∏_{j ≤ k} s_j(Z)`.**

Source: the exterior power formula `‖⋀ᵏ Z‖ = ∏_{j=1}^k s_j(Z)` (singular value decomposition: `⋀ᵏ` of a diagonal matrix is
diagonal on the wedge basis) with `⋀ᵏ(AB) = ⋀ᵏA ⋀ᵏB` and `⟨u₁∧…∧u_k, v₁∧…∧v_k⟩ = det(⟨uᵢ, vⱼ⟩)`; R. Bhatia, *Matrix
Analysis* (Springer GTM 169, 1997), §I.5 (antisymmetric tensor powers) and Ch. III (Horn's inequality
`∏_{j≤k} s_j(AB) ≤ ∏_{j≤k} s_j(A) s_j(B)`; A. Horn, *On the singular values of a product of completely continuous operators*,
PNAS 36 (1950)). Each clause below is the form of this formula that a sentence of the paper uses.

The paper's sentences (§9.1): "`ς(Z) := ∏_j max(1, s_j(Z))`"; (proof of Proposition 9.3, proof of Proposition 9.3): "The
singular value decomposition gives `‖⋀ᵏ Z‖ = ∏_{j=1}^k s_j(Z)`. The maximum over `k`, including the value one for `k = 0`, is
`ς(Z)`. Taking the exterior power of (9.8) and using submultiplicativity gives (9.9)";: "The exterior
power of order equal to the number of columns of `Υ` bounds the left side [`|det(Υ^* Z Υ)|`] by `ς(Z)`"; (§9.5): "two
consequences of the exterior power formula … `ς(Z₁Z₂) ≤ ς(Z₁)ς(Z₂)`, `ς(Z₁ + Z₂) ≤ 2^q ς(Z₁)ς(Z₂)`"; (proof of Lemma 14.7): "the
norm
of the exterior power of order `a` exceeds `h_*^{0.01a}`, so some coordinate minor exceeds `h_*^{0.01a}/binom(b',a)` in
modulus. … The minor is bounded by the product of the singular values above one of this compression"; (§9.1): "The
product bounds the modulus of every minor of `Z` by the exterior power formula".

Clause map (source clause; Lean form; difference and reason). All matrices are complex, with finite index types in universe `0`.
* Submultiplicativity of `‖⋀ᵏ·‖` (Horn): `∏_{j<k} s(AB) ≤ ∏_{j<k} s(A) · ∏_{j<k} s(B)` for `A : l × m`, `B : m × n`, every `k`.
  This gives (9.9) (with `Im Y = Y^*ΓY`, `λ_j(Y^*ΓY) = s_j(Γ^{1/2}Y)²`), `ς(Z₁Z₂) ≤ ς(Z₁)ς(Z₂)` and, through the
  factorization of `Z₁ + Z₂` by `Z₁ ⊕ Z₂`, the second inequality of (9.18).
* "`⟨u₁∧…∧u_k, ⋀ᵏZ (v₁∧…∧v_k)⟩ = det(U^*ZV)` is bounded by `‖⋀ᵏ Z‖`": for `U : m × k`, `V : n × k` with orthonormal columns
  (`Uᴴ U = 1`, `Vᴴ V = 1`), `‖det(Uᴴ Z V)‖ ≤ ∏_{j<k} s_j(Z)`. Coordinate minors are the case of coordinate columns; Proposition
  9.3
  uses `U = V = Υ`. The columns are indexed by `Fin k`; an index type of cardinality `k` is the same up to reindexing.
* "some coordinate minor exceeds `‖⋀ᵏZ‖/binom`": `(k! ∏_{j<k} s_j(Z))² ≤ ∑_{f : Fin k ↪ m} ∑_{g : Fin k ↪ n} |det Z_{f,g}|²`.
  The right side is `(k!)²` times the sum over `k`-subsets `I, J` of `|det Z_{IJ}|²` (each subset is the image of `k!`
  injections, and reordering changes only the sign), and that sum is `‖⋀ᵏZ‖²_HS ≥ ‖⋀ᵏZ‖²`. With at most `binom(m,k)·binom(n,k)`
  pairs `(I,J)` it gives the paper's "some minor exceeds `‖⋀ᵏZ‖/binom(b',a)`" for a square `b' × b'` matrix. Injections avoid an
  order on the index set (the paper orders orbitals only to fix signs).
* "the maximum over `k`, including the value one for `k = 0`, is `ς(Z)`": `(∀ k, ∏_{j<k} s_j(Z) ≤ ς(Z)) ∧ ∃ k, ∏_{j<k} s_j(Z) =
  ς(Z)` with `ς = QD.varsigma` (the product over the eigenvalues of `Z^*Z` of `max(1, √λ)`). This links Mathlib's sorted
  singular values to `ς`.

Uses: §9.1, proof of Proposition 9.3, §9.5 (9.18), proof of Proposition 13.3, proof of Lemma 14.7 (Step 1), proof of Lemma 19.6
(through Proposition 9.3).

Satisfiable hypotheses and non-vacuity: every clause quantifies over all matrices; the isometry hypothesis holds for `U = V = 1`
(`k = card`); `k = 0` gives `1 ≤ 1`. No junk value: singular values are defined for every matrix, `QD.varsigma` for every
rectangular matrix. -/
def Stmt : Prop :=
  ∀ (l m n : Type) [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
    (∀ (k : ℕ) (A : Matrix l m ℂ) (B : Matrix m n ℂ),
      ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin (A * B)).singularValues j ≤
        (∏ j ∈ Finset.range k, (Matrix.toEuclideanLin A).singularValues j) *
          ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin B).singularValues j) ∧
    (∀ (k : ℕ) (Z : Matrix m n ℂ) (U : Matrix m (Fin k) ℂ) (V : Matrix n (Fin k) ℂ), Uᴴ * U = 1 → Vᴴ * V = 1 →
      ‖(Uᴴ * Z * V).det‖ ≤ ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j) ∧
    (∀ (k : ℕ) (Z : Matrix m n ℂ),
      ((k.factorial : ℝ) * ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j) ^ 2 ≤
        ∑ f : Fin k ↪ m, ∑ g : Fin k ↪ n, ‖(Z.submatrix f g).det‖ ^ 2) ∧
    ∀ Z : Matrix m n ℂ,
      (∀ k : ℕ, ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j ≤ varsigma Z) ∧
        ∃ k : ℕ, ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j = varsigma Z

/-- The isometry hypothesis is satisfiable: the identity of `Fin k` has orthonormal columns. -/
example (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * 1 = 1 := by
  simp

end QD.ExteriorPowerFormula
