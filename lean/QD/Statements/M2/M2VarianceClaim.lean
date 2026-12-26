module

public import QD.Defs.M2.Displacement

/-!
# Claim `M2VarianceClaim` (the variance of a family of matrices): the exact statement

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance
`Matrix.Norms.L2Operator`); on square matrices it is `QD.matOpNorm` (by `rfl`), which `QD.familyVariance` uses.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M2VarianceClaim

/-- **Claim `M2VarianceClaim`**, §6.4 (after (6.16), `𝒱(B) = QD.familyVariance B`).

Clause map (paper clause; Lean form; difference and reason). Families `B : ι → Matrix m n ℂ` over finite `ι`, `m`, `n`
("rectangular matrices of the same size").

* (a) "Its square root is the larger of the operator norms of the row and column concatenations": `√𝒱(B) = max ‖R‖ ‖K‖` with
  the row `R : Matrix m (ι × n)`, `R_{p,(i,q)} = (B i)_{pq}`, and the column `K : Matrix (ι × m) n`, `K_{(i,p),q} = (B i)_{pq}`.
* (b) "Hence restriction to a subset of directions decreases it": `𝒱(B|_D) ≤ 𝒱(B)` for every `Finset` `D ⊆ ι`.
* (c) "and transposition or conjugation preserves it": `𝒱(Bᵀ) = 𝒱(B)`, `𝒱(conj B) = 𝒱(B)` (entrywise conjugate) and
  `𝒱(B^*) = 𝒱(B)` (adjoint, both at once).
* (d) "For matrices `Z, Z'` independent of the index … `𝒱(ZBZ')^{1/2} ≤ ‖Z‖𝒱(B)^{1/2}‖Z'‖`": `Z : Matrix m' m`, `Z' : Matrix n
  n'`.
* (e) "and a second family `B'`, in compatible sizes, `‖∑_ι B_ι Z B'_ι‖ ≤ 𝒱(B)^{1/2}‖Z‖𝒱(B')^{1/2}`": `B : ι → m × n`,
  `Z : n × n'`, `B' : ι → n' × p`.
* (f) "Lemma 6.4 applies to `𝒱^{1/2}` by using both concatenations": for every integer `q ≥ 1` there is `C` (the
  constant of Lemma 6.4, depending only on `q`: `∀ q ∃ C` before `ι, m, n, B`) with
  `√𝒱(B^{[k]}) ≤ C √𝒱(B)^{1-|k|/q} (maxᵢ √𝒱(B^{[qeᵢ]}))^{|k|/q}` for `0 < |k| < q`, where `B^{[k]}_ι` is the displacement of
  `B_ι` for site labels `π₁ : m → ℤ³`, `π₂ : n → ℤ³` (as in `QD.M2Interp.Stmt`).

Satisfiable and not vacuous: all clauses are identities or inequalities for every family (finite sums, no inverse).

Uses: Lemma 6.6 (through `M2DilationClaim`); proof of Lemma 7.13 (both concatenations, Schur's test), proof of Lemma 10.7
((10.29): `𝒱(B)^{1/2}` of products and "the row and column inequality"), §8 (brackets of displaced products).

Words of the paper's justification: `RR^* = ∑B_ιB_ι^*`, `K^*K = ∑B_ι^*B_ι`; the sum is the product of the row, the direct sum of
copies of `Z`, and the column. -/
def Stmt : Prop :=
  (∀ (ι m n : Type) [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : ι → Matrix m n ℂ),
    -- (a)
    √(familyVariance B) =
      max ‖(Matrix.of fun p (iq : ι × n) => B iq.1 p iq.2 : Matrix m (ι × n) ℂ)‖
        ‖(Matrix.of fun (ip : ι × m) q => B ip.1 ip.2 q : Matrix (ι × m) n ℂ)‖ ∧
    -- (b)
    (∀ D : Finset ι, familyVariance (fun i : D => B i) ≤ familyVariance B) ∧
    -- (c)
    familyVariance (fun i => (B i)ᵀ) = familyVariance B ∧
    familyVariance (fun i => (B i).map conj) = familyVariance B ∧
    familyVariance (fun i => (B i)ᴴ) = familyVariance B ∧
    -- (d)
    (∀ (m' n' : Type) [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
      (Z : Matrix m' m ℂ) (Z' : Matrix n n' ℂ),
      √(familyVariance fun i => Z * B i * Z') ≤ ‖Z‖ * √(familyVariance B) * ‖Z'‖) ∧
    -- (e)
    (∀ (n' p : Type) [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
      (Z : Matrix n n' ℂ) (B' : ι → Matrix n' p ℂ),
      ‖∑ i, B i * Z * B' i‖ ≤ √(familyVariance B) * ‖Z‖ * √(familyVariance B'))) ∧
  -- (f), with `C` depending only on `q`
  ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (ι m n : Type) [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (B : ι → Matrix m n ℂ),
      ∀ (π₁ : m → Fin 3 → ℤ) (π₂ : n → Fin 3 → ℤ) (k : Fin 3 → ℕ), 0 < multiIndexAbs k → multiIndexAbs k < q →
        √(familyVariance fun i =>
            (Matrix.of fun a r => (displacementMonomial k (π₁ a - π₂ r) : ℂ) * B i a r : Matrix m n ℂ)) ≤
          C * √(familyVariance B) ^ (1 - (multiIndexAbs k : ℝ) / q) *
            (max (max
                (√(familyVariance fun i =>
                  (Matrix.of fun a r => (displacementMonomial (Pi.single 0 q) (π₁ a - π₂ r) : ℂ) * B i a r :
                    Matrix m n ℂ)))
                (√(familyVariance fun i =>
                  (Matrix.of fun a r => (displacementMonomial (Pi.single 1 q) (π₁ a - π₂ r) : ℂ) * B i a r :
                    Matrix m n ℂ))))
              (√(familyVariance fun i =>
                (Matrix.of fun a r => (displacementMonomial (Pi.single 2 q) (π₁ a - π₂ r) : ℂ) * B i a r :
                  Matrix m n ℂ)))) ^ ((multiIndexAbs k : ℝ) / q)

end QD.M2VarianceClaim
