module

public import QD.Defs.M2.Displacement

/-!
# Lemma 6.4 (Interpolation of displacements): the exact statement

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance
`Matrix.Norms.L2Operator`); on square matrices it is `QD.matOpNorm` (by `rfl`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M2Interp

/-- **Lemma 6.4** (remark §6.3).

Clause map (paper clause; Lean form; difference and reason):

* Matrices and displacement. "`Z^{[k]}_{xy} := (x-y)^k Z_{xy}`" for site or orbital matrices, and "These bounds
  apply also to a row or column of matrices concatenated along a further index, with displacement acting on the site indices
  alone": one general form covers all three. `Z : Matrix m n ℂ` with finite index types `m`, `n` and site labels
  `π₁ : m → ℤ³`, `π₂ : n → ℤ³`; the displacement is `Z^{[k]}_{pq} = (π₁ p - π₂ q)^k Z_{pq}`
  (`QD.displacementMonomial k (π₁ p - π₂ q)`). For `m = n = Λ × Fin M`, `π₁ = π₂ = (·.1.1)` this is `QD.orbDisplace k Z`
  (by `rfl`), for `m = n = Λ` with `π = (·.1)` it is `QD.siteDisplace k Z`; a row or column concatenation is the case
  `n = (Λ × Fin M) × ι` or `m = (Λ × Fin M) × ι` with the label of the site factor. Generalization (arbitrary finite index
  types and labels into `ℤ³`, no cube): the proof (proof of Lemma 6.4) uses only that `χ((x-y)/b)` acts by integrals of diagonal
  unitaries
  on the two sides, which holds for any labels; the paper's cases are instances.
* "Let `‖·‖_⋆` be the operator norm or a Schatten norm": two conjuncts, one for the operator norm `‖·‖` (scoped L2
  operator norm) and one for `QD.schattenNorm p` with `1 ≤ p` (the paper's Schatten norms, §6.3, `1 ≤ p < ∞`; `p < ∞` is
  automatic for a real `p`).
* "For `0 < |k| < q` with `q` an integer": `q : ℕ`, `k : Fin 3 → ℕ`, `0 < |k|`, `|k| < q` (`QD.multiIndexAbs`).
* "`C_q`": `∃ C` after `q` and before everything else. The same `C` serves both norms and both
  displays: uniform in the norm, as the proof gives (the multiplier bound `C‖χ̂‖₁` is the same for every unitarily invariant
  norm); stronger than one constant per norm.
* ((6.14)) "`‖Z^{[k]}‖_⋆ ≤ C_q ‖Z‖_⋆^{1-|k|/q} (maxᵢ ‖Z^{[qeᵢ]}‖_⋆)^{|k|/q}`": literally, with real powers (`Real.rpow`)
  and the
  maximum over `i : Fin 3` written as `max (max a₀ a₁) a₂`. "taking a limit if either norm vanishes" (proof of Lemma 6.4):
  `0 ^ x = 0` for
  `x > 0` in `Real.rpow`, and both exponents are positive, so no junk value enters.
* ((6.15)) "For two coordinate boxes `Q, Q'` at distance at least `b > 0` in coordinate `i`,
  `‖P_Q Z P_{Q'}‖_⋆ ≤ C_q b^{-q} ‖Z^{[qeᵢ]}‖_⋆`": `Q, Q'` with `QD.IsBox`, `b ≤ |xᵢ - yᵢ|` for all `x ∈ Q`, `y ∈ Q'`;
  `P_Q Z P_{Q'}` is the matrix with entries `Z_{pq}` for `π₁ p ∈ Q`, `π₂ q ∈ Q'` and `0` otherwise (`P_Q = ∑_{x ∈ Q} P_x`, the
  same projection on the labelled index); `b^{-q}` is the real power `b ^ (-(q : ℝ))`. The integer `q ≥ 1` is the same as in
  ((6.14)); the separation bound holds for every such `q` (no `k` enters).

Satisfiable and not vacuous: every hypothesis is met at the paper's data (any matrix; `q = 2`, `k = e₁`; boxes at positive
distance); all quantities are norms of actual matrices, with no inverse or junk value.

Uses: Lemma 16.5, Lemma 7.13 (the smooth multiplier bound of the proof on
`((x_i-y_i)/h)^{200}` times a cutoff, which is ((6.14))-type), Lemma 7.12 ((6.14)), Lemma 7.11
((6.15)), Lemma 8.15 ((6.14) with `Φ_k`, remark Lemma 8.12), Proposition 10.3 (§10.4, on a site
matrix tensored with `Id` on the orbitals: labels `(x, a) ↦ x`), Proposition 10.1. Each use is an orbital, site or concatenated
matrix
with the operator or a Schatten norm: an instance of the labelled form.

Words of the paper's proof: multiplier of norm `≤ C‖χ̂₁‖₁` by Fourier inversion; annular decomposition dividing by
`(xᵢ - yᵢ)^q`; geometric series; balancing `b`. -/
def Stmt : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
  ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (π₁ : m → Fin 3 → ℤ) (π₂ : n → Fin 3 → ℤ) (Z : Matrix m n ℂ),
    -- operator norm and Schatten norms: (6.14)
    (∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < q →
      ‖Matrix.of fun p r => (displacementMonomial k (π₁ p - π₂ r) : ℂ) * Z p r‖ ≤
        C * ‖Z‖ ^ (1 - (multiIndexAbs k : ℝ) / q) *
          (max (max ‖Matrix.of fun p r => (displacementMonomial (Pi.single 0 q) (π₁ p - π₂ r) : ℂ) * Z p r‖
                    ‖Matrix.of fun p r => (displacementMonomial (Pi.single 1 q) (π₁ p - π₂ r) : ℂ) * Z p r‖)
                ‖Matrix.of fun p r => (displacementMonomial (Pi.single 2 q) (π₁ p - π₂ r) : ℂ) * Z p r‖) ^
            ((multiIndexAbs k : ℝ) / q)) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < q →
      schattenNorm p (Matrix.of fun a r => (displacementMonomial k (π₁ a - π₂ r) : ℂ) * Z a r) ≤
        C * schattenNorm p Z ^ (1 - (multiIndexAbs k : ℝ) / q) *
          (max (max (schattenNorm p
                      (Matrix.of fun a r => (displacementMonomial (Pi.single 0 q) (π₁ a - π₂ r) : ℂ) * Z a r))
                    (schattenNorm p
                      (Matrix.of fun a r => (displacementMonomial (Pi.single 1 q) (π₁ a - π₂ r) : ℂ) * Z a r)))
                (schattenNorm p
                  (Matrix.of fun a r => (displacementMonomial (Pi.single 2 q) (π₁ a - π₂ r) : ℂ) * Z a r))) ^
            ((multiIndexAbs k : ℝ) / q)) ∧
    -- (6.15), for both norms
    (∀ (Q Q' : Finset (Fin 3 → ℤ)) (i : Fin 3) (b : ℝ), IsBox Q → IsBox Q' → 0 < b →
      (∀ x ∈ Q, ∀ y ∈ Q', b ≤ |((x i - y i : ℤ) : ℝ)|) →
      ‖Matrix.of fun p r => if π₁ p ∈ Q ∧ π₂ r ∈ Q' then Z p r else 0‖ ≤
          C * b ^ (-(q : ℝ)) *
            ‖Matrix.of fun p r => (displacementMonomial (Pi.single i q) (π₁ p - π₂ r) : ℂ) * Z p r‖ ∧
        ∀ p : ℝ, 1 ≤ p →
          schattenNorm p (Matrix.of fun a r => if π₁ a ∈ Q ∧ π₂ r ∈ Q' then Z a r else 0) ≤
            C * b ^ (-(q : ℝ)) *
              schattenNorm p (Matrix.of fun a r => (displacementMonomial (Pi.single i q) (π₁ a - π₂ r) : ℂ) * Z a r))

end QD.M2Interp
