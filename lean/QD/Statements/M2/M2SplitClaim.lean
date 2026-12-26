module

public import QD.Defs.M2.Displacement

/-!
# Claim `M2SplitClaim` (the product rule for displacements, (6.13)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2SplitClaim

/-- **Claim `M2SplitClaim`**, §6.3 ((6.13)).

Clause map (paper clause; Lean form; difference and reason). Multi-indices `k : Fin 3 → ℕ`; the splits `k₁ + k₂ + k₃ = k`
range over triples in `Iic k`, filtered by the sum (all splits have `kᵢ ≤ k`); `c(k₁,k₂,k₃) = QD.splitCoeff γ k₁ k₂ k₃`.

* "All these identities hold for arbitrary positive denominators with `γ₀ = 1`": `QD.IsDenominatorSeq γ`.
* (i) The scalar identity ((6.13)) "`(x-y)^k/γ_{|k|} = ∑_{k₁+k₂+k₃=k} c(k₁,k₂,k₃) (x-x')^{k₁}/γ_{|k₁|}
  (x'-y')^{k₂}/γ_{|k₂|} (y'-y)^{k₃}/γ_{|k₃|}`": for all sites `x, x', y', y`, in `ℝ` (`QD.displacementMonomial`).
* (ii) "The product rule for three matrices follows by summing over the intermediate sites `x', y'`":
  `(ABC)^{(k)} = ∑ c(k₁,k₂,k₃) A^{(k₁)} B^{(k₂)} C^{(k₃)}`, for orbital matrices (`QD.orbDisplaceNorm`) and for site matrices
  (`QD.siteDisplaceNorm`) on a finite set of sites `Λ` (the cube of the standing assumptions is a special case).
* (iii) "A split with one index equal to `k` is pure and has coefficient one": `QD.IsPureSplit k₁ k₂ k₃ → c = 1`.
* (iv) "The multinomial theorem gives the same formula for every number of factors, in particular two": the two-factor rule
  `(AB)^{(k)} = ∑_{k₁+k₂=k} c(k₁,k₂,0) A^{(k₁)} B^{(k₂)}` (with `γ₀ = 1`, `c(k₁,k₂,0) = k!/(k₁!k₂!) γ_{|k₁|}γ_{|k₂|}/γ_{|k|}`
  is the
  two-factor coefficient), for orbital and site matrices. Difference: the formula for more than three factors is not stated
  (no use found: the uses in §7.2, proof of Lemma 8.20, proof of Lemma 11.4, proof of Lemma 13.6, §18.1 split products of two
  or three
  matrices).

Satisfiable and not vacuous: identities; `γ = 1` is a denominator sequence.

Uses: Lemma 13.6, Lemma 13.7, Lemma 13.5 (§13.2); also `dG^{(k)}` (§6.3), Lemma 8.20, Lemma 8.18,
Lemma 8.17 (§8).

Words of the paper's justification: multinomial theorem for `x - y = (x - x') + (x' - y') + (y' - y)` coordinatewise. -/
def Stmt : Prop :=
  ∀ γ : ℕ → ℝ, IsDenominatorSeq γ → ∀ k : Fin 3 → ℕ,
    let splits3 := ((Finset.Iic k ×ˢ Finset.Iic k ×ˢ Finset.Iic k).filter fun t => t.1 + t.2.1 + t.2.2 = k)
    let splits2 := ((Finset.Iic k ×ˢ Finset.Iic k).filter fun t => t.1 + t.2 = k)
    -- (i)
    (∀ x x' y' y : Fin 3 → ℤ,
      (displacementMonomial k (x - y) : ℝ) / γ (multiIndexAbs k) =
        ∑ t ∈ splits3, splitCoeff γ t.1 t.2.1 t.2.2 *
          ((displacementMonomial t.1 (x - x') : ℝ) / γ (multiIndexAbs t.1)) *
          ((displacementMonomial t.2.1 (x' - y') : ℝ) / γ (multiIndexAbs t.2.1)) *
          ((displacementMonomial t.2.2 (y' - y) : ℝ) / γ (multiIndexAbs t.2.2))) ∧
    -- (ii) and (iv)
    (∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (A B D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      orbDisplaceNorm γ k (A * B * D) =
          ∑ t ∈ splits3, (splitCoeff γ t.1 t.2.1 t.2.2 : ℂ) •
            (orbDisplaceNorm γ t.1 A * orbDisplaceNorm γ t.2.1 B * orbDisplaceNorm γ t.2.2 D) ∧
        orbDisplaceNorm γ k (A * B) =
          ∑ t ∈ splits2, (splitCoeff γ t.1 t.2 0 : ℂ) • (orbDisplaceNorm γ t.1 A * orbDisplaceNorm γ t.2 B)) ∧
    (∀ (Λ : Finset (Fin 3 → ℤ)) (A B D : Matrix Λ Λ ℂ),
      siteDisplaceNorm γ k (A * B * D) =
          ∑ t ∈ splits3, (splitCoeff γ t.1 t.2.1 t.2.2 : ℂ) •
            (siteDisplaceNorm γ t.1 A * siteDisplaceNorm γ t.2.1 B * siteDisplaceNorm γ t.2.2 D) ∧
        siteDisplaceNorm γ k (A * B) =
          ∑ t ∈ splits2, (splitCoeff γ t.1 t.2 0 : ℂ) • (siteDisplaceNorm γ t.1 A * siteDisplaceNorm γ t.2 B)) ∧
    -- (iii)
    ∀ k₁ k₂ k₃ : Fin 3 → ℕ, k₁ + k₂ + k₃ = k → IsPureSplit k₁ k₂ k₃ → splitCoeff γ k₁ k₂ k₃ = 1

end QD.M2SplitClaim
