module

public import QD.Defs.M1.Walk

/-!
# Claim `M7aExpConjClaim` (exponential conjugation of a range-one inverse): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M7aExpConjClaim

/-- **Claim `M7aExpConjClaim`**, proof of Lemma 11.2 (inside the proof of Lemma 11.2; also used at
the proof of Lemma 11.3 in Lemma 11.3, and the proof of Proposition 12.3).

"Outside, each initial block is bounded by `2RJ² exp(-c|x-y|_∞/(1+R²J²))`. Indeed, conjugation of the inverse by an exponential of
the distance from `y` with slope `c/(1+R²J²)` changes it by at most `1/(2RJ²)`, whereas `‖G_{s_J}‖ ≤ RJ²`."

Clause map (paper clause; Lean form; difference and reason):

* "the inverse" `G_{s_J}⁻¹ = H' - z - τ diag(S g)` is a range-one orbital matrix `Z` (`IsRangeOne`: blocks vanish off the diagonal
  and the nearest-neighbour bonds) whose off-diagonal part `Z - ∑ₓ PₓZPₓ` has norm at most `b₁` (`R` there, by the crude bound on
  blocks of the input), and `‖Z⁻¹‖ ≤ b₂` (`RJ²` there). General `b₁, b₂` is the reading: the argument uses only these two
  quantities, and the constant `c` is absolute.
* "conjugation by an exponential of the distance from `y` with slope `ℓ = c/(1+b₁b₂)` changes it by at most `1/(2b₂)`":
  `D = diag(exp(ℓ |x - y₀|_∞))`, `‖D Z D⁻¹ - Z‖ ≤ 1/(2 b₂)` (`D⁻¹` written out as the diagonal of `exp(-ℓ|x - y₀|_∞)`).
* "each block is bounded by `2b₂ exp(-c|x-y|_∞/(1+b₁b₂))`": `‖(Z⁻¹)_{x y₀}‖ ≤ 2b₂ exp(-c |x-y₀|_∞/(1+b₁b₂))`, and the same for
  `(Z⁻¹)_{y₀ x}` (conjugating with the distance from `y₀` bounds both the column and the row through `y₀`).

Uses: Lemma 11.2 (b₁ = R, b₂ = RJ²), Lemma 11.3 step 3 (Proposition 12.4 and its proof), Proposition 12.3.
Near-duplicate of the first clause of Lemma 6.14 (per-block off-diagonal hypothesis there).

Not vacuous: `Z = 1`, `b₁ = 0`, `b₂ = 1`.

Words of the proof: `‖DZD⁻¹ - Z‖ ≤ (e^ℓ - 1)·‖Z - ∑PZP‖` for range one, then the Neumann series `‖(DZD⁻¹)⁻¹‖ ≤ 2b₂`. -/
def Stmt : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → IsRangeOne Z → 0 ≤ b₁ → 0 < b₂ →
      matOpNorm (Z - Matrix.of fun p q => if p.1 = q.1 then Z p q else 0) ≤ b₁ →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ y₀ : Λ,
        let ℓ := c / (1 + b₁ * b₂)
        let D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (ℓ * supDist p.1.1 y₀.1) : ℝ) : ℂ)
        let D' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
          Matrix.diagonal fun p => ((Real.exp (-(ℓ * supDist p.1.1 y₀.1)) : ℝ) : ℂ)
        matOpNorm (D * Z * D' - Z) ≤ 1 / (2 * b₂) ∧
        ∀ x : Λ,
          matOpNorm (block Z⁻¹ x y₀) ≤ 2 * b₂ * Real.exp (-(c * supDist x.1 y₀.1) / (1 + b₁ * b₂)) ∧
          matOpNorm (block Z⁻¹ y₀ x) ≤ 2 * b₂ * Real.exp (-(c * supDist x.1 y₀.1) / (1 + b₁ * b₂))

end QD.M7aExpConjClaim
