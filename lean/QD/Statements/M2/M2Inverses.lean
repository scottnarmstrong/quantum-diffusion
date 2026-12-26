module

public import QD.Defs.M2.Localization

/-!
# Lemma 6.14 (Two estimates for inverses): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2Inverses

/-- **Lemma 6.14**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `Z` be an invertible block matrix": `Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ`, `IsUnit Z`; blocks `QD.block Z x y`, block
  norms `QD.matOpNorm` on `Fin M`, `‖Z‖` = `QD.matOpNorm`. `Λ` is any finite set of sites (the cube of the standing assumptions
  is a special case; the proof uses only the bounded degree of `ℤ³`, and the uses proof of Lemma 8.15, proof of Proposition
  15.1, proof of Lemma 16.7 apply it on
  cubes and on sets of sites of `ℤ³`). No (C3) or spectral hypotheses: the lemma is about a general block matrix.
* ((6.32)) "If it has range one with off-diagonal blocks of norm at most `b₁` and `‖Z^{-1}‖ ≤ b₂`, then with an
  absolute `c > 0`, `‖(Z^{-1})_{xy}‖ ≤ 2b₂ exp(-c|x-y|_∞/(1 + b₁b₂))`": range one in the `ℓ^∞` sense (`QD.OrbHasRange 1`);
  `‖block Z x y‖ ≤ b₁` for `x ≠ y`; `‖Z⁻¹‖ ≤ b₂`; `∃ c > 0` first (absolute).
  `b₁ ≥ 0` (a norm bound); `b₂` is then positive automatically when `Λ × Fin M` is nonempty.
* ((6.33)) "If `‖Z‖ + ‖Z^{-1}‖ ≤ C₁` and `‖Z - Z_b‖ ≤ ε` for a matrix `Z_b` of range `b`, then for `ε` sufficiently
  small and `k ≥ 1`, `‖Z^{-1} - β₀ ∑_{j<k}(Id - β₀Z_b^*Z_b)^j Z_b^*‖ ≤ C(ε + e^{-ck})`, with `β₀, c, C > 0` and the smallness
  threshold depending only on `C₁`": `∀ C₁ ∃ β₀ c C ε₀ > 0`, then `∀ ε ∈ [0, ε₀]`, `∀ k ≥ 1`, `∀ b ≥ 0`, `∀ Z Z_b` with
  `QD.OrbHasRange b Z_b`; the polynomial is
  `QD.polyInverse β₀ k Z_b` (`β₀` real positive, cast to `ℂ`).
* "The polynomial has range at most `(2k+1)b`": `QD.OrbHasRange ((2k+1)b) (QD.polyInverse β₀ k Z_b)`, a conclusion.

Satisfiable and not vacuous: `Z = 1` (range zero, `b₁ = 0`, `b₂ = 1`); `Z = Z_b = 1`, `C₁ = 2`, `ε = 0`; the inverse is the true
inverse (`IsUnit Z` is a hypothesis), the polynomial has no junk value.

Uses: Lemma 6.17 ((6.32) for `Ĝ`, `G_{Λ₁}`), Lemma 7.10 ((6.33) with
the width), Lemma 16.7 ((6.32)), Lemma 8.15 ((8.23)), Proposition 15.1.

Words of the paper's proof: conjugation by `exp(λ|x-y|_∞)`, bounded degree, `λ = c/(1 + b₁b₂)`; resolvent identity to pass from
`Z` to `Z_b`, spectrum of `Z_b^*Z_b` in a compact subinterval of `(0,∞)`, geometric series, ranges add in products. -/
def Stmt : Prop :=
  (∃ c : ℝ, 0 < c ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → OrbHasRange 1 Z → 0 ≤ b₁ → (∀ x y : Λ, x ≠ y → matOpNorm (block Z x y) ≤ b₁) →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ x y : Λ, matOpNorm (block Z⁻¹ x y) ≤ 2 * b₂ * Real.exp (-(c * supDist x.1 y.1) / (1 + b₁ * b₂))) ∧
  ∀ C₁ : ℝ, 0 < C₁ → ∃ β₀ c C ε₀ : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z Zb : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      IsUnit Z → matOpNorm Z + matOpNorm Z⁻¹ ≤ C₁ → OrbHasRange b Zb → matOpNorm (Z - Zb) ≤ ε →
      matOpNorm (Z⁻¹ - polyInverse (β₀ : ℂ) k Zb) ≤ C * (ε + Real.exp (-(c * k))) ∧
        OrbHasRange ((2 * k + 1) * b) (polyInverse (β₀ : ℂ) k Zb)

end QD.M2Inverses
