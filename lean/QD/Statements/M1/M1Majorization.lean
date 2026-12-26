module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Lemma 5.7: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1Majorization

/-- **Lemma 5.7**.

Standing assumptions of §5 as in `QD.Stability.Stmt` (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`, `H'`
Hermitian). Parameters (§5.2): `|Im z₁| = |Im z₂| = η ≥ 0`; times `0 ≤ s ≤ s' ≤ 1`, `τ' = 1 - s'`, `δ = s' - s`.

Clause map (paper clause; Lean form; difference and reason):
* "For two solutions on the branches of Proposition 5.1, including their adjoints": for `i = 1, 2` a real part `Eᵢ`, a
  sign `upᵢ`, and the branch `gᵢ` at the upper parameter `Eᵢ + iη`: the upper solution if `η > 0`, the positive branch at `Eᵢ` if
  `η = 0` (which includes `s < 1`); `Rᵢ = G_s(Eᵢ + iη)`, and `Gᵢ = Rᵢ` for an upper parameter, `Gᵢ = Rᵢᴴ = G_s(Eᵢ - iη)` for a
  lower one (§3.1, §5.1). `X = X_s(z₁, z₂) = twoRes G₁ G₂`, `X₁ = X_s(z₁, z̄₁) = twoRes G₁ G₁ᴴ`,
  `X₂ = X_s(z̄₂, z₂) = twoRes G₂ᴴ G₂`.
* "and `η + τ' > 0`, the continuation exists": `Id - δXS`, `Id - δX₁S`, `Id - δX₂S` invertible (the last two are the instances
  `(z₁, z̄₁)`, `(z̄₂, z₂)` of the first, needed for the right side).
* "`|𝒴(z₁,z₂)ₓᵧ| ≤ √(𝒴(z₁,z̄₁)ₓᵧ 𝒴(z̄₂,z₂)ₓᵧ)`" ((5.23)): `‖𝒴 x y‖ ≤ √(Re 𝒴₁ x y · Re 𝒴₂ x y)`. Added
  conclusion: the entries of the conjugate-pair continuations `𝒴₁, 𝒴₂` are real and nonnegative (the paper's square root reads
  them so; they are sums of products of nonnegative entries in the proof).
* "For an upper parameter `z` with `η > 0`, at `s' = 1` both sums of `𝒴(z, z̄)` equal `Im g(z)/η`": for `s' = 1`, `η > 0`, the
  row and column sums of `𝒴₁` equal `Im g₁/η` (for `up₁ = true` this is `𝒴(z₁, z̄₁)`; for `up₁ = false`, `𝒴₁` is the transpose of
  `𝒴(z̄₁, z₁)`, whose sums are the same).

Uses: Lemma 14.12 ("The real pair is on the positive branch and `J₊^{-2} > 0`, so Lemma 5.7 gives the continuation to `s_{J₊}`"),
Lemma 18.6 ("apply Lemma 5.7 from `s_b`
to time one. By Cauchy–Schwarz in (5.23) each absolute row sum of `X̄₁` is at most the geometric mean of the
corresponding sums for the two conjugate pairs, which are `η⁻¹` times imaginary traces at `s_b`").

Not vacuous: two upper solutions exist (Proposition 5.1); `η > 0` or `s' < 1` is a nonempty range. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ η : ℝ, 0 ≤ η →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < η + (1 - s') →
  ∀ (E₁ E₂ : ℝ) (up₁ up₂ : Bool) (g₁ g₂ : Λ → ℂ),
    let S := walkMatrix c Λ
    let OnBranch : ℝ → (Λ → ℂ) → Prop := fun E g =>
      (0 < η ∧ IsUpperSolution H' S s ⟨E, η⟩ g) ∨ (η = 0 ∧ IsPositiveBranch H' S s E g)
    OnBranch E₁ g₁ → OnBranch E₂ g₂ →
    let R₁ := shiftedResolvent H' S s ⟨E₁, η⟩ g₁
    let R₂ := shiftedResolvent H' S s ⟨E₂, η⟩ g₂
    let G₁ := if up₁ then R₁ else R₁ᴴ
    let G₂ := if up₂ then R₂ else R₂ᴴ
    let δ : ℝ := s' - s
    let X := twoRes G₁ G₂
    let X₁ := twoRes G₁ G₁ᴴ
    let X₂ := twoRes G₂ᴴ G₂
    IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ IsUnit (1 - (δ : ℂ) • (X₁ * cplx S)) ∧
      IsUnit (1 - (δ : ℂ) • (X₂ * cplx S)) ∧
      let Y := continuation S δ X
      let Y₁ := continuation S δ X₁
      let Y₂ := continuation S δ X₂
      (∀ x y, (Y₁ x y).im = 0 ∧ 0 ≤ (Y₁ x y).re ∧ (Y₂ x y).im = 0 ∧ 0 ≤ (Y₂ x y).re) ∧
      (∀ x y, ‖Y x y‖ ≤ √((Y₁ x y).re * (Y₂ x y).re)) ∧
      (s' = 1 → 0 < η →
        (∀ x, ∑ y, Y₁ x y = (((g₁ x).im / η : ℝ) : ℂ)) ∧ ∀ x, ∑ y, Y₁ y x = (((g₁ x).im / η : ℝ) : ℂ))

end QD.M1Majorization
