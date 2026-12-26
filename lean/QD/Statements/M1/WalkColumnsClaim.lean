module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Text claim `WalkColumnsClaim` (column lower bound; (5.15)): the exact statement

Source: §5.2.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.WalkColumnsClaim

/-- **Text claim `WalkColumnsClaim`**, §5.2.

Setting as in `QD.M1Walk.Stmt` (box of aspect bound `A` and side bound `n`, (C3), `I = [a, b]`, the factor `C₀` of `h ≤ C₀ n`);
constants `c, C` depend on `c_*, I, A, C₀`.

Clause map (paper clause; Lean form; difference and reason):
* "For the conjugate pair, `K_s^+ 𝟙 = (|msc(z)|^{-2} - s)⁻¹ 𝟙`": `K⁺ *ᵥ 𝟙 = (‖m‖⁻² - s)⁻¹ • 𝟙`, `m = msc(z)`, `z = E + iη`,
  with `τ + η > 0`.
* "Every column therefore has Euclidean norm at least `c h² n^{-3/2}`, which explains the restriction on `h` in (5.12)":
  for every `h`, without `h ≤ C₀ n` (the paper does not assume it; for `h ≫ n` the bound exceeds `√h`, which is why
  (5.12) needs the restriction). True as printed: the column sum is `(‖m‖⁻² - s)⁻¹ = (η/|Im m| + τ)⁻¹ ≥ c h²` and
  `|Λ| ≤ n³` (Cauchy–Schwarz). Repaired (B1).
* "Let `ε ≥ 0`, `h ≤ Cn` and let `X` be a site matrix with `‖X - K_s‖ ≤ εh²`. For every site vector `f`,
  `max{|fᵗXSf|, |fᵗXᵗSf|} ≤ C√h ‖f‖₁‖f‖₂ + εh²‖f‖₂²`" ((5.15) ): for either choice of signs (`K_s` of
  (5.6), as in (5.12)), complex `f`, bilinear forms without conjugation (the paper's `fᵗ`); `‖f‖₁ = ∑|fₓ|`,
  `‖f‖₂ = (∑|fₓ|²)^{1/2}`.

Uses: none recorded (not below a main theorem); the claim explains the restriction `h ≤ Cn` and is the form of the
reference term in the fourth-power estimate.

Not vacuous: hypotheses as in Lemma 5.5; `X = K_s`, `ε = 0` is admissible. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ A : ℝ, 1 ≤ A →
  ∀ C₀ : ℝ, 0 < C₀ →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), ∀ lo hi : Fin 3 → ℤ, ∀ n : ℕ,
    lo ≤ hi → Λ = box lo hi → (∀ i, boxSide lo hi i ≤ n) → (∀ i, (n : ℝ) ≤ A * boxSide lo hi i) →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    let S := walkMatrix cf Λ
    -- the conjugate pair
    (∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (1 - s) + η →
      let m₁ : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
      let m₂ : ℂ := if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)
      let K := walkKernel S s m₁ m₂
      let h : ℝ := heightLength (1 - s) η
      K *ᵥ (fun _ => (1 : ℂ)) = (fun _ => (((‖m₁‖ ^ 2)⁻¹ - s : ℝ) : ℂ)⁻¹) ∧
      (∀ y : Λ, c * h ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ √(∑ x, ‖K x y‖ ^ 2))) ∧
    -- (5.15), either choice of signs
    (∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ up₁ up₂ : Bool,
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (1 - s) + η →
      let z₁ : ℂ := ⟨E₁, if up₁ then η else -η⟩
      let z₂ : ℂ := ⟨E₂, if up₂ then η else -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else if up₁ then mscBoundary E₁ else conj (mscBoundary E₁)
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else if up₂ then mscBoundary E₂ else conj (mscBoundary E₂)
      let K := walkKernel S s m₁ m₂
      let h : ℝ := heightLength (1 - s) η
      h ≤ C₀ * n →
      ∀ ε : ℝ, 0 ≤ ε → ∀ X : Matrix Λ Λ ℂ, matOpNorm (X - K) ≤ ε * h ^ 2 → ∀ f : Λ → ℂ,
        let n1 : ℝ := ∑ x, ‖f x‖
        let n2 : ℝ := √(∑ x, ‖f x‖ ^ 2)
        max ‖f ⬝ᵥ ((X * cplx S) *ᵥ f)‖ ‖f ⬝ᵥ ((Xᵀ * cplx S) *ᵥ f)‖ ≤
          C * √h * n1 * n2 + ε * h ^ 2 * n2 ^ 2)

end QD.WalkColumnsClaim
