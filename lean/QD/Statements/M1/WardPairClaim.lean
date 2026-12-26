module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Text claim `WardPairClaim` ((5.19) and the reference pair): the exact statement

Source: §5.4.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.WardPairClaim

/-- **Text claim `WardPairClaim`**, §5.4.

Standing assumptions of §5 as in `QD.Stability.Stmt` (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`, `H'`
Hermitian, `s ∈ [0, 1]`, `τ = 1 - s`).

Clause map (paper clause; Lean form; difference and reason):
* "For opposite signs take the upper parameter first …, `v := (g(z₁) - g(z₂))/(2i)`. For `X = X_s(z₁, z₂)` the two orders of the
  resolvent identity give `X(Δ𝟙 + τSv) = Xᵗ(Δ𝟙 + τSv) = v`": for every two solutions `g₁, g₂` of (5.1) at
  `z₁, z₂` (same `H'`, `s`), `WardPair S τ Δ v X` with `Δ = specGap z₁ z₂`, `v = traceGap g₁ g₂`, `X = twoRes G₁ G₂`.
  Difference: stated for every two parameters and solutions, not only for opposite signs on the branches: the proof
  ("`G_s(z₂)⁻¹ - G_s(z₁)⁻¹ = 2i diag(Δ𝟙 + τSv)`") is an identity of the equation; the paper's case is the instance `z₁` upper,
  `z₂` lower with `G_s(z₂) = G_s(z̄₂)^*` (the solution at `z₂` with trace `conj g(z̄₂)`). At a real conjugate pair both parameters
  are `E` (`Δ = 0`) and the second solution is `conj g`.
* "When interchanging the parameters we transpose `X` and keep the differences `Δ, v, v_*` in the upper-first order":
  `twoRes G₂ G₁ = (twoRes G₁ G₂)ᵀ`.
* "The reference pair `(v_*𝟙, K_s)` satisfies (5.19) since `λ = 1 + Δ/v_*`": for bulk opposite-sign parameters
  `z₁ = E₁ + iη`, `z₂ = E₂ - iη` (`|E₁|, |E₂| < 2`, `η ∈ [0, 1]`, semicircle values as in `QD.WalkScalarClaim.Stmt`) with
  `|Δ| + τ > 0`: `v_* ≠ 0`, `λ = 1 + Δ/v_*`, `λ - sS` invertible (added: `K_s` is a genuine inverse), and
  `WardPair S τ Δ (v_*𝟙) K_s`.

Uses: Lemma 5.8, Lemma 5.7, Lemma 5.17, Proposition 5.9 (the Ward pair of the data and of the
reference), Lemma 6.16 ("Let `(v, X)` satisfy (5.19)").

Not vacuous: two upper solutions exist by Proposition 5.1; the reference clause is read where `λ - sS` is invertible (asserted).
-/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    let S := walkMatrix c Λ
    let τ : ℝ := 1 - s
    -- the data
    (∀ M : ℕ, 0 < M → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
      ∀ (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ), SolvesShifted H' S s z₁ g₁ → SolvesShifted H' S s z₂ g₂ →
        let G₁ := shiftedResolvent H' S s z₁ g₁
        let G₂ := shiftedResolvent H' S s z₂ g₂
        WardPair S τ (specGap z₁ z₂) (traceGap g₁ g₂) (twoRes G₁ G₂) ∧ twoRes G₂ G₁ = (twoRes G₁ G₂)ᵀ) ∧
    -- the reference pair
    (∀ E₁ E₂ η : ℝ, -2 < E₁ → E₁ < 2 → -2 < E₂ → E₂ < 2 → 0 ≤ η → η ≤ 1 →
      let z₁ : ℂ := ⟨E₁, η⟩
      let z₂ : ℂ := ⟨E₂, -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
      let Δ : ℂ := specGap z₁ z₂
      let vs : ℂ := vStarPair m₁ m₂
      0 < ‖Δ‖ + τ →
      vs ≠ 0 ∧ walkLambda m₁ m₂ = 1 + Δ / vs ∧
        IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
        WardPair S τ Δ (fun _ => vs) (walkKernel S s m₁ m₂))

end QD.WardPairClaim
