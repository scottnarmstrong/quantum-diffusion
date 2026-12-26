module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lemma 5.2: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M1Ward

/-- **Lemma 5.2**.

Standing assumptions of §5 (§5 to §5.1) as in `QD.Stability.Stmt`: `0 < c_* ≤ 1/12`, `Λ` a box, `c` with (C3),
`S = walkMatrix c Λ`, `M ≥ 1`, `H'` Hermitian, `s ∈ [0,1]`, `τ = 1 - s`.

Clause map (paper clause; Lean form; difference and reason):
* "For every solution of (5.1)": `SolvesShifted H' S s z g` (invertibility and the trace equation; not only the branch).
* "with `η := Im z ≥ 0` and `η𝟙 + τ S Im g > 0`": `0 ≤ z.im`, `∀ x, 0 < z.im + τ (S Im g)ₓ`.
* "`Im G_s = G_s diag(η𝟙 + τ S Im g) G_s^* = G_s^* diag(η𝟙 + τ S Im g) G_s ≻ 0`": with `w = η𝟙 + τ S Im g` (complex-valued),
  `matImPart G = G * orbDiag w * Gᴴ`, `matImPart G = Gᴴ * orbDiag w * G`, `(matImPart G).PosDef`.
* "In particular, (5.3) holds also with `(X_s^+)ᵗ` in place of `X_s^+`": both orders are stated,
  `Im gₓ = ∑_y X⁺ₓᵧ w_y` and `Im gₓ = ∑_y X⁺ᵧₓ w_y` with `X⁺ = twoRes G Gᴴ` (the first is "taking the normalized trace at `x`" in the
  first product; the paper's "also" refers to (5.3) of Proposition 5.1, which this lemma proves for every such solution).

Uses: Proposition 5.1 (proof, 64: (5.3), `Im g > 0`, identification of the continuation);
Lemma 5.4 (both orders); Lemma 6.17 ((6.37) is this identity on a cube `Λᵢ`);
Lemma 5.7, Lemma 7.2, Lemma 14.17, Lemma 16.5, Lemma 17.3 (both orders of the Ward identity).

Not vacuous: satisfiable by the upper solution at `H' = 0`, `s = 0` (`g = msc(z)𝟙`, `ShiftedZeroClaim`); no junk value: `G` is
the inverse of an invertible matrix (`SolvesShifted`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ z : ℂ, 0 ≤ z.im →
  ∀ g : Λ → ℂ, SolvesShifted H' (walkMatrix c Λ) s z g →
    let S := walkMatrix c Λ
    let τ : ℝ := 1 - s
    let wr : Λ → ℝ := fun x => z.im + τ * (S *ᵥ fun y => (g y).im) x
    (∀ x, 0 < wr x) →
    let w : Λ → ℂ := fun x => ((wr x : ℝ) : ℂ)
    let G := shiftedResolvent H' S s z g
    matImPart G = G * orbDiag w * Gᴴ ∧ matImPart G = Gᴴ * orbDiag w * G ∧ (matImPart G).PosDef ∧
      (∀ x, (((g x).im : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ x y * w y) ∧
      (∀ x, (((g x).im : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ y x * w y)

end QD.M1Ward
