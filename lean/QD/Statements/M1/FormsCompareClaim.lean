module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `FormsCompareClaim` ((5.47), (5.48)): the exact statement

Source: §5.8.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.FormsCompareClaim

/-- **Text claim `FormsCompareClaim`**, §5.8.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`); `Δ = 0`, `τ > 0`. Constant `C`:
`∀ c_*, ∃ C`.

Reading. As in `QD.M1Variational.Stmt`: the transforms `T, T̃` are any real matrices (complex matrices with real entries) within
`1/4` of `Id`, which is what the claim uses ("For two transforms `T, T̃` within `1/4` of `Id`"); the users have the transforms of
real conjugate pairs on a grid (Corollary 5.12, Lemma 5.14) and of sliding averages (Proposition 12.3).

Clause map (paper clause; Lean form; difference and reason):
* (5.47): "`𝒰_τ ⪯ (1 + C‖[T]‖)𝒰̃_τ`, `‖[𝒰_τ]‖_τ ≤ C‖[T]‖`, and the reverse comparison": `𝒰 = refU S τ T`,
  `𝒰̃ = refU S τ T̃`, `[T] = T - T̃`; `PosSemidef` of `(1 + C‖[T]‖)𝒰̃ - 𝒰` and of `(1 + C‖[T]‖)𝒰 - 𝒰̃`;
  `relNorm ℰ_τ (𝒰 - 𝒰̃) ≤ C‖[T]‖` with `ℰ_τ = energyForm S τ 0`.
* (5.48): "whenever both transfers are defined, `ε̃(τ) ≤ (1 + C‖[T]‖)ε(τ) + C‖[𝒞_τ]‖_τ + C‖[T]‖`": for every two complex
  site matrices `X, X̃` with `Id + τX(Id - S)`, `Id + τX̃(Id - S)` invertible, `ε = relError S τ T X`, `ε̃ = relError S τ T̃ X̃`,
  `[𝒞_τ] = comparisonC T 𝓕(X) - comparisonC T̃ 𝓕(X̃)`. The claim is stated for general `X, X̃` (it is the triangle inequality,
  §5.8, and uses no property of the data); the users apply it to real conjugate pairs.

Uses: Corollary 5.12 ("(5.48) gives `ε_j ≤ ε_j^- + Cδ_j`"), Lemma 5.14 ((5.47) at
`τ'`), Proposition 12.3.

Not vacuous: `T = T̃ = Id`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ C : ℝ, 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ τ : ℝ, 0 < τ →
  ∀ T T' : Matrix Λ Λ ℂ, (∀ x y, (T x y).im = 0) → (∀ x y, (T' x y).im = 0) →
    matOpNorm (T - 1) ≤ 1 / 4 → matOpNorm (T' - 1) ≤ 1 / 4 →
    let S := walkMatrix c Λ
    let U := refU S τ T
    let U' := refU S τ T'
    let dT : ℝ := matOpNorm (T - T')
    (((1 + C * dT : ℝ) : ℂ) • U' - U).PosSemidef ∧ (((1 + C * dT : ℝ) : ℂ) • U - U').PosSemidef ∧
      relNorm (energyForm S τ 0) (U - U') ≤ ENNReal.ofReal (C * dT) ∧
      ∀ X X' : Matrix Λ Λ ℂ, IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) → IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx S))) →
        relError S τ T' X' ≤
          ENNReal.ofReal (1 + C * dT) * relError S τ T X +
            ENNReal.ofReal C * relNorm (energyForm S τ 0)
              (comparisonC T (transfer S τ X) - comparisonC T' (transfer S τ X')) +
            ENNReal.ofReal (C * dT)

end QD.FormsCompareClaim
