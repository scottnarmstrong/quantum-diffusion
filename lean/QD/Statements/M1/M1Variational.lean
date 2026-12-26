module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lemma 5.11: the exact statement

  
(with (5.46) ); the objects §5.6.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M1Variational

/-- **Lemma 5.11**.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`); "throughout this subsection `Δ = 0` and
`τ > 0`" (§5.8). Constants: none (the bounds have explicit constants).

Reading. "For a real conjugate pair": the objects are `𝒰_τ = refU S τ T` and `ℰ_τ = energyForm S τ 0`; they depend on the pair
only through the transform `T = Id + diag(v/v_* - 𝟙)𝒬`, a real invertible matrix (§5.6). The statement is made for
every real invertible `T` (complex matrix with real entries, `IsUnit T`): "This conclusion holds for any real invertible transform
of this form", and the proof uses only that `T` is real and invertible. The users need it so: sliding averages
(Lemma 16.5; Lemma 17.3 ), general `Ψ` (Lemma 14.11/Lemma 14.15, §14.10,
538: "`𝒰` is the minimum in (5.46) with `Ψ = 𝒫`").

Clause map (paper clause; Lean form; difference and reason):
* (5.44): "`⟨f, 𝒰_τ f⟩ = min_w {‖T(f - w)‖² + τ⁻¹⟨w, (Id - S)w⟩}`" for every real `f`: there is a minimizer `w` of
  `generalMinObjective S τ (TᵗT) f` (`IsGeneralMinimizer`; `‖T(f-w)‖² = ⟨f-w, TᵗT(f-w)⟩`), and `⟨f, 𝒰_τ f⟩` equals its value.
* (5.45): "if `‖T - Id‖ ≤ 1`, `(1 - ‖T - Id‖)²ℰ_τ ⪯ 𝒰_τ ⪯ (1 + ‖T - Id‖)²ℰ_τ`. The upper bound holds without the
  restriction": Loewner order as `PosSemidef` of the differences.
* Added conclusions:
  - (5.46) (proof, proof of Lemma 14.14): for every real symmetric
    positive definite `Ψ`: `Id - S + τΨ` invertible, `generalMinimizer S τ Ψ f` is the unique minimizer, and the minimum is
    `⟨f, generalMinForm S τ Ψ f⟩`. Used by Lemma 14.11 (§14.8, `Ψ = Id`), Lemma 14.15 (`Ψ = 𝒫`),
    Lemma 16.5 (`Ψ = Id`).
  - `Id - S + τTᵗT` is invertible and `refU S τ T = formU S τ T` (`𝒰` of §5 equals `𝒰` of §3, §3.1), from "factor
    `Id - S + τΨ = Tᵗ(𝒦 + τ)T`" (§3.5).
  - `𝒰_τ` is symmetric (`𝒰ᵀ = 𝒰`), positive semidefinite, and `𝒰_τ𝟙 = 0` (" `𝒰_τ` has kernel the constants"; §14.16:
    "`𝒰𝟙 = 0` by (5.44) with `f = w = 𝟙`"); the paper's relative norm `‖·‖_{𝒰_τ}` is read for such forms.

Uses: Corollary 5.12, Lemma 5.13, Lemma 5.14, Lemma 14.11, Lemma 14.20, Lemma 14.23,
Lemma 14.22, Lemma 14.12, Lemma 14.14 (proof of Lemma 14.20: `‖f‖² ≤ CJ^{0.1}fᵗ𝒰f` by
(5.45)), Lemma 16.5, Lemma 17.3, Proposition 17.1.

Not vacuous: `T = Id` (then `𝒰_τ = ℰ_τ`), `Ψ = Id`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ τ : ℝ, 0 < τ →
    let S := walkMatrix c Λ
    let cv : (Λ → ℝ) → Λ → ℂ := fun f x => (f x : ℂ)
    -- (5.46)
    (∀ Ψ : Matrix Λ Λ ℝ, Ψ.PosDef →
      IsUnit (1 - S + τ • Ψ) ∧
      ∀ f : Λ → ℝ, IsGeneralMinimizer S τ Ψ f (generalMinimizer S τ Ψ f) ∧
        (∀ w, IsGeneralMinimizer S τ Ψ f w → w = generalMinimizer S τ Ψ f) ∧
        ((generalMinObjective S τ Ψ f (generalMinimizer S τ Ψ f) : ℝ) : ℂ) =
          cv f ⬝ᵥ (generalMinForm S τ (cplx Ψ) *ᵥ cv f)) ∧
    -- real invertible transforms
    ∀ T : Matrix Λ Λ ℂ, (∀ x y, (T x y).im = 0) → IsUnit T →
      let TR : Matrix Λ Λ ℝ := T.map Complex.re
      let U := refU S τ T
      let ℰ := energyForm S τ 0
      let d : ℝ := matOpNorm (T - 1)
      IsUnit (1 - cplx S + (τ : ℂ) • (Tᵀ * T)) ∧ U = formU S τ T ∧
      Uᵀ = U ∧ U.PosSemidef ∧ U *ᵥ (fun _ => 1) = 0 ∧
      -- (5.44)
      (∀ f : Λ → ℝ, ∃ w : Λ → ℝ, IsGeneralMinimizer S τ (TRᵀ * TR) f w ∧
        cv f ⬝ᵥ (U *ᵥ cv f) = ((generalMinObjective S τ (TRᵀ * TR) f w : ℝ) : ℂ)) ∧
      -- (5.45)
      (((1 + d) ^ 2 : ℝ) • ℰ - U).PosSemidef ∧
      (d ≤ 1 → (U - ((1 - d) ^ 2 : ℝ) • ℰ).PosSemidef)

end QD.M1Variational
