module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `EnergyFormClaim` (the relative norm and the energy `ℰ_τ`): the exact statement

Source: §5.5.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.EnergyFormClaim

/-- **Text claim `EnergyFormClaim`**, §5.5.

Clause map (paper clause; Lean form; difference and reason):
* "For a real symmetric positive semidefinite matrix `Φ`, … This norm is finite precisely when `Y` and `Yᵗ` annihilate `ker Φ`.
  It then equals `‖Φ^{-1/2}YΦ^{-1/2}‖`, where inverse powers of a nonnegative form act on the orthogonal complement of its kernel
  and are extended by zero on the kernel": for real `Φ` with `Φᵀ = Φ` and `cplx Φ ⪰ 0`, and complex `Y`:
  `relNorm (cplx Φ) Y < ∞ ↔ ∀ f ∈ ker Φ (complex), Yf = 0 ∧ Yᵀf = 0`, and then
  `relNorm (cplx Φ) Y = ‖P Y P‖` with `P = cfc (u ↦ u^{-1/2}) (cplx Φ)` (Lean's `0^{-1/2} = 0` is the extension by zero).
  Stated on every site index `Λ` (no box or walk is involved).
* "At `Δ = 0`, finiteness requires both row and column sums to vanish": for the walk of a box under (C3) and `τ > 0`,
  `relNorm ℰ_{τ,0} Y < ∞ ↔ HasZeroSums Y` (the kernel of `ℰ_{τ,0}` is the constants; the walk of a box is irreducible).
* (5.27) and its properties: for `a ≥ 0`, `τ ≥ 0`, `a + τ > 0`: the inverse in
  `ℰ_{τ,a} = energyForm S τ a` exists (added: `energyForm` is read only there); `ℰ_{τ,a}` is Hermitian with
  `(a/(a+τ)) Id ⪯ ℰ_{τ,a} ⪯ Id` (the eigenvalue `(u+a)/(u+a+τ)`; the lower bound is used in the proof of Lemma 5.8,
  and the proof of Lemma 14.23); it increases with `a` (Lemma 14.10, "It increases with `|Δ|`") and decreases with `τ` (`ℰ_τ ⪯ ℰ_τ'`
  for `τ' ≤ τ` ).
* The floor (5.30), the comparison `ℰ_τ' ⪯ 4ℰ_τ` and the norms (5.31) are the `M1FloorClaim`
  (`QD.M1FloorClaim.Stmt`) and `M1NormsClaim` (`QD.M1NormsClaim.Stmt`), which are separate statements; they are not
  repeated here.

Uses: Proposition 5.9, Corollary 6.11, Lemma 6.15, Lemma 14.13; §6.6 (the relative norm
`‖·‖_ℰ`: "When they are in the kernel, finiteness of the relative norm requires both sums of `Z` to vanish").

Not vacuous: `Φ = Id`, `Y` arbitrary; any box and `τ = 1`. -/
def Stmt : Prop :=
  -- the relative norm of a real symmetric nonnegative form
  (∀ Λ : Finset (Fin 3 → ℤ), ∀ Φ : Matrix Λ Λ ℝ, Φᵀ = Φ → (cplx Φ).PosSemidef → ∀ Y : Matrix Λ Λ ℂ,
    (relNorm (cplx Φ) Y < ⊤ ↔ ∀ f : Λ → ℂ, cplx Φ *ᵥ f = 0 → Y *ᵥ f = 0 ∧ Yᵀ *ᵥ f = 0) ∧
    (relNorm (cplx Φ) Y < ⊤ →
      let P := cfc (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (cplx Φ)
      relNorm (cplx Φ) Y = ENNReal.ofReal (matOpNorm (P * Y * P)))) ∧
  -- the energy of the walk
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let S := walkMatrix c Λ
    (∀ τ : ℝ, 0 < τ → ∀ Y : Matrix Λ Λ ℂ, relNorm (energyForm S τ 0) Y < ⊤ ↔ HasZeroSums Y) ∧
    ∀ τ a : ℝ, 0 ≤ τ → 0 ≤ a → 0 < a + τ →
      let ℰ := energyForm S τ a
      IsUnit (1 - cplx S + ((a + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)) ∧ ℰ.IsHermitian ∧
        (ℰ - ((a / (a + τ) : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)).PosSemidef ∧ (1 - ℰ).PosSemidef ∧
        (∀ a' : ℝ, a ≤ a' → (energyForm S τ a' - ℰ).PosSemidef) ∧
        (∀ τ' : ℝ, 0 ≤ τ' → τ' ≤ τ → 0 < a + τ' → (energyForm S τ' a - ℰ).PosSemidef))

end QD.EnergyFormClaim
