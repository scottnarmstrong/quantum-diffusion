module

public import QD.Defs.M9.Event

/-!
# Claim `M9ChangeformsClaim` (changes of the forms under a change of parameter): the exact statement

The cell root mean square is assumed small (`≤ c₀`, `∃ c₀ > 0` after the constants).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9ChangeformsClaim

/-- **Claim `M9ChangeformsClaim`**, §14.13: "For the comparisons below, the same argument gives changes in
operator norm of at most `CJ^{-6}` in `ℱ, 𝒞` and in the expression for `𝒰` in (3.1), using the respective traces in the
transforms. Indeed the scalar coefficient in `T` changes by `O(J^{-8})`, the trace by `O(J^{-7})`, and (14.36) has bounded
factors. For a nearby mixed pair the compensating diagonal has norm `O(J^{-8})` since `|α_τ| ≤ CJ^{-8}` and the cell means of `v`
are bounded."

Clause map: "the same argument" (Lemma 14.19, and Proposition 12.1) is represented by its hypotheses and outputs: at
`s_J`, `τ = J^{-2}`, the positive branch `g` at a bulk `E` (`|E| ≤ E_b < 2`) and upper solutions `g₁, g₂` at `z₁, z₂` within
`C_par J^{-10}` of `E` (common height), with `‖gᵢ - g‖_∞ ≤ J^{-7}` ((12.1)), `‖X(z₁, z̄₂) - X⁺‖ ≤ J^{-5}`, the factor
bounds (14.11) (constant `C_fac`) at `E` and at the pair, and "the trace error on grid cells is `o_M(1)` in root mean
square" as `rmsDeviation Q g (msc E) ≤ c₀` on the cells of `𝒢`, with a threshold `c₀ > 0` chosen after
`c_*, E_b, C_par, C_fac` (the paper's `o_M(1)`; consumers meet it from (G2) for `M ≥ M₀`). This smallness gives `‖T⁰ - Id‖ ≤ 1/2`
(§14.1, proof of Lemma 14.16) and hence the bounded factors of (14.36) (proof of Lemma 14.18, §14.13), and it bounds the cell means of `v`.
A bound `≤ C_fac` would not suffice: with `T⁰ ≈ 0` off one site the factor of (14.36) has norm `≥ J⁹/√2`. Conclusions, with
`T', ℱ' = transfer S τ X(z₁,z̄₂), 𝒞' = comparisonC T' ℱ',
𝒰' = formU S τ T'` and the real forms `T⁰, ℱ⁰, 𝒞⁰, 𝒰⁰`: `‖ℱ' - ℱ⁰‖ + ‖𝒞' - 𝒞⁰‖ + ‖𝒰' - 𝒰⁰‖ ≤ CJ^{-6}`, and
`‖α_τ diag(T'ᵗ𝟙)‖ ≤ CJ^{-8}`. Constants `∀ c_* E_b C_par C_fac ∃ c₀ > 0, C, J₀ ∀ J ≥ J₀`. Not vacuous: `z₁ = z₂` near `E` with
the solutions of Proposition 12.1 and `g` close to `msc(E)` on cells. Uses: Lemma 14.20, `M9EventClaim` ((14.39)). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ Eb Cpar Cfac : ℝ, 0 ≤ Eb → Eb < 2 →
  ∃ c₀ C J₀ : ℝ, 0 < c₀ ∧ ∀ J : ℝ, J₀ ≤ J →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒢 : Finpartition Λ), H.IsHermitian →
  ∀ (E : ℝ) (z₁ z₂ : ℂ) (g g₁ g₂ : Λ → ℂ), |E| ≤ Eb →
    0 < z₁.im → z₁.im = z₂.im → ‖z₁ - E‖ ≤ Cpar * J ^ (-10 : ℝ) → ‖z₂ - E‖ ≤ Cpar * J ^ (-10 : ℝ) →
    let S := walkMatrix c Λ
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    IsPositiveBranch H S s E g → IsUpperSolution H S s z₁ g₁ → IsUpperSolution H S s z₂ g₂ →
    let G := shiftedResolvent H S s (E : ℂ) g
    let X' := twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ
    let T' := pairT 𝒬 s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) g₁ (fun x => conj (g₂ x))
    (∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ) ∧ ‖g₂ x - g x‖ ≤ J ^ (-7 : ℝ)) →
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ c₀) →
    matOpNorm (X' - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) →
    FactorBounds S τ Cfac (realT 𝒬 s E g) (twoRes G Gᴴ) (twoRes G G) →
    TransferFactorBounds S τ Cfac T' X' →
    matOpNorm (transfer S τ X' - transfer S τ (twoRes G Gᴴ)) +
        matOpNorm (comparisonC T' (transfer S τ X') - realC S 𝒬 s E g G) +
        matOpNorm (formU S τ T' - realU S 𝒬 s E g) ≤ C * J ^ (-6 : ℝ) ∧
    matOpNorm (alphaTau τ (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
        Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1)) ≤ C * J ^ (-8 : ℝ)

end QD.M9ChangeformsClaim
