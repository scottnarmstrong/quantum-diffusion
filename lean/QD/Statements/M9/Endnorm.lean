module

public import QD.Defs.M9.Event
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 14.2 (End-norm bound): the exact statement

-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.Endnorm

/-- **Lemma 14.2**.

Clause map (paper clause; Lean form; difference and reason):

*First assertion.*
* "Let `z` be an upper parameter or a real energy on a cube of side `n` at time `s`, with the shifted resolvent on its positive
  branch": `IsCubeOfSide Λ n`, a field `c` with (C3) and `S = walkMatrix c Λ` (standing), `H'` Hermitian, `0 ≤ s ≤ 1`,
  `z = E + iη`, `η ≥ 0`, and `g` the upper solution (`η > 0`) or the positive branch (`η = 0`), as in `QD.M1Inverse.Stmt`.
* "`v = Im g`, `Y = τX_s^{++}(z, z)S`": `τ = 1 - s`, `Y = τ • (twoRes G G * cplx S)`.
* "If `‖Y‖ ≤ 1/2`": `matOpNorm Y ≤ 1/2`.
* "`‖(Id - Y)⁻¹‖_{∞→∞} ≤ 1 + ⌈3log₂(n+1)⌉ max v/min v`": `IsUnit (1 - Y)` (the inverse is presupposed) and, written
  without division, for every `ϱ` with `v_x ≤ ϱ v_y` for all `x, y` (`max v/min v` is the least such `ϱ`; `v > 0` on the branch),
  `normInfInf (1 - Y)⁻¹ ≤ 1 + ⌈3 log₂(n+1)⌉ ϱ` (`[Nonempty Λ]`, true for a cube of side `n ≥ 1`).

*Second assertion.*
* "If `M` is sufficiently large": after the structural parameters (Σ, as in `QD.Induction.Stmt`; the proof uses
  `ν₀ ≤ 10^{-16}`, `n ≤ J^{B³}` and the bulk) and `C_G` (the same-sign bound of (G5) is `C_G M^{-0.43}`): `∃ M₀ ∀ M ≥ M₀`.
  The error bounds `𝖺, 𝖾` are arbitrary (they do not enter the proof).
* "`𝖦𝗈𝗈𝖽_J(H'; 𝔡; 𝖺, 𝖾)` holds for a datum `𝔡 = (Λ, E, 𝒢, Z)`": at a level `j` (`J = J_j`, the datum `QD.IsDatumAtLevel`), the
  unfolded `QD.Good` with its witnesses named: `H'` Hermitian of range one, `g` the positive branch at `E` with
  `QD.RegularClauses`, `gZ` upper solutions at `Z` with `QD.GoodClauses` (users destructure `QD.GoodAtLevel`).
* "`‖(Id - τX^{++}_{s_J}S)⁻¹‖_{∞→∞} < J^{0.001}` at `E` and at every parameter of `Z`": `IsUnit` and the strict bound at
  `G = G_{s_J}(E)` (from `g`) and at `G_z` (from `gZ z`), `τ = J^{-2}`.

Not vacuous: first assertion: a block-diagonal `H'` with small entries at `s = 0`; second: as `QD.Induction.Stmt`.

Uses: Lemma 14.20 (Step 2, "The repeated inverse bound follows from the first assertion"), Lemma 14.19 (proof, at the old
parameter), `M9EventClaim` (the repeated inverse bound, strict); outside §14 the strict bounds feed Proposition 12.1's hypotheses
"strict inequalities at `E`". Words of the proof: (5.5) of Lemma 5.4, `n³ + 1 ≤ (n+1)³`; the same-sign
reference bounded in the bulk (`0 ⪯ S ⪯ Id`); (G1) at `E`, (G5) at `Z`; crude bounds give `max v/min v ≤ J^{3ν₀/2}`. -/
def Stmt : Prop :=
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 0 < M → ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E η : ℝ, 0 ≤ η →
  ∀ g : Λ → ℂ,
    ((0 < η ∧ IsUpperSolution H' (walkMatrix c Λ) s ⟨E, η⟩ g) ∨
      (η = 0 ∧ IsPositiveBranch H' (walkMatrix c Λ) s E g)) →
    let S := walkMatrix c Λ
    let G := shiftedResolvent H' S s ⟨E, η⟩ g
    let Y : Matrix Λ Λ ℂ := ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)
    matOpNorm Y ≤ 1 / 2 →
    IsUnit (1 - Y) ∧
      ∀ ϱ : ℝ, (∀ x y, (g x).im ≤ ϱ * (g y).im) →
        normInfInf (1 - Y)⁻¹ ≤ 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * ϱ) ∧
  (∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ CG : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ] (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let s := timeOf J
    let τ : ℂ := ((tauOf J : ℝ) : ℂ)
  ∀ (aerr eerr : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ),
    H'.IsHermitian → IsRangeOne H' → IsPositiveBranch H' S s E g →
    RegularClauses S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG J E 𝒢 aerr eerr H' g →
    (∀ z ∈ Z, IsUpperSolution H' S s z (gZ z)) →
    GoodClauses S Cpr p.ν₀ Cemp p.q₀ CG J E 𝒢 Z H' g gZ →
    let G := shiftedResolvent H' S s (E : ℂ) g
    (IsUnit (1 - τ • (twoRes G G * cplx S)) ∧
      normInfInf (1 - τ • (twoRes G G * cplx S))⁻¹ < J ^ (0.001 : ℝ)) ∧
    ∀ z ∈ Z,
      let Gz := shiftedResolvent H' S s z (gZ z)
      IsUnit (1 - τ • (twoRes Gz Gz * cplx S)) ∧
        normInfInf (1 - τ • (twoRes Gz Gz * cplx S))⁻¹ < J ^ (0.001 : ℝ))

end QD.Endnorm
