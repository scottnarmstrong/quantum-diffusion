module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Data

/-!
# Claim `M4InputsClaim`: the exact statement

Source: §8.3.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4InputsClaim

/-- **Claim `M4InputsClaim`**, §8.3 (the first two items of Section 8.3).

Clause map (paper clause; Lean form):
* "By (5.12), if `h ≤ n`, every column of `K⁺_s` has Euclidean norm at most `C√h`": columns (and rows) of
  `QD.walkKernel S s m (starRingEnd ℂ m)`.
* "with at most `7n³M²` independent real Brownian motions": `card (CubeDirection Λ M) ≤ 7n³M²`.
* "the last two estimates in (8.9) give (6.17) for sufficiently small `ε₂`": `‖X⁺‖ ≤ 4h²`, `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`
  (`ε₂ ≤ ε₂₀(I, c_*)`) give the invertibility and `‖𝓘‖ + τ‖X⁺‖ ≤ C₀` in the form of `QD.M2Bracket.Stmt`, at a resolvent on the branch.
* "In a nonzero displacement the site blocks of `V'_ι` vanish and the monomial multiplying a bond block has absolute value at most
  one": `V'_ι = QD.modDirection`; `|k| > 0`.
* "We use (6.5) for `G` and (6.18) for its noise directions" and the Brownian differential between corrections are uses of
  Lemma 6.1, Lemma 6.5 and Definition 8.1, not new assertions.

Uses: Lemma 13.10, Lemma 8.20, Lemma 8.19, Lemma 8.17, Lemma 8.18, Proposition 8.11. Not vacuous: `s = 1` gives `𝓘 = Id`.
Words of the proof: (5.12); counting sites, site pairs and bonds; `M2GapClaim`; nearest-neighbour bonds. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C C₀ ε₂₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 0 < ε₂₀ ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let h := heightLength (1 - s) η
    -- (5.12) for `K⁺_s`
    (h ≤ n → ∀ y : Λ, √(∑ x, ‖walkKernel S s m (starRingEnd ℂ m) x y‖ ^ 2) ≤ C * √h ∧
      √(∑ x, ‖walkKernel S s m (starRingEnd ℂ m) y x‖ ^ 2) ≤ C * √h) ∧
    -- at most `7n³M²` directions
    (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 7 * (n : ℝ) ^ 3 * (M : ℝ) ^ 2 ∧
    -- the last two estimates of (8.9) give (6.17)
    (∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian → M4.IsStabilityBranch H' S s z g →
      let G := shiftedResolvent H' S s z g
      ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
      matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 → matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * h ^ 2 →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
        matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ C₀ ∧
      -- in a nonzero displacement the site blocks of `V'_ι` vanish and bond monomials are at most one
      ∀ (ι : CubeDirection Λ M) (k : Fin 3 → ℕ), 0 < multiIndexAbs k →
        let V := modDirection S s G (direction S ι)
        (∀ x, block (orbDisplace k V) x x = 0) ∧
        ∀ x y, block V x y ≠ 0 → |(displacementMonomial k (x.1 - y.1) : ℝ)| ≤ 1)

end QD.M4InputsClaim
