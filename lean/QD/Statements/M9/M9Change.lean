module

public import QD.Defs.M9.Event
public import QD.Defs.M4.Setting

/-!
# Lemma 14.19 (changes of spectral parameter): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Change

/-- **Lemma 14.19** (setting §14.13 ).

Clause map (paper clause; Lean form; difference and reason):

* Deterministic. Prefix Σ (for `B, γ₁, γ₄, q_mid`); the
  "fixed factors" `C₁`, the constant `C_par` of "within `CJ^{-10}`", the precision `N`: `∀ C₁ C_par N`, then `∃ N₀ C₂`
  ("`N₀` sufficiently large for the desired precision `N`"; `C₂` the fixed factor of the conclusion); `o_M(1)` hypotheses and the
  `o(1)` conclusion: `∀ δ > 0 ∃ ε > 0 ∃ M₀`.
* "Let `n ≤ J^{B³}` be the side of the full cube. Suppose at `s_J`, on a cube of side at most `n`": level `j`, `J = J_j`, a cube
  `Λ` of side `n' ≤ n`, the field `c`, `S = walkMatrix c Λ`, a Hermitian range-one input `H`, a grid `𝒢` of level `j` on `Λ`
  (for "the trace error on grid cells"), `E ∈ I_j`.
* "a single upper parameter within `CJ^{-10}` of `E`, or `E` itself on the positive branch": `z₀` with `Im z₀ ≥ 0`,
  `|z₀ - E| ≤ C_par J^{-10}`, `Im z₀ = 0 → z₀ = E`, and its branch `g₀` (`QD.M4.IsStabilityBranch`).
* "satisfies the block bounds of (14.28) up to fixed factors": `‖G_{xy}‖ ≤ C₁J^{γ₁}p_J(x,y)` (order `q_mid`),
  `(Im G)_{xx} ⪰ C₁^{-1}J^{-γ₁}`; "both normalized two-resolvent errors in operator norm are `o_M(1)`": `τ‖X⁺ - K⁺‖ ≤ ε`,
  `τ‖X⁺⁺ - K⁺⁺‖ ≤ ε` (references at `msc(z₀)`); "the trace error on grid cells is `o_M(1)` in root mean square": on every cell
  `Q` of `𝒢`, `rmsDeviation Q g₀ msc(z₀) ≤ ε` (reading: cellwise); "bounded displacement errors": `≤ C₁`; "bounds `n^{-N₀}` on both
  absolute block sums beyond the smaller radius of one of the pairs below": `QD.BlockTailsAtMost r₁ (n^{-N₀})`, for a pair
  `(r₁, r₂) ∈ {(J^{1+γ₄/10}, J^{1+γ₄/5}), (J^{1+γ₄/5}, J^{1+γ₄/4})}`.
* Conclusions: "the positive branch exists at `E`": `∃ g, IsPositiveBranch H S s_J E g`; "the block profile persists up to a fixed
  factor there, at upper parameters within `CJ^{-10}` of `E` and at their adjoints": for every `z` with `Im z ≥ 0`,
  `|z - E| ≤ C_par J^{-10}`, `Im z = 0 → z = E`, and every branch `g` at `z`: the two block bounds with `C₂` (at the adjoint `z̄`
  the resolvent is `Gᴴ`, with the same bounds; not restated); "Both sums are at most `n^{-N}` at the larger radius":
  `BlockTailsAtMost r₂ (n^{-N})`; "The displacement errors change by `o(1)`": `|e_k(z) - e_k(z₀)| ≤ δ`.

Not vacuous: satisfiable by the events of Lemma 14.17/Lemma 14.18.

Uses: Lemma 14.20 (Steps 1-2, on subcubes and on the whole cube), `M9EventClaim`, Lemma 14.23, Lemma 14.18. Words of the proof:
Lemma 14.2 at the old parameter; Proposition 5.1; limit from `E + iε`; Proposition 12.1; diagonal change `Υ` of norm `CJ^{-9}`;
(14.31); shell bound; `⌈(N+4)B³/6⌉` terms; the multiplier argument of Lemma 14.18; (14.32). -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ C₁ Cpar N : ℝ, 0 < C₁ →
  ∃ N₀ C₂ : ℝ, 0 < C₂ ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ,
    let J := lengthJ M p.B j
  ∀ n : ℕ, (n : ℝ) ≤ J ^ (p.B ^ 3) →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n' : ℕ), IsCubeOfSide Λ n' → n' ≤ n →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian → IsRangeOne H →
  ∀ r₁ r₂ : ℝ,
    ((r₁ = J ^ (1 + p.γ₄ / 10) ∧ r₂ = J ^ (1 + p.γ₄ / 5)) ∨ (r₁ = J ^ (1 + p.γ₄ / 5) ∧ r₂ = J ^ (1 + p.γ₄ / 4))) →
    let S := walkMatrix c Λ
    let s := timeOf J
    let τ := tauOf J
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let Near : ℂ → Prop := fun z => 0 ≤ z.im ∧ ‖z - E‖ ≤ Cpar * J ^ (-10 : ℝ) ∧ (z.im = 0 → z = E)
    let Disp : ℂ → (Λ → ℂ) → Fin 3 → ℝ := fun z g k =>
      displacementError τ z.im k (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ)
        (walkKernel S s (mOf z) (conj (mOf z)))
  ∀ (z₀ : ℂ) (g₀ : Λ → ℂ), Near z₀ → M4.IsStabilityBranch H S s z₀ g₀ →
    let G₀ := shiftedResolvent H S s z₀ g₀
    (∀ x y : Λ, matOpNorm (block G₀ x y) ≤ C₁ * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) →
    (∀ x : Λ, Matrix.PosSemidef (matImPart (block G₀ x x) - (((C₁⁻¹ * J ^ (-p.γ₁)) : ℝ) : ℂ) • 1)) →
    τ * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel S s (mOf z₀) (conj (mOf z₀))) ≤ ε →
    τ * matOpNorm (twoRes G₀ G₀ - walkKernel S s (mOf z₀) (mOf z₀)) ≤ ε →
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g₀ (mOf z₀) ≤ ε) →
    (∀ k, Disp z₀ g₀ k ≤ C₁) →
    BlockTailsAtMost r₁ ((n : ℝ) ^ (-N₀)) G₀ →
    (∃ g : Λ → ℂ, IsPositiveBranch H S s E g) ∧
    ∀ (z : ℂ) (g : Λ → ℂ), Near z → M4.IsStabilityBranch H S s z g →
      let G := shiftedResolvent H S s z g
      (∀ x y : Λ, matOpNorm (block G x y) ≤ C₂ * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - (((C₂⁻¹ * J ^ (-p.γ₁)) : ℝ) : ℂ) • 1)) ∧
      BlockTailsAtMost r₂ ((n : ℝ) ^ (-N)) G ∧
      ∀ k, |Disp z g k - Disp z₀ g₀ k| ≤ δ

end QD.M9Change
