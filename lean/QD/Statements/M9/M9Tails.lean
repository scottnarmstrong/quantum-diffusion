module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar

/-!
# Lemma 14.18 (tails, empirical bounds and form changes on the subcube): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Tails

/-- **Lemma 14.18** (setting §14.13; proof Lemma 14.18).

Clause map (paper clause; Lean form; difference and reason):

* "Under the hypotheses of Lemma 14.17": the same deterministic setting as `QD.M9Removal.Stmt` (`DirEv H`,
  `CorrEv H V g̃` on a subcube of side `⌈J^{80}⌉`, level `j ≥ 1`, `E ∈ I_j`, grid of level `j`).
* The conclusions of Lemma 14.16 (`CorrEv`, the same predicate as in `QD.M9Corrected.Stmt`): `V` is a correction as in
  (14.7) (`QD.IsSmallCorrection B_s J_- V`), `g̃` the positive branch of `H - V` at `E`, (14.26) with constant
  `C_cor`, `o_M(1)` as `≤ ε`, displacement errors `≤ ε`, (11.17) from `J_-` at order `q₁` (`h = τ^{-1/2} = J`), and the
  (G2) quantities on boxes of sides at least `ℓ_{J_-}` at most `𝖺_{j-1} + C_cor J_-^{-0.1}`. `1 + τX̃⁺(1 - S)` invertible.
* Constants: the lemma's `∃ C_tl` (in (14.33), (14.34)) after `C_cor`; "at every prescribed precision":
  `∀ N`, with the order of (11.17) needed `∃ q₁₀(N)`; the displacement errors are `o_M(1)`: `∀ δ > 0 ∃ ε₁`, the hypothesis
  smallness `ε ≤ min(ε₀, ε₁)`.
* "both absolute block sums of `G` beyond `J^{1+γ₄/10}` are at most `n^{-N}` …, where `n ≤ J^{B³}` is the side of the full cube":
  `∀ n` with `⌈J^{80}⌉ ≤ n ≤ J^{B³}` (the full cube contains the subcube), `QD.BlockTailsAtMost (J^{1+γ₄/10}) (n^{-N}) G`;
  the transfer of the uncorrected `G` is defined, `IsUnit (1 + τX⁺(1 - S))` (proof of Lemma 14.18).
* "The displacement errors are `o_M(1)`": `≤ δ`.
* "the three quantities in (G2) are at most `𝖺_{j-1} + C(J_-^{-0.1} + J^{-0.0001})`" ((14.33)): `QD.RegularG2 S C_emp J E
  𝖺' H g` (boxes of sides at least `ℓ_J`).
* "on the new grid the changes from the corrected matrix satisfy (14.34)": `‖𝒞 - 𝒞̃‖ + ‖𝒰 - 𝒰̃‖ + ‖ℱ - ℱ̃‖ ≤ C_tl J^{-0.35}`
  on `𝒢`, with `ℱ = transfer S τ X⁺`.
* For every positive branch `g` of `H` at `E` (its existence is Lemma 14.17's).

Not vacuous: as `QD.M9Removal.Stmt`.

Uses: Lemma 14.20 (Step 1), `M9EventClaim`. Words of the proof: the multipliers `QD.entryMultiplier` (`M9MultiplierClaim`),
(14.32) (`M9WalkClaim`), (14.28), root mean square change `J^{-0.4+γ₁}`, interpolation with the sup bound, reciprocals of
imaginary traces, (14.35), (14.26). -/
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
  ∀ Ccor : ℝ,
  ∃ Ctl ε₀ : ℝ, 0 < ε₀ ∧ ∀ N : ℝ, ∃ q₁₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε₁ : ℝ, 0 < ε₁ ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε ≤ ε₁ → ∀ q₁ : ℝ, q₁₀ ≤ q₁ →
  ∀ Ca Ce : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, 1 ≤ j →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf (lengthJ M p.B j)) Λ 𝒢 →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    let m := mscBoundary E
    -- the conclusions of Lemma 14.16 for the correction `V` and the branch `gt` of `H - V`
    let CorrEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
      fun H V gt =>
        let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
        let Xp := twoRes Gt Gtᴴ
        let Xpp := twoRes Gt Gt
        let a' := errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ)
        IsSmallCorrection p.Bs Jm V ∧ IsPositiveBranch (H - V) S s E gt ∧
        IsUnit (1 + (τ : ℂ) • (Xp * (1 - cplx S))) ∧
        relNorm (realU S 𝒬 s E gt) (realC S 𝒬 s E gt Gt - realU S 𝒬 s E gt) ≤
          ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ (j - 1) + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) ∧
        matOpNorm (transfer S τ Xp - (transfer S τ Xp)ᵀ) ≤ Ccor * (J ^ (-p.γ₂) + Jm ^ (-0.1 : ℝ)) ∧
        τ * matOpNorm (Xp - walkKernel S s m (conj m)) ≤ ε ∧
        τ * matOpNorm (Xpp - walkKernel S s m m) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ∧
        (∀ k : Fin 3, displacementError τ 0 k Xp (walkKernel S s m (conj m)) ≤ ε) ∧
        (∀ x y : Λ, matOpNorm (block Gt x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) ∧
        ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q gt m ≤ a' ∧ ExcessesAtMost Cemp a' Q Gt gt
    -- the conclusions of Lemma 14.9 at every site
    let DirEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H =>
      ∀ x : Λ, (∀ y : Λ, matOpNorm (block (scalarResolvent J E H) x y) ≤ J ^ p.γ) ∧
        Matrix.PosSemidef (block (matImPart (scalarResolvent J E H)) x x - ((J ^ (-p.γ) : ℝ) : ℂ) • 1)
  ∀ (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gt : Λ → ℂ),
    H.IsHermitian → IsRangeOne H → DirEv H → CorrEv H V gt →
  ∀ nfull : ℕ, ⌈J ^ (80 : ℝ)⌉₊ ≤ nfull → (nfull : ℝ) ≤ J ^ (p.B ^ 3) →
  ∀ g : Λ → ℂ, IsPositiveBranch H S s E g →
    let G := shiftedResolvent H S s (E : ℂ) g
    let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
    BlockTailsAtMost (J ^ (1 + p.γ₄ / 10)) ((nfull : ℝ) ^ (-N)) G ∧
    (∀ k : Fin 3, displacementError τ 0 k (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ δ) ∧
    RegularG2 S Cemp J E (errorBoundA M p.B Ca (j - 1) + Ctl * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))) H g ∧
    IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
    matOpNorm (realC S 𝒬 s E g G - realC S 𝒬 s E gt Gt) + matOpNorm (realU S 𝒬 s E g - realU S 𝒬 s E gt) +
        matOpNorm (transfer S τ (twoRes G Gᴴ) - transfer S τ (twoRes Gt Gtᴴ)) ≤ Ctl * J ^ (-0.35 : ℝ)

end QD.M9Tails
