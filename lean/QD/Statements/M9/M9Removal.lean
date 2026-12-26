module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar

/-!
# Lemma 14.17 (removing the correction): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Removal

/-- **Lemma 14.17** (setting §14.12; proof Lemma 14.17).

Clause map (paper clause; Lean form; difference and reason):

* "Work on the intersection of the events of Lemma 14.9 and Lemma 14.16 on a subcube … `Λ` denotes that
  subcube": the lemma is deterministic on that intersection, so it is stated for every Hermitian range-one `H` (the matrix
  `H^Λ_{s_J}`) on a cube `Λ` of side `⌈J^{80}⌉` satisfying `DirEv H` (the conclusion of Lemma 14.9: `‖G⁰_{xy}‖ ≤ J^γ`,
  `(Im G⁰)_{xx} ⪰ J^{-γ}` at every site) and `CorrEv H V g̃` (the conclusions of Lemma 14.16), level `j ≥ 1`, `E ∈ I_j`, a grid
  of level `j`. Prefix Σ; `∀ C_cor`; the smallness of the `o_M(1)` terms `∃ ε₀ ∀ ε ≤ ε₀`; the order of (11.17) needed
  `∃ q₁₀ ∀ q₁ ≥ q₁₀`; `∀ C_𝖺 C_𝖾` (in the hypotheses); `∃ M₀`.
* The conclusions of Lemma 14.16 (`CorrEv`, the same predicate as in `QD.M9Corrected.Stmt`): `V` is a correction as in
  (14.7) (`QD.IsSmallCorrection B_s J_- V`), `g̃` the positive branch of `H - V` at `E`, (14.26) with constant
  `C_cor`, `o_M(1)` as `≤ ε`, displacement errors `≤ ε`, (11.17) from `J_-` at order `q₁` (`h = τ^{-1/2} = J`), and the
  (G2) quantities on boxes of sides at least `ℓ_{J_-}` at most `𝖺_{j-1} + C_cor J_-^{-0.1}`. `1 + τX̃⁺(1 - S)` invertible.
* "At `E` the positive branch `G` on the original subcube exists": `∃ g, IsPositiveBranch H S s_J E g`.
* (14.28), for every positive branch `g` (unique, Proposition 5.1), `p_J` of order `q_mid`: `‖G_{xy}‖ ≤ J^{γ₁}p_J(x,y)`,
  `(Im G)_{xx} ⪰ J^{-γ₁}`, `‖(‖G_{xx} - G̃_{xx}‖)_x‖₂ ≤ J^{1/2+γ₁}`, and "for either the conjugate or the repeated pair"
  `τ‖X - X̃‖ ≤ J^{-1/2+γ₁}` (both pairs asserted).
* "On the full orbital space `Im G ⪰ J^{-6γ₁} Im G⁰`": `Im G - J^{-6γ₁} Im G⁰ ⪰ 0`, `G⁰ = QD.scalarResolvent J E H`.
* "bounds by pure powers": no constant in the conclusions.

Not vacuous: the hypotheses hold on the events of Lemma 14.9 and Lemma 14.16 (probability close to one).

Uses: Lemma 14.18, Lemma 14.20 (Step 1), `M9EventClaim` (middle profiles). Words of the proof: keep `g̃` in the shift and invert on
the support of `V` (`QD.supportInverse`, (14.29)); (14.31); the trial series `QD.neumannPartial`;
the fixed point of `QD.trialTraceMap` in a ball of the site `ℓ²` norm; Lemma 14.9; the repeated inverse. -/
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
  ∃ ε₀ q₁₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ q₁ : ℝ, q₁₀ ≤ q₁ →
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
    (∃ g : Λ → ℂ, IsPositiveBranch H S s E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch H S s E g →
      let G := shiftedResolvent H S s (E : ℂ) g
      let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
      (∀ x y : Λ, matOpNorm (block G x y) ≤ J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - ((J ^ (-p.γ₁) : ℝ) : ℂ) • 1)) ∧
      Real.sqrt (∑ x : Λ, matOpNorm (block G x x - block Gt x x) ^ 2) ≤ J ^ (1 / 2 + p.γ₁) ∧
      τ * matOpNorm (twoRes G Gᴴ - twoRes Gt Gtᴴ) ≤ J ^ (-1 / 2 + p.γ₁) ∧
      τ * matOpNorm (twoRes G G - twoRes Gt Gt) ≤ J ^ (-1 / 2 + p.γ₁) ∧
      Matrix.PosSemidef (matImPart G - ((J ^ (-6 * p.γ₁) : ℝ) : ℂ) • matImPart (scalarResolvent J E H))

end QD.M9Removal
