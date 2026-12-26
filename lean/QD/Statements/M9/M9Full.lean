module

public import QD.Defs.M9.Event

/-!
# Lemma 14.20 (passage to the full cube): the exact statement

Source: §14.15 (proof).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9Full

/-- **Lemma 14.20**.

Clause map (paper clause; Lean form; difference and reason):

* Prefix: interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`; the tail precision `N` of the
  conclusion ("the bounds `n^{-N}`", item 13): `∃ N₀ ∀ N ≥ N₀` (the proof increases `N` for the uses of Lemma 14.19).
* "`C`" of the lemma (in (14.33), (14.37), (14.38)): `∃ Cfull` after `N`, before `C_G`, `D₀`,
  `D_raw`, `C_𝖺`, `C_𝖾`.
* "For `j ≥ 1`, assuming Theorem 3.3 below `j`": `1 ≤ j` and `QD.InductionHypothesis … j`, with `C_G, D₀, C_𝖺, C_𝖾`
  arbitrary after `Cfull` (`D₀ ≥ D₀min`, the threshold of (14.3) that the proof needs for the earlier levels).
* "outside probability `o(n^{-D_raw})`": `D_raw` above a threshold depending on `D₀` (L4, §14.2): `∃ Draw₀ ∀ D_raw ≥ Draw₀`;
  `o(·)` as `M → ∞`, uniformly in the level and the datum: `∀ δ > 0, ∃ M₀` and the bound `δ n^{-D_raw}`. The confidences `C_sel,
  D₁` (= `D1count`), `C_cnt` and the count parameters ("by the choices of `D₁, C_sel`") are internal to the proof.
* "the full cube": a datum at level `j` with no parameters (`Z = []`; the lemma concerns `E` only), `H = H^Λ_{s_J}`.
* Conclusions ("satisfies (G1), (G2) with the bound (14.33), `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ CJ^{-4γ₃}`, the bounds `n^{-N}` on both
  absolute block sums of `G_{s_J}` beyond `J^{1+γ₄/4}` and the vanishing displacement estimates", and (14.37)): there is
  a positive branch `g` at `E` (part of (G1), Definition 3.1) with `QD.M9FullClauses (walkMatrix c Λ) p C_pr C_emp J n E 𝒢 𝖺' 𝖾'
  Cfull ε N H g`, `𝖺' = 𝖺_{j-1} + Cfull(J_-^{-0.1} + J^{-0.0001})`, `𝖾' = 𝖾_{j-1} + Cfull(J_-^{-0.1} + J^{-0.2})`, `J_- = J_{j-1}`.
  The vanishing displacement estimates ("tend to zero", `o_M(1)`): `∀ ε > 0` before `M₀`. `QD.M9RealClauses` also asserts the
  invertibility of `1 + τX⁺(1 - S)` (`𝒞⁰` presupposes it; proof of Lemma 14.18 proves it).

Not vacuous: as `QD.Induction.Stmt`; at `j = 1` the hypothesis `IH(1)` is level zero only.

Uses: `M9EventClaim` (the conclusions of this lemma at positive levels are part of the event, §14.15); Lemma 14.22
(through the event: (14.37), (14.38)). Words of the proof: events of Lemma 14.9, Lemma 14.16 on
`n³` subcubes; Gaussian nets; Lemma 14.17, Lemma 14.18, Lemma 14.19 on subcubes; Lemma 6.17; tiling at side `J^8`;
Lemma 14.2; truncation at `J^{1+γ₄/5}`; (14.26), (14.34); (6.25), (5.45). -/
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
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ Cfull : ℝ,
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∃ Draw₀ : ℝ, ∀ Draw : ℝ, Draw₀ ≤ Draw →
  ∀ Ca Ce : ℝ, 0 ≤ Ce → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 [] →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let a' := errorBoundA M p.B Ca (j - 1) + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))
    let e' := errorBoundE M p.B Ce p.γ₃ (j - 1) + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W (timeOf J).toNNReal ω) S (timeOf J) E g ∧
        M9FullClauses S p Cpr Cemp J n E 𝒢 a' e' Cfull ε N (hermitianBM S W (timeOf J).toNNReal ω) g} ≤
      ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw))

end QD.M9Full
