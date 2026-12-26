module

public import QD.Defs.M9.Event

/-!
# Lemma 14.23 (the estimates of (G5) on the event): the exact statement

-/

@[expose] public section

open scoped Matrix ENNReal ComplexConjugate

namespace QD.M9Mixed

/-- **Lemma 14.23** : "On the same event, if the relative error is bounded by `𝖾_j`,
the estimates of (G5) hold."

Clause map (paper clause; Lean form; difference and reason):

* The lemma is deterministic: it holds pointwise on the event, so it is stated for every matrix `H'` satisfying the hypotheses (no
  probability space, no `IH(j)`).
* Prefix: interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`; the event's tail precision
  (`∃ N₀ ∀ N ≥ N₀`), the event's constant `∀ Cev`, the constant of (3.2) in the hypothesis `∀ C₁`; then the lemma's constant
  `∃ Cmix` (it depends only on `c_*`, `I` and structural parameters other than `C_G`;
  here also on `Cev, C₁`, which are of that kind, being the constants of the event and of Lemma 14.22), the event's
  `o_M(1)` (`∃ ε₀ > 0 ∀ ε ∈ (0, ε₀]`), and "`C_G` larger than the constants of these two lemmas" (proof of Theorem 3.3):
  `∀ C_G ≥ Cmix`.
  Then `∀ C_𝖺 C_𝖾` and `∃ M₀ ∀ M ≥ M₀` (the proof uses `𝖾_j + 𝖺_j ≤ CM^{-0.41}`, which needs `M ≥ M₀(C_𝖺, C_𝖾)`).
* "On the same event" (the event of Section 14.15 and the conclusions of Lemma 14.22 there, proof of Lemma 14.23 "Use
  (3.2)"): `H'` Hermitian of range one, a positive branch `g` at `E` with the clauses of Lemma 14.20 (`j ≥ 1`) or Lemma 14.21
  (`j = 0`) at the bounds `𝖺⁽ʲ⁾, 𝖾⁽ʲ⁾` of `QD.M9EventClaim.Stmt`, upper solutions `gZ` at `Z` with `QD.M9ExtraClauses`, and
  (3.2) with constant `C₁` (with `𝒞` defined) for every opposite pair from `Z`. The conjugate half of the event is not used.
* "if the relative error is bounded by `𝖾_j`": `relNorm 𝒰 (𝒞⁰ - 𝒰) ≤ 𝖾_j`, `𝖾_j = errorBoundE M B C_𝖾 γ₃ j`.
* "the estimates of (G5) hold": `QD.GoodClauses … C_G … H' g gZ`, i.e. (G5) with constant `C_G` and also (G6) with constant `C_G`;
  the latter follows from the (3.2) hypothesis since `C_G ≥ Cmix ≥ C₁` (stated so that the step reads
  `GoodClauses` off this lemma; stronger, not weaker).
* `[Nonempty Λ]` for `normInfInf` in the event (a cube of side `n ≥ 1`).

Not vacuous: the hypotheses hold on the event of `M9EventClaim` intersected with the conclusions of Lemma 14.22, which has
probability `1 - O(n^{-D_raw})`; the conclusion asserts all (G5)–(G6) bounds and the invertible transfer.

Uses: `M9InductionstepClaim` ((G5)–(G6)). Words of the proof: `|Δ|/τ ≤ CJ^{-8}`; `Φ_a`, `Φ^Δ`, symbol comparison;
(5.45); (3.2); the diagonal identity; (14.41); Lemma 5.17; (12.1); same-sign comparison by the
reference inverse identity, `CM^{-0.43}`; Lemma 14.19; diagonal excesses change by `CJ^{-7+2ν₀}`. -/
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
  ∀ Cev C₁ : ℝ,
  ∃ Cmix : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ CG : ℝ, Cmix ≤ CG →
  ∀ Ca Ce : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ] (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    let aj : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundA M p.B Ca (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))
    let ej : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ),
      H'.IsHermitian → IsRangeOne H' → IsPositiveBranch H' S s E g →
      (if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 aj ej Cev ε N H' g
        else M9FullClauses S p Cpr Cemp J n E 𝒢 aj ej Cev ε N H' g) →
      (∀ z ∈ Z, IsUpperSolution H' S s z (gZ z)) →
      M9ExtraClauses S p Cpr J n E 𝒢 Z Cev ε N H' g gZ →
      -- (3.2) with the constant `C₁` (conclusion of Lemma 14.22)
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
        let X := twoRes (shiftedResolvent H' S s z₁ (gZ z₁)) (shiftedResolvent H' S s z₂ (gZ z₂))ᴴ
        let T := pairT 𝒬 s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁) (fun x => conj (gZ z₂ x))
        IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧
        relNorm (energyForm S τ 0)
            (comparisonC T (transfer S τ X) -
              alphaTau τ (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
                Matrix.diagonal (Tᵀ *ᵥ fun _ => 1) -
              realC S 𝒬 s E g (shiftedResolvent H' S s (E : ℂ) g)) ≤
          ENNReal.ofReal (C₁ * J ^ (-Numbers.mixedFormExp))) →
      -- the relative error is bounded by `𝖾_j`
      relNorm (realU S 𝒬 s E g) (realC S 𝒬 s E g (shiftedResolvent H' S s (E : ℂ) g) - realU S 𝒬 s E g) ≤
        ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ j) →
      GoodClauses S Cpr p.ν₀ Cemp p.q₀ CG J E 𝒢 Z H' g gZ

end QD.M9Mixed
