module

public import QD.Defs.M9.Event

/-!
# Lemma 14.21 (the initial level): the exact statement

This is the level-zero base of the induction (R4 `base0`): no induction hypothesis.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9Base

/-- **Lemma 14.21** : "At `J = J₀`, outside probability `o(n^{-D_raw})`, items
(G1)–(G3) hold, the displacement errors tend to zero and (14.38) and the tail estimates hold with `J_- = J₀^{1/B}`."

Clause map (paper clause; Lean form; difference and reason):

* Prefix: interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`; tail precision `∃ N₀ ∀ N ≥ N₀`; the
  constant of (14.38) `∃ Cbase`.
* "At `J = J₀`": level `0`, `J = lengthJ M B 0`, every datum at level `0` with no parameters (`Z = []`), `H = H^Λ_{s_{J₀}}`.
* "outside probability `o(n^{-D_raw})`": every `D_raw` ("All single-parameter estimates here can be taken with arbitrarily high
  fixed polynomial confidence", proof of Lemma 14.21), then `∀ δ > 0 ∃ M₀`, bound `δ n^{-D_raw}`. No `C_G, D₀, C_𝖺, C_𝖾` and no
  induction
  hypothesis ("We have used no count at level zero").
* "items (G1)–(G3) hold": with both error bounds `𝖺₀ = 𝖾₀ = 2M^{-0.46}` ("since both error bounds start at
  `2M^{-0.46}`"): (G1) and (G2) are in `QD.M9RealClauses`, (G3) is the `relNorm` clause of `QD.M9BaseClauses` together with the
  invertibility in `M9RealClauses`.
* "the displacement errors tend to zero": `∀ ε > 0` before `M₀`, bound `ε` (in `M9RealClauses`).
* "(14.38)": `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ Cbase J₀^{-4γ₃}` (the middle term `J_-^{-0.1} ≤ J₀^{-4γ₃}` is absorbed, as in its proof).
* "the tail estimates": both absolute block sums of `G_{s_{J₀}}` beyond `J₀^{1+γ₄/4}` at most `n^{-N}` (the tails of
  Lemma 14.20, (14.28); the proof gets them at radius `J₀^{1+γ₄/10}`, which is smaller).
* The positive branch `g` at `E` is asserted to exist (part of (G1)).

Not vacuous: hypotheses satisfiable (`M9.Params` example, data at level zero); the conclusion is not junk.

Uses: `M9EventClaim` (at level zero the event requires these conclusions, §14.15), `M9InductionstepClaim` at `j = 0` (through the
event). Words of the proof: Proposition 12.4 at `J₀` and at `J_- = J₀^{1/B} ≥ M^b`; Proposition 10.3 at `M^b`; Proposition 11.1,
Proposition 11.6; `C_emp`; Gaussian nets; Lemma 14.12 at side exponent `B³`; (14.16); (14.4). -/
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
  ∃ Cbase : ℝ,
  ∀ Draw : ℝ, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk 0 Λ n E 𝒢 [] →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B 0
    let a₀ := 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W (timeOf J).toNNReal ω) S (timeOf J) E g ∧
        M9BaseClauses S p Cpr Cemp J n E 𝒢 a₀ a₀ Cbase ε N (hermitianBM S W (timeOf J).toNNReal ω) g} ≤
      ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw))

end QD.M9Base
