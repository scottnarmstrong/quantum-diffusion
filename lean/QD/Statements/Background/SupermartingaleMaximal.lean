module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral

/-!
# Maximal inequality for a nonnegative Itô process with nonpositive drift (Ville), conditionally on the starting information
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.SupermartingaleMaximal

/-- **Ville's maximal inequality** for a continuous nonnegative local supermartingale, in the form the paper uses: `Z` is, on
`[s₀, τ]`, a nonnegative Itô process `Z_t = Z_{s₀} + (N_t - N_{s₀}) + ∫_{s₀}^t D ds` with `N = ∑ᵢ ∫ σᵢ dWᵢ` and drift `D ≤ 0`.
Then for every `c > 0` and every event `A` known at `s₀`,
`P(A ∩ {Z_t ≥ c for some t ∈ [s₀, τ]}) ≤ c⁻¹ 𝔼[Z_{s₀}; A]`, i.e. `P(sup_{[s₀, τ]} Z ≥ c | ℱ_{s₀}) ≤ Z_{s₀}/c`.

Source: Revuz–Yor, Ch. II, Thm. (1.7) (Doob's maximal inequality for nonnegative supermartingales, continuous time) and Ch. IV,
Prop. (1.8)-(1.9) (a nonnegative continuous local martingale is a supermartingale, by Fatou); Ville (1939). The paper writes it
as "a nonnegative local supermartingale … optional stopping" (proof of Lemma 6.6).

Clause map (textbook clause; Lean form; difference and reason):
* "`Z` a nonnegative continuous local supermartingale on `[s₀, τ]`": `Z` decomposes on `[s₀, τ]` (almost surely) as above with
  `IsItoIntegralReal P ℱ W σ N`, `D t ω ≤ 0` and `0 ≤ Z t ω` for `t ∈ [s₀, τ]`, `Z s₀` measurable for `ℱ s₀`, `τ` a stopping time.
  This is the form in which every use arises (Itô's formula, `QD.ItoFormula.Stmt`, gives a drift and an Itô integral).
  No integrability of `D` is asked: if `D` is not integrable on `[s₀, t]` the time integral is `0`, and `Z ≤ Z_{s₀} + N - N_{s₀}`
  holds either way, which is all the proof uses.
* "conditionally on `ℱ_{s₀}`": for every `A ∈ ℱ s₀`, with `𝔼[Z_{s₀}; A]` as a lower integral (`Z_{s₀}` need not be integrable).
* "`P(sup Z ≥ c) ≤ 𝔼 Z_{s₀}/c`": `P (A ∩ {ω | ∃ t, s₀ ≤ t ∧ t ≤ τ ω ∧ c ≤ Z t ω}) ≤ ofReal c⁻¹ * ∫⁻ ω in A, ofReal (Z s₀ ω) ∂P`
  (the set need not be measurable; `P` is then the outer measure, and the bound still holds).

Uses: Lemma 6.6 (`exp(-λ²/2 ∫ b) Tr e^{λY}` "is a nonnegative local supermartingale starting at
`n₁ + n₂`. At the first passage … Optional stopping"), hence (6.22) (§6.5) and every use of
Lemma 6.6 (proof of Proposition 7.1, proof of Lemma 7.13; proof of Lemma 10.6; proof of Lemma 11.2, proof of Proposition 11.5);
"Doob's maximal inequality applied to its
exponential martingales" (proof of Proposition 8.11); "the scalar exponential martingale inequality" (proof of Lemma 13.8, proof
of Lemma 13.9;
proof of Lemma 18.6). In each, `Z` is `exp(λ M_t - λ² ⟨M⟩_t / 2)` or the trace exponential, an Itô process with drift `≤ 0` by
Itô's
formula. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
  ∀ (Z : ℝ≥0 → Ω → ℝ) (σ : κ → ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → ℝ),
    Measurable[ℱ s₀] (Z s₀) → IsItoIntegralReal P ℱ W σ N →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => D s ω) s₀ t ∧ 0 ≤ Z t ω ∧ D t ω ≤ 0) →
    ∀ (A : Set Ω), MeasurableSet[ℱ s₀] A → ∀ c : ℝ, 0 < c →
      P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ c ≤ Z t ω}) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ ω in A, ENNReal.ofReal (Z s₀ ω) ∂P

end QD.SupermartingaleMaximal
