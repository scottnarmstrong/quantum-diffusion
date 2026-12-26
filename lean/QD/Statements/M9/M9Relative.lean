module

public import QD.Defs.M9.Event

/-!
# Lemma 14.13 (a relative estimate for the change of a form): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Relative

/-- **Lemma 14.13** (setting §14.7, §14.9; proof Lemma 14.13).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "Keep `τ = J_-^{-2}` and `Φ = ℰ_τ`": `Φ = QD.energyForm S τ 0`; the setting of §14.5 (`n ≥ J_-^{80}`, `M ≤ J_-`,
  `log(n + M) ≤ J_-^{10^{-16}}`); `J_- ≥ J₀` (implicit). The coordinates `w(ω)ι = W_ι(s_{J_-})(ω)` over `QD.CubeDirection Λ M`
  ("the independent groups"), independent copy `ω'` (probabilities over `P.prod P`), replacement `QD.replaceCoords`.
* "Let `Y` be a measurable function of the independent groups with both sums zero and `‖Y‖ ≤ μ ≤ C`, set to zero outside the
  prescribed event": `Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ` with measurable entries, `Y𝟙 = Yᵗ𝟙 = 0` and `‖Y‖ ≤ μ`
  everywhere (the zero setting makes the bounds global), `0 ≤ μ ≤ C_μ`.
* "For a product partition into groups of side comparable to `J_-^{1+γ₄}`": boxes `Q` with `ℓ^∞` diameter `≤ C_cmp J_-^{1+γ₄}`
  and at least `(J_-^{1+γ₄}/C_cmp)³` sites.
* "suppose all changes `Y - Y^{(Ω)}` satisfy the conclusion of Lemma 14.10(ii) at precision `100`, up to a constant
  factor, outside probability `O(n^{c₁₀₀-D'})`": with constants `C_l`, `c₁₀₀`: outside `(P.prod P)`-probability `C_l n^{c₁₀₀-D'}`,
  every change is localized within `QD.enlargeSites Λ Q (J_-^{1+γ₄/2})` up to `C_l n^{-100}`.
* Constants: `C_μ, C_cmp, C_l, c₁₀₀` first, then the lemma's `∃ C`, then "For
  every fixed `D_out` and sufficiently large `D'`": `∀ D_out ∃ D'₀ ∀ D' ≥ D'₀`.
* "outside probability `n^{-D_out}`, `‖Y - 𝔼Y‖_τ ≤ CJ_-^{2γ₄}μ + n^{-10}`": `𝔼Y` entrywise (`∫ … ∂P`), `‖·‖_τ = relNorm Φ`.
* "If `𝔼Y` is transpose-symmetric and its entries beyond `J_-^{1+γ₄}` are at most `n^{-100}` in modulus, then
  `‖Y‖_τ ≤ CJ_-^{2γ₄}μ + 2n^{-10}` on the same event": under these hypotheses, both bounds hold outside probability `n^{-D_out}`.

Not vacuous: `Y = 0` satisfies all hypotheses.

Uses: Lemma 14.22 (Step 1, with the real and the mixed differences). Words of the proof: Lemma 6.8 for `Φ` with
`r = J_-`; Efron–Stein / martingale differences over the groups; the localized changes; mean of the antisymmetric difference. -/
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
  ∀ Cμ Ccmp Cl c₁₀₀ : ℝ, 1 ≤ Ccmp →
  ∃ C J₀ : ℝ, ∀ Dout : ℝ, ∃ D'₀ : ℝ, ∀ D' : ℝ, D'₀ ≤ D' → ∀ Jm : ℝ, J₀ ≤ Jm →
  ∀ (n M : ℕ), Jm ^ (80 : ℝ) ≤ n → (M : ℝ) ≤ Jm → Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ Pgrp : Finpartition Λ, (∀ Q ∈ Pgrp.parts, IsBox Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Ccmp * Jm ^ (1 + p.γ₄)) ∧
      (Jm ^ (1 + p.γ₄) / Ccmp) ^ 3 ≤ (Q.card : ℝ)) →
    let S := walkMatrix c Λ
    let τ := tauOf Jm
    let Φ := energyForm S τ 0
    let w : Ω → CubeDirection Λ M → ℝ := fun ω ι => W ι.toLattice (timeOf Jm).toNNReal ω
  ∀ (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (μ : ℝ), 0 ≤ μ → μ ≤ Cμ →
    (∀ x y, Measurable fun v => Y v x y) →
    (∀ v, Y v *ᵥ (fun _ => 1) = 0 ∧ (Y v)ᵀ *ᵥ (fun _ => 1) = 0 ∧ matOpNorm (Y v) ≤ μ) →
    (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, IsLocalizedWithin (enlargeSites Λ Q (Jm ^ (1 + p.γ₄ / 2)))
        (Cl * (n : ℝ) ^ (-100 : ℝ)) (Y (w ωω.1) - Y (replaceCoords Q (w ωω.1) (w ωω.2)))} ≤
      ENNReal.ofReal (Cl * (n : ℝ) ^ (c₁₀₀ - D')) →
    let EY : Matrix Λ Λ ℂ := Matrix.of fun x y => ∫ ω, Y (w ω) x y ∂P
    let Good1 : Ω → Prop := fun ω =>
      relNorm Φ (Y (w ω) - EY) ≤ ENNReal.ofReal (C * Jm ^ (2 * p.γ₄) * μ + (n : ℝ) ^ (-10 : ℝ))
    P {ω | ¬ Good1 ω} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) ∧
    (EYᵀ = EY → (∀ x y : Λ, Jm ^ (1 + p.γ₄) < supDist x.1 y.1 → ‖EY x y‖ ≤ (n : ℝ) ^ (-100 : ℝ)) →
      P {ω | ¬ (Good1 ω ∧
          relNorm Φ (Y (w ω)) ≤ ENNReal.ofReal (C * Jm ^ (2 * p.γ₄) * μ + 2 * (n : ℝ) ^ (-10 : ℝ)))} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-Dout)))

end QD.M9Relative
