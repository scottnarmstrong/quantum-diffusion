module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Lemma 8.16: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.M4Coefficients

/-- **Lemma 8.16**. Named `M4Coefficients` because
`QD.Coefficients` is Proposition 3.6 (§3).

Clause map (paper clause; Lean form; difference and reason):
* "For a family of order `q` and every `k` with `|k| ≤ q`, or `|k| ≤ q_max` with jumps, the coefficients of (6.13) satisfy
  `∑ c(k₁, k₂, k₃) ≤ C_q`": the splits `k₁ + k₂ + k₃ = k` enumerated as in `QD.M3.SplitSumBound` (`k₁ ≤ k`, `k₂ ≤ k - k₁`),
  `c = QD.splitCoeff γ`; for the continuation `γ = QD.M3.familyDenominators h_d` (`γ_j = h_d^j`, any `h_d > 0`, any family order
  `q`), with jumps `γ = QD.M3.jumpDenominators L h̃ q_*` ((7.16), `L ≥ 2`, `h̃ > 0`) and `|k| ≤ q_max`.
* `C_q`: "depends also on the order `q` of the family under consideration, and with jumps only on `q_*`" (§8.1): `∃ Cq : ℕ → ℝ`
  first, evaluated at `q` (continuation) or `q_*` (jumps), uniform in `h_d`, `h̃`, `L` and `q_max`. The lemma is purely
  combinatorial; no setting is needed.
* "With jumps, if `|k| > q_*`, the sum over the mixed splits is at most `C_qL^{-10}`": mixed = none of `k₁, k₂, k₃` equals `k`
  (`QD.IsPureSplit` negated, written out for decidability).
* "The same holds for two factors": the two-factor coefficients `c(k₁, k₂, 0)` of `k = k₁ + k₂` (mixed: `k₁ ≠ 0, k`).

Uses: Lemma 8.17, Lemma 8.18, Lemma 8.19, Lemma 8.20 (hypotheses of (8.12)), Lemma 13.6, Lemma 13.7, Lemma 13.5
(proof of Lemma 13.7, "repeated use of Lemma 8.16"), Proposition 13.2, §18.1.

Not vacuous: the sums are finite sums of positive terms; at `k = 0` they equal one.

Words of the paper's proof: the multinomial theorem (`3^{|k|}`); Vandermonde's identity in each coordinate; cancellation of the
powers of `h̃`, `L^{2·10⁻⁸}`; the exponent `-(m - q_*)`, `-(m - m₁)`, `-m₁` or `-q_*`; `∑_{0<m₁<m} binom(m, m₁)⁻¹ ≤ 1`; three
factors as two successive two-factor splits. -/
def Stmt : Prop :=
  ∃ Cq : ℕ → ℝ, (∀ q, 0 < Cq q) ∧
  let three : (ℕ → ℝ) → (Fin 3 → ℕ) → ℝ := fun γ k =>
    ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁), splitCoeff γ k₁ k₂ (k - k₁ - k₂)
  let two : (ℕ → ℝ) → (Fin 3 → ℕ) → ℝ := fun γ k => ∑ k₁ ∈ Finset.Iic k, splitCoeff γ k₁ (k - k₁) 0
  let threeMixed : (ℕ → ℝ) → (Fin 3 → ℕ) → ℝ := fun γ k =>
    ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁),
      if k₁ = k ∨ k₂ = k ∨ k - k₁ - k₂ = k then 0 else splitCoeff γ k₁ k₂ (k - k₁ - k₂)
  let twoMixed : (ℕ → ℝ) → (Fin 3 → ℕ) → ℝ := fun γ k =>
    ∑ k₁ ∈ Finset.Iic k, if k₁ = k ∨ k₁ = 0 then 0 else splitCoeff γ k₁ (k - k₁) 0
  -- the tests for the continuation: `γ_j = h_d^j`
  (∀ hd : ℝ, 0 < hd → ∀ q : ℕ, ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ q →
    three (M3.familyDenominators hd) k ≤ Cq q ∧ two (M3.familyDenominators hd) k ≤ Cq q) ∧
  -- the tests with jumps: (7.16), uniformly in `q_max`
  ∀ L : ℝ, 2 ≤ L → ∀ ht : ℝ, 0 < ht → ∀ qstar qmax : ℕ, 1 ≤ qstar → ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qmax →
    let γ := M3.jumpDenominators L ht qstar
    three γ k ≤ Cq qstar ∧ two γ k ≤ Cq qstar ∧
    (qstar < multiIndexAbs k → threeMixed γ k ≤ Cq qstar * L ^ (-10 : ℤ) ∧ twoMixed γ k ≤ Cq qstar * L ^ (-10 : ℤ))

end QD.M4Coefficients
