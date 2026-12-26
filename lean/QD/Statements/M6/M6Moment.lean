module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Lemma 10.9 (the Schatten moment of a block): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Moment

/-- **Lemma 10.9**.

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`,
`C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; every admissible value is allowed (the paper's choice is one of them).

**Path form.** "Up to the stopping time" along the Brownian path `H_s = hermitianBM S W s` (`QD.IsBrownianFamily`): for any
process `gp` of trace fields, `Live s ω` says that at every `u ≤ s` the time `u` is in the range, `gp u ω` is the upper solution
(resp. the positive branch) with `H_u`, and `QD.M6.StoppingBounds` hold; since the solution is unique (Proposition 5.1), `gp` is then
the solution of the paper on `[0, s]`, and `G_s = shiftedResolvent H_s S s z (gp s)`. "Outside an event of probability at most `ε`"
is `P {ω | ¬ ∀ s, Live s ω → …} ≤ ε` (outer measure).

Clause map (paper clause; Lean form; difference and reason):

* "For `q` sufficiently large and `C_mom` sufficiently large depending on `q`, with `C_op` fixed afterwards": `∀ C_H, C_pos, b`
  (chosen before `q`, §10.2), `∃ q₀, ∀ q ≥ q₀` (and `q ≥ 10003`), `∃ C_mom⁰, ∀ C_mom ≥ C_mom⁰`, `∀ C_op > 16`.
* "we have `Y ≤ C_mom f/2` up to the stopping time, outside an event of probability at most `C exp(-cM/(1 + log M))` for each block.
  Here `c` may depend on all the fixed choices": for each block `(x, y)`, `Y_{xy} = QD.M6.blockMoment G x y`, `f = f_{h(s)}`; `C, c`
  after all the choices.

Satisfiable and not vacuous: at `s = 0`, `Y_{xy} = |m|²δ_{xy} ≤ C_mom/2`.

Uses: Proposition 10.1, Proposition 10.3 (Step 3 of the proof of (10.2), §10.7, summed over the `≤ Cn⁶` blocks).

Words of the paper's proof: the Schatten norm Itô inequality (6.23) with exponent eight (Lemma 6.7); the bracket of `Y` by
`4Y` times (10.36); the far interval: drift `h²(C + o_M(1) - (q/4)Y/(C_mom f))`, crossings of `1/32` and `1/16`, (10.7); the
near interval: (10.35), (10.37); (10.22). -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos : ℝ, 0 < CH → 4 < Cpos → ∀ b : ℝ, 0 < b →
  ∃ q₀ : ℝ, 10003 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∃ Cmom₀ : ℝ, 4 < Cmom₀ ∧ ∀ Cmom : ℝ, Cmom₀ ≤ Cmom → ∀ Cop : ℝ, 16 < Cop →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ gp : ℝ≥0 → Ω → Λ → ℂ,
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => shiftedResolvent (H s ω) S s z (gp s ω)
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    let f : ℝ≥0 → Λ → Λ → ℝ := fun s x y => M6.sqProfile Cpr q (h s) x.1 y.1
    ∀ x y : Λ,
      P {ω | ¬ ∀ s : ℝ≥0, Live s ω → M6.blockMoment (G s ω) x y ≤ Cmom / 2 * f s x y} ≤
        ENNReal.ofReal (C * Real.exp (-(c * M / (1 + Real.log M))))

end QD.M6Moment
