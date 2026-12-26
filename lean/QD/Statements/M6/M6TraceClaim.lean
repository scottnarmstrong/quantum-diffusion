module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Text claim `M6TraceClaim` ((10.23) and the doubling partition): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6TraceClaim

/-- **Text claim `M6TraceClaim`**, §10.4.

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

The exceptional probability "`(n+M)^{C_q}exp(-cM^{0.96})`" of the comparisons (§10.4) with `C_q, c` after all the choices.

Clause map (paper clause; Lean form; difference and reason):

* ((10.23)) "Since `ds = 2h^{-3}dh`, the bounds on the bracket and the absolute drift of `g_x` in (10.20) both integrate to at
  most `C_q M^{-2}`. Hence, up to the stopping time, `max_x |g_x - msc| ≤ C_q M^{-0.52}`": first conjunct, outside the event of the
  comparisons.
* "Partition the time interval deterministically by doubling the length from `h(0) = (1+η)^{-1/2}`, shortening the last interval if
  necessary. There are at most `C_b(1 + log M)` intervals": second conjunct: every `k` with `2^k h(0) ≤ M^b` (a doubling time in the
  range `h ≤ M^b`) satisfies `k ≤ C_b(1 + log M)`, `C_b` depending on `b` only; `0 ≤ η ≤ 1`, `M ≥ 1`.
* "On each one, `∫ h² ds ≤ 2log 2`, and the profile at the right endpoint is at most `2^q` times the profile at every earlier time in that
  interval": for `s_a ≤ u ≤ s` with `1 - s + η > 0` and `h(s) ≤ 2h(s_a)`: `u ↦ h(u)²` is integrable on `[s_a, s]` (added, rule 3) with
  integral at most `2log 2`, and `f_{h(s)}(x,y) ≤ 2^q f_{h(u)}(x,y)` for every order `q ≥ 1` and `C_pr ≥ 1`.

Satisfiable and not vacuous: at `s = 0`, `g = m𝟙`.

Uses: Lemma 10.6, Lemma 10.7 (the doubling intervals; (10.23) in Step 5), `M6DistanceClaim`, Proposition 10.1, Proposition 10.3.

Words of the paper: (10.20), (10.22), `ds = 2h^{-3}dh`; `∫_{s_a}^s h(u)² du = log(h(s)²/h(s_a)²)`;
`(1 + ℓ/(C_pr qh'))^q ≤ 2^q(1 + ℓ/(C_pr qh))^q` for `h ≤ 2h'`. -/
def Stmt : Prop :=
(∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq c : ℝ, 0 < Cq ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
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
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x, ‖gp s ω x - m‖ ≤ Cq * (M : ℝ) ^ (-0.52 : ℝ)} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))) ∧
  (∀ b : ℝ, 0 < b → ∃ Cb : ℝ, 0 < Cb ∧ ∀ M : ℕ, 1 ≤ M → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ k : ℕ,
    heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M)) ∧
  ∀ (η sa u s : ℝ), 0 ≤ η → sa ≤ u → u ≤ s → 0 < 1 - s + η → heightLength (1 - s) η ≤ 2 * heightLength (1 - sa) η →
    IntervalIntegrable (fun t => heightLength (1 - t) η ^ 2) volume sa s ∧
    ∫ t in sa..s, heightLength (1 - t) η ^ 2 ≤ 2 * Real.log 2 ∧
    ∀ (Cpr q : ℝ), 1 ≤ Cpr → 1 ≤ q → ∀ x y : Fin 3 → ℤ,
      M6.sqProfile Cpr q (heightLength (1 - s) η) x y ≤ 2 ^ q * M6.sqProfile Cpr q (heightLength (1 - u) η) x y

end QD.M6TraceClaim
