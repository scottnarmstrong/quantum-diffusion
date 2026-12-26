module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Lemma 10.11 (rows of `X⁺ - K⁺`): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Rows

/-- **Lemma 10.11**.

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

* "On the event of Lemma 10.6": an event of probability at least `1 - (n+M)^{C_q}exp(-cM^{0.96})` (another statement's event cannot
  be a hypothesis; the statement asserts an event of the same size, with `C_q, c` chosen before the precision `ε`, so the event does not
  depend on `ε` beyond `M₀`).
* "uniformly up to the stopping time, the matrix `Z_s = X⁺_s - K⁺_s` satisfies `‖Z_s‖_{2→∞} + ‖Z_sᵗ‖_{2→∞} = o_M(1)√h`": for every
  `ε > 0` there is `M₀` such that for `M ≥ M₀`, at every live time and every row `x` and column `y`,
  `(∑_w |Z(x,w)|²)^{1/2} + (∑_w |Z(w,y)|²)^{1/2} ≤ ε√h` (the largest row norm plus the largest column norm; written per row and column so
  that the empty cube needs no `Nonempty` instance).

Satisfiable and not vacuous: at `s = 0`, `Z = 0`.

Uses: Proposition 10.1, Proposition 10.3 (Step 1 of the proof of (10.2), proof of Proposition 10.3).

Words of the paper's proof: `ϱ > 2`, `h_a = max(h(0), h/ϱ)`; the continuation `X̄_u` of `X⁺_{s_a}`, nonnegative, row sums `≤ Ch(u)²`;
(10.41) by Proposition 5.9; Gronwall with (10.25); (10.42); Lemma 5.6 ((10.43));
(10.44) from the Ward equations; `ϱ → ∞`. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq c : ℝ, 0 < Cq ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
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
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ x y : Λ,
        let Z := twoRes (G s ω) (G s ω)ᴴ - walkKernel S s m (conj m)
        √(∑ w, ‖Z x w‖ ^ 2) + √(∑ w, ‖Z w y‖ ^ 2) ≤ ε * √(h s)} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))

end QD.M6Rows
