module

public import QD.Defs.M2.Directions
public import QD.Defs.M1.Walk

/-!
# Claim `M7aBlockNetsClaim` (Gaussian bound on block increments): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.M7aBlockNetsClaim

/-- **Claim `M7aBlockNetsClaim`**, proof of Lemma 11.2 (inside the proof of Lemma 11.2; reused at
the proof of Proposition 12.4 in Proposition 12.4 and the proof of Lemma 14.21).

"On each block, a scalar test of the increment against two unit vectors has quadratic variation at most `C/(MJ²)` over the
remaining time `J^{-2}`. The Gaussian maximal inequality on fixed `1/4`-nets at both ends bounds every block increment by `R²/20`
except on an event of probability at most `Cn³exp(CM - cMJ²R⁴)`."

Clause map (paper clause; Lean form; difference and reason):

* Setting: a cube `Λ` of side `n`, a field `c` with values in `[0, 1]` and `S = walkMatrix c Λ` (entries at most one, as under
  (C3)), `M ≥ 1`, a Brownian family `W` for `ℱ`, the input path `H'` on a Brownian interval `[s₀, s₁]`.
* General duration `t = s₁ - s₀` (`J^{-2}` there) and threshold `a > 0` (`R²/20` there); the exponent `CM - cMa²/t` is
  `CM - cMJ²R⁴` at these values (`c` absorbs `1/400`).
* "except on an event of probability at most": conditionally on `ℱ_{s₀}` (the users apply it given the path through `s_J` or
  `s_{L₀}`): for `A ∈ ℱ_{s₀}`, `P(A ∩ {∃ s ∈ [s₀, s₁], x, y, ‖(H'_s - H'_{s₀})_{xy}‖ > a}) ≤ C n³ exp(CM - cMa²/t) P(A)`. "every
  block increment": all times in the interval and all pairs of sites (the increment blocks vanish unless `x = y` or `{x, y}` is a
  bond).

Uses: Lemma 11.2, Proposition 12.4, Lemma 14.21.

Not vacuous: `A = ∅`; for `a² ≫ t` the bound is below `P(A)`.

Words of the proof: quadratic variation `C t/M` of `⟨u, (H'_s - H'_{s₀})_{xy} v⟩`; Doob/Gaussian maximal inequality; `1/4`-nets of
cardinality `e^{CM}` at both ends; union over `Cn³` blocks. -/
def Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ (cf : Cond), (∀ x j, 0 ≤ cf x j ∧ cf x j ≤ 1) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (s₀ s₁ : ℝ≥0), s₀ < s₁ →
  ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix cf Λ) W H' s₀ s₁ →
  ∀ a : ℝ, 0 < a →
  ∀ A : Set Ω, MeasurableSet[ℱ s₀] A →
    P (A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ ∃ x y : Λ, a < matOpNorm (block (H' s ω - H' s₀ ω) x y)}) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (C * M - c * M * a ^ 2 / ((s₁ : ℝ) - s₀))) * P A

end QD.M7aBlockNetsClaim
