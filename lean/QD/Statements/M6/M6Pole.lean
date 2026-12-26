module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Lemma 10.10 (the pole level of a block): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Pole

/-- **Lemma 10.10**.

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

* "For `q` sufficiently large and `C_op` sufficiently large depending on `q, C_mom`": `∀ C_H, C_pos, b`, `∃ q₀, ∀ q ≥ q₀`, `∀ C_mom > 4`,
  `∃ C_op⁰ > 16, ∀ C_op ≥ C_op⁰`.
* "we have `λ ≤ 3C_op/4` up to the stopping time, with the same exceptional probability per block as in Lemma 10.9": for each
  block `(x, y)`, every `λ` with `QD.M6.IsPoleLevel C_op 𝒦_{xy} λ` (`𝒦_{xy} = QD.M6.scaledDilation C_pr q h G x y`; the level is unique,
  `M6PoleLevelClaim`) satisfies `λ ≤ 3C_op/4`, outside an event of probability at most `C exp(-cM/(1 + log M))`.

Satisfiable and not vacuous: at `s = 0` the level is at most `C_op/16 + |m|`.

Uses: Proposition 10.1, Proposition 10.3 (Step 3 of the proof of (10.2)).

Words of the paper's proof: Step 1 (10.38) (first variation `ξ'_ι = ∑ r_j³(L_ι)_{jj}/∑ r_j³`, convexity, power mean,
(10.39), the moment bound on the number of large eigenvalues); Step 2 the far interval with Lemma 10.8 and (10.7),
`∂_s log p ≥ qh²/8`; Step 3 the near interval with `f*f ≤ Ch` (`M6FfChClaim`) and (10.37); (10.22). -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos : ℝ, 0 < CH → 4 < Cpos → ∀ b : ℝ, 0 < b →
  ∃ q₀ : ℝ, 10003 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∀ Cmom : ℝ, 4 < Cmom → ∃ Cop₀ : ℝ, 16 < Cop₀ ∧ ∀ Cop : ℝ, Cop₀ ≤ Cop →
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
    ∀ x y : Λ,
      P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ lam : ℝ,
          M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (h s) (G s ω) x y) lam → lam ≤ 3 * Cop / 4} ≤
        ENNReal.ofReal (C * Real.exp (-(c * M / (1 + Real.log M))))

end QD.M6Pole
