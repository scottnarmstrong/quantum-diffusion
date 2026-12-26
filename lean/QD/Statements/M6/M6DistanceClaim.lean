module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Text claim `M6DistanceClaim` ((10.32), the relative error, the displacement errors): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6DistanceClaim

/-- **Text claim `M6DistanceClaim`**, §10.4.

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`, `C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; in the first conjunct `q ≥ q₀(b, C_pos)` (see the clause map).

**Path form.** "Up to the stopping time" along the Brownian path `H_s = hermitianBM S W s` (`QD.IsBrownianFamily`): for any
process `gp` of trace fields, `Live s ω` says that at every `u ≤ s` the time `u` is in the range, `gp u ω` is the upper solution
(resp. the positive branch) with `H_u`, and `QD.M6.StoppingBounds` hold; since the solution is unique (Proposition 5.1), `gp` is then
the solution of the paper on `[0, s]`, and `G_s = shiftedResolvent H_s S s z (gp s)`. "Outside an event of probability at most `ε`"
is `P {ω | ¬ ∀ s, Live s ω → …} ≤ ε` (outer measure).

The exceptional probability "`(n+M)^{C_q}exp(-cM^{0.96})`" of the comparisons (§10.4) with `C_q, c` after all the choices.

Clause map (paper clause; Lean form; difference and reason):

* ((10.32)) "`dist((Im g, X⁺_s), (Im msc 𝟙, K⁺_s)) ≤ C_q M^{-0.516}(1 + log M)`": `QD.distFromWalk` on the singleton grid, as in
  `QD.M6.StoppingBounds`.
* "At `η = 0` … The relative error starts at zero and satisfies the same bound": `QD.relError S (1-s) T⁰ X⁺` with `T⁰ = QD.realT`
  (the transfer is defined: a stopping bound).
* "This bounds each displacement error by `C_q M^{-0.4802} ≤ M^{-0.47}`": `QD.displacementError (1-s) η i X⁺ K⁺ ≤ M^{-0.47}` for the three
  directions (for `M ≥ M₀`).
* All up to the stopping time, outside the event of the comparisons ("We work on the events of the preceding estimates").
* the distance and the relative error come from the comparisons of Lemma 10.7, which
  need the working order `q` sufficiently large depending on `b, C_pos` (§10.2, proof of Lemma 10.7): first conjunct, with `∃ q₀, ∀ q ≥ q₀`
  after
  `C_H, C_pos, b`. The displacement errors (§10.4) follow from the stopping bounds at every `q ≥ 10003`: second
  conjunct, with the original prefix.

Satisfiable and not vacuous: at `s = 0` the distance and the errors vanish.

Uses: Proposition 10.1, Proposition 10.3 (§10.7: the distance and relative error bounds are strict improvements of the stopping bounds; the
displacement errors).

Words of the paper: the second assertion of Proposition 5.9 at the doubling times; Lemma 10.7; the data at zero continue to the
reference; Corollary 5.12; (10.23); `‖Z‖ ≤ M^{-0.49}h²`, the weighted matrix with `((xᵢ - yᵢ)/h)^{10000}`, shell summation, Schur's
test, `q ≥ 10003`, (6.14) of Lemma 6.4. -/
def Stmt : Prop :=
  (∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos : ℝ, 0 < CH → 4 < Cpos → ∀ b : ℝ, 0 < b →
  ∃ q₀ : ℝ, 10003 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∀ Cmom Cop : ℝ, 4 < Cmom → 16 < Cop →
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
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => shiftedResolvent (H s ω) S s z (gp s ω)
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω →
        distFromWalk S (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) (gp s ω) (fun x => conj (gp s ω x))
            (twoRes (G s ω) (G s ω)ᴴ) ≤ ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)) ∧
        (η = 0 → relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E (gp s ω)) (twoRes (G s ω) (G s ω)ᴴ) ≤
          ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)))} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))) ∧
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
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
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => shiftedResolvent (H s ω) S s z (gp s ω)
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω →
        ∀ i : Fin 3, displacementError (1 - s) η i (twoRes (G s ω) (G s ω)ᴴ) (walkKernel S s m (conj m)) ≤
          (M : ℝ) ^ (-0.47 : ℝ)} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))

end QD.M6DistanceClaim
