module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk
public import QD.Defs.M7.Continuation

/-!
# Lemma 10.7 (comparison with the continuation on each doubling interval): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Relative

/-- **Lemma 10.7**, with the objects of §10.4 (proof Lemma 10.7).

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`,
`C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`. "The working order `q` is
sufficiently large depending on `b, C_pos`" (Step 3, proof of Lemma 10.7: `q > 5 + 2000(N + 5b/2)`), so `∃ q₀, ∀ q ≥ q₀` after
`C_H, C_pos, b`, then `C_mom, C_op`; the other values are allowed.

**Path form.** "Up to the stopping time" along the Brownian path `H_s = hermitianBM S W s` (`QD.IsBrownianFamily`): for any
process `gp` of trace fields, `Live s ω` says that at every `u ≤ s` the time `u` is in the range, `gp u ω` is the upper solution
(resp. the positive branch) with `H_u`, and `QD.M6.StoppingBounds` hold; since the solution is unique (Proposition 5.1), `gp` is then
the solution of the paper on `[0, s]`, and `G_s = shiftedResolvent H_s S s z (gp s)`. "Outside an event of probability at most `ε`"
is `P {ω | ¬ ∀ s, Live s ω → …} ≤ ε` (outer measure).

The exceptional probability "`(n+M)^{C_q}exp(-cM^{0.96})`" of the comparisons (§10.4) with `C_q, c` after all the choices.

Objects ((5.28), (5.20)): the data at a time `u` are `(v_u, X_u) = (Im g_u, X⁺_u)` (the trace gap
`QD.traceGap g ḡ = Im g` and `X⁺ = 𝒳(G, G^*)`), with `Δ = QD.specGap z z̄ = η`, `v_* = QD.vStarPair m m̄ = Im m`, on the singleton grid
(`𝒬 = QD.cellAverage (singletonGrid Λ)`). The doubling intervals: "Partition the time interval deterministically by doubling the length
from `h(0) = (1+η)^{-1/2}`, shortening the last interval if necessary": an interval starts at a time `s_a` with
`h(s_a) = 2^k h(0)`, `k ∈ ℕ`, and contains the times `s ≥ s_a` with `h(s) ≤ 2h(s_a)` (the last interval is the part of such an
interval in the range).

Clause map (paper clause; Lean form; difference and reason):

* "From the beginning of each doubling interval to every time reached in it, the distance of the actual data to the continuation of the
  initial data of the interval is at most `C_q M^{-0.516}`": `QD.M7.contErrorOpp S 𝒬 s s_a Δ v_* v_s X_s v_{s_a} X_{s_a}` (the distance
  `dist_{1-s}` between `(v_s, X_s)` and `(v_{s_a}, (1 - (s - s_a)X_{s_a}S)⁻¹X_{s_a})`); added (rule 3) the continuation inverse exists
  (proof, Step 1: "Both inverses in (10.26) have norm at most eight").
* "At `η = 0` the difference of the two matrices `𝒞` in the relative norm at the time reached is also at most `C_q M^{-0.516}`": the
  real comparison matrices `𝒞_τ = Tᵗ𝓕_τT` (`QD.comparisonC (transformT 𝒬 τ 0 v_* v) (transfer S τ X)`) of the actual data and of the
  continued data at `τ = 1 - s`, in `QD.relNorm (energyForm S τ 0)` (`‖·‖_τ` at `η = 0`); added (rule 3) the transfer of the continued
  data is defined (Step 1: "the inverse in (10.28) has norm at most two"; for the actual data it is a stopping bound).
* "The estimates hold simultaneously up to the stopping time outside an event of probability at most `(n+M)^{C_q}exp(-cM^{0.96})`".

Satisfiable and not vacuous: at `s = s_a` the continuation is the identity and both differences vanish.

Uses: `M6DistanceClaim` (summing the comparisons by Proposition 5.9 and Corollary 5.12, §10.4), hence Proposition 10.1, Proposition
10.3.

Words of the paper's proof: Step 1 (10.29) ((10.30), (10.21)); Step 2 the cancellation of Lemma 6.3,
boxes of side `h₀M^{0.002}` and (10.31); Step 3 Lemma 7.10, exponential conjugation, shell summation; Step 4 anchored parts and
Corollary 6.11; Step 5 (10.23), a mesh of horizons and Lemma 6.15, Lemma 6.16. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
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
    let 𝒬 := cellAverage (M6.singletonGrid Λ)
    let Δ : ℂ := specGap z (conj z)
    let vS : ℂ := vStarPair m (conj m)
    let v : ℝ≥0 → Ω → Λ → ℂ := fun u ω => traceGap (gp u ω) (fun x => conj (gp u ω x))
    let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun u ω => twoRes (G u ω) (G u ω)ᴴ
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ sa : ℝ≥0, sa ≤ s → (∃ k : ℕ, h sa = h 0 * 2 ^ k) → h s ≤ 2 * h sa →
        IsUnit (1 - ((s - sa : ℝ) : ℂ) • (X sa ω * cplx S)) ∧
        M7.contErrorOpp S 𝒬 s sa Δ vS (v s ω) (X s ω) (v sa ω) (X sa ω) ≤ ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) ∧
        (η = 0 →
          IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) (X sa ω) * (1 - cplx S))) ∧
          relNorm (energyForm S (1 - s) 0)
              (comparisonC (transformT 𝒬 (1 - s) 0 vS (v s ω)) (transfer S (1 - s) (X s ω)) -
                comparisonC (transformT 𝒬 (1 - s) 0 vS (v sa ω)) (transfer S (1 - s) (continuation S (s - sa) (X sa ω)))) ≤
            ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)))} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))

end QD.M6Relative
