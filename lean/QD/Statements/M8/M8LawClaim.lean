module

public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Claim `M8LawClaim` (the conditioned law as a drifted Brownian path, (13.8)): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8LawClaim

/-- **Claim `M8LawClaim`**, §13.2 ((13.8)).

"Denote by `P'` the law conditional on failure ... With respect to the filtration of the original driving Brownian motions,
completed under `P'`, we have `H_s = Ĥ_s + ∫_0^s Ḣ_u du`, `E'∫_0^{s_fin} M‖Ḣ_u‖²_HS du ≤ CΘ`. Here `Ḣ` is adapted and supported on
the site and nearest-neighbor blocks. The driving motions of `Ĥ` are independent Brownian motions under `P'`, with increments after
every `s` independent of the information at `s` in this filtration." Proof: Föllmer's representation with
`E'∫|b|² = 2 log(1/p)`; the directions have squared HS norms at most `C/M`.

Clause map (paper clause; Lean form; difference and reason):

* Setting: a field with (C3), the cube `Λ`, `S = walkMatrix c Λ`, a Brownian family `W` for `ℱ` under `P`, the path from zero
  `H_s = hermitianBM S W s`, a final time `0 < s_fin ≤ 1`. "Suppose the conclusion of Proposition 13.2 fails with probability
  greater than
  `e^{-2Θ}`": any event `F`, measurable at `s_fin`, with `P(F) > e^{-2Θ}`, `Θ ≥ 1` (the claim does not use what `F` is);
  `P' = P[·|F]` (Mathlib's `cond`).
* "the filtration ... completed under `P'`": a filtration `ℱ'` containing `ℱ` (`∃`); the driving motions `Ŵ` form a Brownian
  family for `ℱ'` under `P'` (`IsBrownianFamily`, which contains independence of the increments after `s` from `ℱ'_s`).
* "`Ḣ` is adapted and supported on the site and nearest-neighbor blocks": `Ḣ_u` is `ℱ'_u`-measurable, Hermitian and of range one
  (`IsRangeOne`). Added: `u ↦ Ḣ_u(ω)` is interval integrable on `[0, s_fin]` for `P'`-almost every `ω`.
* "`H_s = Ĥ_s + ∫_0^s Ḣ_u du`": `P'`-almost surely, for all `s ∈ [0, s_fin]`,
  `H_s = hermitianBM S Ŵ s + M8.driftIncrement Ḣ 0 s`.
* "`E'∫_0^{s_fin} M‖Ḣ_u‖²_HS du ≤ CΘ`": as a lower Lebesgue integral (no integrability junk), `C` absolute.

Uses: the proof of Proposition 13.2 ((13.9), `M8InitlawClaim`).

Not vacuous: `F = Ω` (`Ḣ = 0`, `Ŵ = W`).

Words of the proof: relative entropy `log(1/p)` of the conditioned law; Föllmer's representation (Lehec 2010, Thm. 2);
orthogonality of the Hermitian directions with `‖V_ι‖²_HS ≤ C/M`. -/
def Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, 0 < c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sF : ℝ≥0), 0 < sF → (sF : ℝ) ≤ 1 →
  ∀ Θ : ℝ, 1 ≤ Θ →
  ∀ F : Set Ω, MeasurableSet[ℱ sF] F → ENNReal.ofReal (Real.exp (-(2 * Θ))) < P F →
    let S := walkMatrix c Λ
    let P' := P[|F]
    ∃ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ t : ℝ≥0, ∀ A : Set Ω, MeasurableSet[ℱ t] A → MeasurableSet[ℱ' t] A) ∧
      IsBrownianFamily P' ℱ' What ∧
      (∀ u : ℝ≥0, Measurable[ℱ' u] (Hdot u)) ∧
      (∀ u ω, (Hdot u ω).IsHermitian ∧ IsRangeOne (Hdot u ω)) ∧
      (∀ᵐ ω ∂P', ∀ p q, IntervalIntegrable (fun u => Hdot u ω p q) volume 0 sF) ∧
      (∀ᵐ ω ∂P', ∀ s : ℝ≥0, s ≤ sF →
        hermitianBM S W s ω = hermitianBM S What s ω + M8.driftIncrement (fun u => Hdot u ω) 0 s) ∧
      ∫⁻ ω, (∫⁻ u in Set.Icc (0 : ℝ) sF, ENNReal.ofReal ((M : ℝ) * hsNorm (Hdot u ω) ^ 2)) ∂P' ≤ ENNReal.ofReal (C * Θ)

end QD.M8LawClaim
