module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted

/-!
# Claim `M2GapClaim` (sufficient conditions for (6.17)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2GapClaim

/-- **Claim `M2GapClaim`**, §6.4.

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field, a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `M` orbitals; the
  real part of the parameter in the bulk interval `I = [a, b] ⊂ (-2, 2)`, `η = Im z ∈ [0, 1]`; at `η = 0` the limit `E + i0`
  (only for `τ > 0` ); the time `s ∈ [0, 1]`, `τ = 1 - s`.
* "the following bound at the current upper parameter, ((6.17)) `‖𝓘‖ + τ‖X⁺_s‖ ≤ C₀`": with `X⁺ = 𝒳(G, G^*)`,
  `X⁺⁺ = 𝒳(G, G)` (`QD.twoRes`), `𝓘 = (Id - τX⁺⁺S)^{-1}` (`QD.traceSolve`); the conclusion asserts `IsUnit (1 - τX⁺⁺S)` (so
  `𝓘` is the true inverse, not Lean's junk `0`) and the bound.
* "It holds with `C₀` depending only on `I`": `∃ C₀ ε₂` after `I` and before `c_*` and all data.
* "if `‖X⁺_s‖ ≤ 4h²` and `‖X⁺⁺_s - K⁺⁺_s‖ ≤ ε₂h²` with `ε₂` sufficiently small depending on `I`": `h = (τ + η)^{-1/2}`
  (`QD.heightLength`, `τ + η > 0`), `K⁺⁺_s = (msc(z)^{-2} - sS)^{-1}` (`QD.walkKernel S s m m` with `m = QD.scStieltjes z` for
  `η > 0`, `m = QD.mscBoundary E` at `η = 0`; invertible for bulk parameters, so no junk); `∃ ε₂ > 0`.
* `M ≥ 1` orbitals (standing, §6; side condition of `QD.twoRes`/`QD.traceSolve`; added).
* Generalization: `G` is any orbital matrix (the paper's is the resolvent at the current parameter). The justification
  (§6.4) uses only the two hypotheses, `0 ⪯ S ⪯ Id` and the bulk bounds on `msc`, so the claim holds for every `G`; the
  paper's case is an instance.

Satisfiable and not vacuous: one-site cube, `M = 1`, `S = 1`, `s = 0`, `z = 0 + i0` (`E = 0 ∈ I` for `I ∋ 0`): `msc = i`,
`K⁺⁺ = -1`, and `G = i` gives `𝒳(G, G) = -1 = K⁺⁺`, `𝒳(G, G^*) = 1 ≤ 4h² = 4`. The paper's resolvents under the evolution bounds
(§8.3, §10.2, proof of Lemma 7.3) meet the hypotheses.

Uses: Lemma 6.5 (hypothesis (6.17)) ("the last two estimates in (8.9) give (6.17) for sufficiently
small `ε₂`").

Words of the paper's justification: `(Id - τK⁺⁺S)^{-1} = (Id - s msc²S)(Id - msc²S)^{-1}`, bounded since `Im msc ≥ c(I)`,
`|msc| ≤ 1`; `τh² ≤ 1`; Neumann series. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C₀ ε₂ : ℝ, 0 < C₀ ∧ 0 < ε₂ ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (z : ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    0 ≤ s → s ≤ 1 → z.re ∈ Set.Icc a b → 0 ≤ z.im → z.im ≤ 1 → 0 < (1 - s) + z.im →
    let S := walkMatrix c Λ
    let m : ℂ := if 0 < z.im then scStieltjes z else mscBoundary z.re
    let h := heightLength (1 - s) z.im
    matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 → matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * h ^ 2 →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
        matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ C₀

end QD.M2GapClaim
