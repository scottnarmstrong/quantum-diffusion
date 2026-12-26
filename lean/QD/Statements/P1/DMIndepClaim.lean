module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Defs.Calculus

/-!
# Text claim `DMIndepClaim` (`𝒟_M` does not depend on the interval; the limit coefficients are unique): the exact statement

Source: §3.5, with the
argument of §4.1.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral

namespace QD.DMIndepClaim

/-- **Text claim `DMIndepClaim`**, §3.5: "By the second assertion of Proposition 3.6, it [`𝒟_M(E)`] does not depend on the
interval `I ∋ E` used in the construction."

Reading. With `𝒟_M` characterized (`QD.IsDiffusionMatrix`, from `QD.AreLimitCoefficients`, the second assertion of
Proposition 3.6), no interval enters the definition, and the content of the claim is that the characterization determines the
pair: two pairs `(a, ρ)`, `(a', ρ')` with the property at the same energy are equal. This is the argument the paper gives at
§4.1 ("This form determines the continuous function `𝗆`. Its value at `ξ = 0` is `ρ_M v_*`, and
`1/𝗆(ξ) - 1/𝗆(0) = ξ·a_Mξ/ρ_M²`. Hence the form determines `ρ_M` and the symmetric matrix `a_M`"), and the source check asks for
it as its own lemma. It also covers uniqueness and independence of the interval.

Clause map:
* Setting (the standing assumptions of §3.4 ): `IsAdmissibleLaw μc cstar R`, any `M`, a probability space carrying
  `(cf, H)` with `P.map cf = μc` and `IsConditionalHamiltonian M P cf H`, a family `Φ` of Borel calculi (a.s.), a bulk energy
  `-2 < E < 2` (so that `v_*(E) > 0`, the side condition of `AreLimitCoefficients`).
* "does not depend on the interval": `AreLimitCoefficients P Φ E a ρ → AreLimitCoefficients P Φ E a' ρ' → a = a' ∧ ρ = ρ'`, and
  consequently `IsDiffusionMatrix P Φ E D → IsDiffusionMatrix P Φ E D' → D = D'`.

Uses: Proposition 3.7 and Proposition 3.8 (their proofs identify the `𝒟_M` of Proposition 21.1, Proposition 17.2, built on
other intervals, with the statement's `𝒟_M`), Theorem 3, Theorem 1 (§4.1, 138: one function `𝒟_M` on `I'`, in
Proposition 3.7 and in Proposition 3.8 on `I' + [-δ_0, δ_0]`; the symmetry argument ).

Not vacuous: constant conductances; the canonical space. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ M : ℕ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
    P.map cf = μc → IsConditionalHamiltonian M P cf H →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
    ∀ E : ℝ, -2 < E → E < 2 →
      (∀ (a a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ ρ' : ℝ),
        AreLimitCoefficients P Φ E a ρ → AreLimitCoefficients P Φ E a' ρ' → a = a' ∧ ρ = ρ') ∧
      ∀ D D' : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrix P Φ E D → IsDiffusionMatrix P Φ E D' → D = D'

end QD.DMIndepClaim
