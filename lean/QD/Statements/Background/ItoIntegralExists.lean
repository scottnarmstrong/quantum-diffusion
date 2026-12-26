module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral

/-!
# The Itô integral exists, is unique up to indistinguishability, is linear, and commutes with stopping
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.ItoIntegralExists

/-- **Existence, uniqueness, linearity and stopping of the Itô integral** `∑ᵢ ∫ Bᵢ dWᵢ` against a finite Brownian family, for
progressive integrands with values in a finite-dimensional real normed space (`QD.IsItoIntegral`, characterized in
`QD/Defs/M2/ItoIntegral.lean`).

Source: Revuz–Yor, Ch. IV, Thm. (2.2) and Prop. (2.4) (`(H·M)^T = H 1_{[0,T]}·M = H·M^T`); Karatzas–Shreve, Prop. 3.2.6–3.2.10
and Problem 3.2.27 (progressive integrands with `∫₀ᵗ H² ds < ∞` a.s.). No usual conditions are assumed: the local martingale clauses of
`QD.IsItoIntegralReal` hold for a version (`QD.IsContLocalMartingale`), built from the progressive dyadic version of `W` and
localized at the times `inf {t : ∫₀ᵗ ∑ ‖Bᵢ‖² ≥ n}`; versions are compared almost surely.

Clause map (textbook clause; Lean form; difference and reason):
* "`W` a `d`-dimensional `(ℱ_t)`-Brownian motion": `IsBrownianFamily P ℱ W` with `κ` finite (`Fintype κ`). The lattice family of
  `QD/Defs/M2/Directions.lean` is used through the finite subfamily of a cube (`fun ι => W ι.toLattice`).
* "`H` progressive, `∫₀ᵗ |H_s|² ds < ∞` a.s. for every `t` ⇒ `H·W` exists": clause 1, `∃ I, IsItoIntegral P ℱ W B I`.
* "unique up to indistinguishability": clause 2, `∀ᵐ ω, ∀ t, I t ω = I' t ω`.
* "integrands equal `ds ⊗ dP`-a.e. have indistinguishable integrals": clause 3 (pathwise form: for a.e. `ω`, equal for a.e. `s`).
* "linear in the integrand": clause 4.
* "`(H·W)^τ = (H 1_{[0,τ]})·W`": clause 5, with an existential version `J` (the stopped process `stoppedProcess I τ` itself need
  not be adapted when `I` is only almost surely continuous, so the clause asserts that the integral of the stopped integrand is
  indistinguishable from it). The paper's integrands "set to zero after a stopping time" (Lemma 6.6) are of this form.

Uses: the stochastic integrals of Lemma 6.6 and (6.22) (§6.5); the martingale parts
of Lemma 6.1, Lemma 6.2; the increments of groups of roots (§7.1) and
`Δᵢ` (§7.6, proof of Lemma 7.13); the martingales `Y_m` of the tests (§8.5, proof of Lemma 8.17, proof of Proposition 8.11), "extend
the integrands by zero
after the stopping time" (proof of Proposition 7.1, proof of Proposition 11.5), `Y_m` and `dN_s` in the proof of Lemma 13.9; every
`dW_ι` in §§10-14, 18.
Every statement in which `QD.IsItoIntegral` occurs as a conclusion needs clause 1 to be non-vacuous, and clause 2 makes "the"
integral well defined up to null sets. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ B : κ → ℝ≥0 → Ω → E, (∀ i, IsStronglyProgressive ℱ (B i)) →
      (∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B i s.toNNReal ω‖ ^ 2) volume 0 t) →
      ∃ I : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W B I) ∧
    (∀ (B : κ → ℝ≥0 → Ω → E) (I I' : ℝ≥0 → Ω → E), IsItoIntegral P ℱ W B I → IsItoIntegral P ℱ W B I' →
      ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω) ∧
    (∀ (B B' : κ → ℝ≥0 → Ω → E) (I I' : ℝ≥0 → Ω → E),
      (∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → B i s.toNNReal ω = B' i s.toNNReal ω) →
      IsItoIntegral P ℱ W B I → IsItoIntegral P ℱ W B' I' → ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω) ∧
    (∀ (B B' : κ → ℝ≥0 → Ω → E) (I I' : ℝ≥0 → Ω → E) (a a' : ℝ),
      IsItoIntegral P ℱ W B I → IsItoIntegral P ℱ W B' I' →
      IsItoIntegral P ℱ W (fun i t ω => a • B i t ω + a' • B' i t ω) (fun t ω => a • I t ω + a' • I' t ω)) ∧
    ∀ (B : κ → ℝ≥0 → Ω → E) (I : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
      IsItoIntegral P ℱ W B I →
      ∃ J : ℝ≥0 → Ω → E,
        IsItoIntegral P ℱ W (fun i t ω => {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (B i t) ω) J ∧
          ∀ᵐ ω ∂P, ∀ t, J t ω = stoppedProcess I τ t ω

end QD.ItoIntegralExists
