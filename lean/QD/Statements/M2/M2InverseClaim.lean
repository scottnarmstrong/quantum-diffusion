module

public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M2.Directions
public import QD.Defs.M1.Shifted

/-!
# Claim `M2InverseClaim` (the differential of the inverse shifted resolvent, (6.1)): the exact statement

Matrix-valued time integrals are taken entrywise: a matrix process is read in the Pi type `ι → ι → ℂ` (a real normed space), and
the result is read back with `Matrix.of`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M2InverseClaim

/-- **Claim `M2InverseClaim`**, §6 ((6.1); the rest is the section's setting and
prose).

Clause map (paper clause; Lean form; difference and reason):

* "For a Hermitian semimartingale `H'_s` in place of `H^Λ_s` in (2.2)": the probability setting of Lemma 6.6
  (Brownian family `W` for `ℱ`, finite index `κ`), a stopping time `σ` and a start `s₀`; `H'` with
  `H'_t = H'_{s₀} + (N_t - N_{s₀}) + ∫_{s₀}^t D_H` for `s₀ ≤ t ≤ σ` (almost surely), `N` the Itô integral of `B_H`, `D_H`
  almost surely integrable on `[s₀, t]` for `t ≤ σ` (only up to the stopping time; weakened).
  Hermiticity is not used by the identity and is not assumed (more general).
* "the inverse of the shifted resolvent `G = G_s(z)`": `G_s^{-1} = QD.shiftedArg (H'_s) S s z (g_s)
  = H'_s - z - τ diag(Sg_s)`, `τ = 1 - s`; the trace field `g` is a semimartingale `g_t = g_{s₀} + (N^g_t - N^g_{s₀}) + ∫ D_g`
  with `N^g` the Itô integral of `β_g` (in the paper this is the trace of `G`, whose semimartingale property is Lemma 6.1; the
  identity holds for every semimartingale `g`, so the equation `SolvesShifted` is not needed and not assumed: more general).
  `S` is any real site matrix on a finite set of sites (more general than the walk matrix of a cube).
* "has differential `d(G^{-1}) = dH'_s + diag(Sg) ds - τ diag(S dg)`": the martingale part of `G^{-1}` is the Itô integral of
  `B_H,ι - τ_s diag(Sβ_{g,ι})` and its drift is `D_H + diag(Sg) - τ diag(S D_g)`: there is `N^A` with
  `QD.IsItoIntegral` of that integrand, the drift is almost surely locally integrable up to `σ` (asserted), and almost
  surely for `s₀ ≤ t ≤ σ`, `G_t^{-1} = G_{s₀}^{-1} + (N^A_t - N^A_{s₀}) + ∫_{s₀}^t drift`.

Satisfiable and not vacuous: constant `H'` and `g` with zero integrands and integrals.

Uses: Lemma 6.1 (proof: "the inverse rule applied to (6.1)"), Lemma 6.3 (proof, Step 2).

Words of the paper's justification: none beyond the statement (product rule with the deterministic factor `τ = 1 - s`). -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (S : Matrix Λ Λ ℝ) (z : ℂ),
  ∀ (s₀ : ℝ≥0) (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ →
  ∀ (H NH DH : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (BH : κ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g Ng Dg : ℝ≥0 → Ω → Λ → ℂ) (βg : κ → ℝ≥0 → Ω → Λ → ℂ),
    IsItoIntegral P ℱ W BH NH → IsItoIntegral P ℱ W βg Ng →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (DH s.toNNReal ω)) volume s₀ t ∧
      IntervalIntegrable (fun s : ℝ => Dg s.toNNReal ω) volume s₀ t) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
      H t ω = H s₀ ω + (NH t ω - NH s₀ ω) +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (DH s ω)) s₀ t) ∧
      g t ω = g s₀ ω + (Ng t ω - Ng s₀ ω) + timeIntegral (fun s => Dg s ω) s₀ t) →
    let A : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedArg (H t ω) S t z (g t ω)
    let drift : ℝ≥0 → Ω → Λ × Fin M → Λ × Fin M → ℂ := fun s ω =>
      Matrix.of.symm (DH s ω + orbDiag (cplx S *ᵥ g s ω) - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ Dg s ω))
    ∃ NA : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      IsItoIntegral P ℱ W (fun i s ω => BH i s ω - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ βg i s ω)) NA ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        IntervalIntegrable (fun s : ℝ => drift s.toNNReal ω) volume s₀ t ∧
        A t ω = A s₀ ω + (NA t ω - NA s₀ ω) + Matrix.of (timeIntegral (fun s => drift s ω) s₀ t)

end QD.M2InverseClaim
