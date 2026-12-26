module

public import QD.Defs.M1.Shifted

/-!
# Claim (13.23) (the dual vector and the differential of the continued difference): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M8DualClaim

/-- **Claim (13.23)**, proof of Lemma 13.9 (inside the proof of Lemma 13.9; used again at the proof of Lemma 13.10 in
Lemma 13.10). 

"Let `X̄_s` be the deterministic continuation of `X_{s₁}` for `s₁ ≤ s ≤ s'` ... For the indicator `f` of the complement of a lattice
ball, let `u_s := f + (s' - s) S X̄_{s'} f = (1 - (s' - s) S X̄_s)⁻¹ f`. This vector is known at `s₁` ... and `u̇_s = -S X̄_s u_s`.
Write the differential of `X_s` as `X_s S X_s ds + dN_s + Y_s ds` ... Along the continuous stretches,
`d((X_s - X̄_s)u_s) = X_s S (X_s - X̄_s) u_s ds + (dN_s + Y_s ds) u_s`."

Clause map (paper clause; Lean form; difference and reason):

* `X̄_s = continuation S (s - s₁) X₁` ((5.20)), for `s₁ ≤ s ≤ s'` where the continuation inverses exist (hypothesis:
  `1 - (s - s₁)X₁S` invertible on `[s₁, s']`, as in the paper's neighborhood).
* The vector identities for any site vector `f` (the paper's `f` is an indicator; the identities do not use it):
  `f + (s' - s) S X̄_{s'} f = (1 - (s' - s) S X̄_s)⁻¹ f` with that inverse existing, and `u̇_s = -S X̄_s u_s`
  (`HasDerivAt`, at interior times).
* The differential: the paper's `X_s` is a semimartingale; since `u_s` and `X̄_s` are deterministic and differentiable the product rule
  has no bracket term, and the identity is the pathwise identity for the finite-variation part. Stated for a differentiable path
  `X_s` with `Ẋ_s = X_sSX_s + Z_s` (`Z` standing for `dN_s/ds + Y_s`): `d/ds((X_s - X̄_s)u_s) = X_sS(X_s - X̄_s)u_s + Z_s u_s`.
  Difference: the Itô form `d(·) = ... + dN_s u_s` is not stated (no definition of the martingale part of `X_s` as a process);
  it follows from the pathwise identity for `X̄, u` and Itô's product rule with a finite-variation factor.

Uses: Lemma 13.9 (Grönwall in maximum norm), Lemma 13.10 (`q₁, q₂` ).

Not vacuous: `X₁ = 0`.

Words of the proof: `d/ds X̄_s = X̄_s S X̄_s`; `d/ds (1 - (s'-s)SX̄_s)⁻¹ f`; product rule. -/
def Stmt : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix σ σ ℝ) (X₁ : Matrix σ σ ℂ) (s₁ s' : ℝ), s₁ < s' →
    (∀ s, s₁ ≤ s → s ≤ s' → IsUnit (1 - ((s - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) →
    let Xbar : ℝ → Matrix σ σ ℂ := fun s => continuation S (s - s₁) X₁
    ∀ f : σ → ℂ,
      let u : ℝ → σ → ℂ := fun s => f + ((s' - s : ℝ) : ℂ) • (cplx S * Xbar s') *ᵥ f
      (∀ s, s₁ ≤ s → s ≤ s' →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx S * Xbar s)) ∧
        u s = (1 - ((s' - s : ℝ) : ℂ) • (cplx S * Xbar s))⁻¹ *ᵥ f) ∧
      (∀ s, s₁ < s → s < s' → HasDerivAt u (-((cplx S * Xbar s) *ᵥ u s)) s) ∧
      ∀ (X Z : ℝ → Matrix σ σ ℂ) (s : ℝ), s₁ < s → s < s' →
        HasDerivAt X (X s * cplx S * X s + Z s) s →
        HasDerivAt (fun t => (X t - Xbar t) *ᵥ u t)
          ((X s * cplx S * (X s - Xbar s)) *ᵥ u s + Z s *ᵥ u s) s

end QD.M8DualClaim
