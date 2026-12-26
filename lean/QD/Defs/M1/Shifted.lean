module

public import QD.Defs.M1.Matrices

/-!
# The shifted resolvent, its branches, the resolvent of the walk and the continuation (§§2, 3, 5)

Sources: §2.2 ((2.2), (2.3), `K_s`), §3.1 (`K_s`, upper parameters, the
positive branch, `X⁺`, `X⁺⁺`, `h`), §5.1 ((5.1), (5.2)), §5.2 (`h`, `λ`, `K_s`, `Δ`, `v_*`),
§5.4 (`v`, the Ward identities (5.19), the continuation (5.20)).

The shifted resolvent is characterized by a fixed-point property, not constructed: `QD.SolvesShifted` says that a trial trace
field `g` solves (5.1); then `G_s = QD.shiftedResolvent … g`. Statements quantify over the solutions on the branch they need
(`QD.IsUpperSolution`, `QD.IsPositiveBranch`); existence and uniqueness are Proposition 5.1. At a lower parameter `z` the paper uses
the
adjoint at `z̄` (§3.1): `G_s(z) = G_s(z̄)^*`, and at a real energy `G_s(E - i0) = G_s(E + i0)^*` (§5.1).

Throughout, `S : Matrix σ σ ℝ` is the walk matrix, `s ∈ [0, 1]` the time and `τ = 1 - s`.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The matrix `H' - z - τ diag(S g)`, `τ = 1 - s`, whose inverse is the shifted resolvent (§5.1, §2.2). -/
def shiftedArg (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) :
    Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  H' - z • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g)

/-- The shifted resolvent `G_s(z) = (H' - z - τ diag(S g))⁻¹` for a given trace field `g` (§5.1). Lean's inverse is `0`
on singular matrices; `QD.SolvesShifted` asserts invertibility. -/
noncomputable def shiftedResolvent (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) :
    Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  (shiftedArg H' S s z g)⁻¹

/-- `g` solves the equation (5.1) of the shifted resolvent and its trace field: `H' - z - τ diag(S g)` is invertible and
`gₓ = M⁻¹ Tr(Pₓ G_s(z))` for every site (§5.1). -/
def SolvesShifted (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) : Prop :=
  IsUnit (shiftedArg H' S s z g) ∧ ∀ x, g x = siteTrace (shiftedResolvent H' S s z g) x

/-- The solution at an upper parameter (`Im z > 0`) with `Im g ≥ 0` (§3.1, Proposition 5.1; unique by
Proposition 5.1). -/
def IsUpperSolution (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) : Prop :=
  0 < z.im ∧ SolvesShifted H' S s z g ∧ ∀ x, 0 ≤ (g x).im

/-- The positive branch at a real energy `E` (§3.1, Proposition 5.1): for `s < 1`, a solution of (5.1) at
`z = E` with `S Im g > 0` for which `1 - τ X_s(E+i0, E+i0) S` is invertible; here `G_s(E + i0)` is the resolvent of this solution
and `X_s(E+i0, E+i0) = 𝒳(G, G)`. (Unique when it exists, Proposition 5.1.) -/
def IsPositiveBranch (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (E : ℝ) (g : σ → ℂ) : Prop :=
  s < 1 ∧ SolvesShifted H' S s (E : ℂ) g ∧ (∀ x, 0 < (S *ᵥ fun y => (g y).im) x) ∧
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S s (E : ℂ) g) (shiftedResolvent H' S s (E : ℂ) g) * cplx S))

/-- `λ = (msc(z₁) msc(z₂))⁻¹`, from the semicircle values `m₁ = msc(z₁)`, `m₂ = msc(z₂)` (§5.2). -/
noncomputable def walkLambda (m₁ m₂ : ℂ) : ℂ :=
  (m₁ * m₂)⁻¹

/-- The resolvent of the walk, `K_s(z₁, z₂) = (λ - s S)⁻¹ = (1/(msc(z₁) msc(z₂)) - s S)⁻¹` (§3.1, §5.2),
from the semicircle values `m₁, m₂` at the two parameters (for a real energy, `mscBoundary E` and its conjugate). Lean's inverse is `0`
on singular matrices. -/
noncomputable def walkKernel (S : Matrix σ σ ℝ) (s : ℝ) (m₁ m₂ : ℂ) : Matrix σ σ ℂ :=
  (walkLambda m₁ m₂ • (1 : Matrix σ σ ℂ) - (s : ℂ) • cplx S)⁻¹

/-- The length `h = (τ + η)^{-1/2}` (§3.1, §5.2); meaningful for `τ + η > 0`. -/
noncomputable def heightLength (τ η : ℝ) : ℝ :=
  (τ + η) ^ (-(1 / 2 : ℝ))

/-- `Δ = (z₁ - z₂)/(2i)` (§5.2), for the upper parameter `z₁` first. At a real energy (`z₁ = E + i0`, `z₂ = E - i0`) it
is `0`. -/
noncomputable def specGap (z₁ z₂ : ℂ) : ℂ :=
  (z₁ - z₂) / (2 * Complex.I)

/-- `v_*(z₁, z₂) = (msc(z₁) - msc(z₂))/(2i)` (§5.2), from the semicircle values `m₁, m₂`. -/
noncomputable def vStarPair (m₁ m₂ : ℂ) : ℂ :=
  (m₁ - m₂) / (2 * Complex.I)

/-- `v = (g(z₁) - g(z₂))/(2i)` (§5.4, §3.1), from the trace fields at the two parameters. -/
noncomputable def traceGap (g₁ g₂ : σ → ℂ) : σ → ℂ :=
  fun x => (g₁ x - g₂ x) / (2 * Complex.I)

/-- The pair `(v, X)` satisfies the two Ward identities (5.19) at time `τ`:
`X(Δ𝟙 + τ S v) = Xᵗ(Δ𝟙 + τ S v) = v` (§5.4). -/
def WardPair (S : Matrix σ σ ℝ) (τ : ℝ) (Δ : ℂ) (v : σ → ℂ) (X : Matrix σ σ ℂ) : Prop :=
  X *ᵥ (fun x => Δ + ((τ : ℂ) • (cplx S *ᵥ v)) x) = v ∧ Xᵀ *ᵥ (fun x => Δ + ((τ : ℂ) • (cplx S *ᵥ v)) x) = v

/-- The continuation of `X` from time `s` to `s' = s + δ`: `𝒴 = (1 - (s' - s) X S)⁻¹ X` (§5.4, (5.20); also
`𝒴 = 𝓡 X` of §6.1). Defined (by the paper) whenever the inverse exists; Lean's inverse is `0` otherwise. -/
noncomputable def continuation (S : Matrix σ σ ℝ) (δ : ℝ) (X : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (1 - (δ : ℂ) • (X * cplx S))⁻¹ * X

/-- The factor `𝓡 = (1 - (s' - s) X S)⁻¹` of the continuation (§6.1). -/
noncomputable def contFactorLeft (S : Matrix σ σ ℝ) (δ : ℝ) (X : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (1 - (δ : ℂ) • (X * cplx S))⁻¹

/-- The factor `𝓡' = (1 - (s' - s) S X)⁻¹` of the continuation (§6.1). -/
noncomputable def contFactorRight (S : Matrix σ σ ℝ) (δ : ℝ) (X : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (1 - (δ : ℂ) • (cplx S * X))⁻¹

end QD
