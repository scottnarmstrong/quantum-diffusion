module

public import QD.Defs.M2.Directions

/-!
# The coefficients of the differentials along the Brownian path (§6)

All objects are deterministic functions of the current resolvent `G` (an orbital matrix: `G_s(z)` for an upper parameter, or
`G_s(z̄)^*` for a lower one; the same formulas then take the adjoints and conjugate the trace coefficients, as Lemma 6.1 states),
the walk matrix `S` (whose entries also give the directions `V_ι = QD.direction S ι`) and the time `s` (`τ = 1 - s`).

Sources: §6.1 ((6.3), (6.4)) (`𝒲`, the input drift (6.6)) (`𝒳`, `N_ι`, `Ψ_b`, (6.7): `𝓡`, `𝓡'`, `𝒴` are `QD.contFactorLeft`,
`QD.contFactorRight`,
`QD.continuation`).

The paper defines `𝓘` where `1 - τ X⁺⁺_s S` is invertible ("suppose `Id - τ X⁺⁺_s S` is invertible" ): statements
assert it; Lean's inverse is `0` otherwise.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site vector `(⟨Z⟩ₓ)ₓ` of normalized traces at the sites. -/
noncomputable def siteTraces (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  fun x => siteTrace Z x

/-- `𝓘 = (1 - τ X⁺⁺_s S)⁻¹` with `X⁺⁺_s = 𝒳(G, G)` (§6.1, (6.3)). -/
noncomputable def traceSolve (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S))⁻¹

/-- The martingale coefficient of the trace field in the direction `V`: `f_ι = -𝓘 ⟨G V_ι G⟩` (§6.1). -/
noncomputable def traceCoeff (S : Matrix Λ Λ ℝ) (s : ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  -(traceSolve S s G *ᵥ siteTraces (G * V * G))

/-- The modified direction `V'_ι = V_ι - τ diag(S f_ι)` (§6.1). -/
noncomputable def modDirection (S : Matrix Λ Λ ℝ) (s : ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  V - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G V)

/-- `Υ⁰_b = ∑_{ι ∈ b} (V'_ι G V'_ι - V_ι G V_ι)` (§6.1, (6.4)). -/
noncomputable def upsilonZero (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
    (modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) - direction S ι * G * direction S ι)

/-- The drift of the trace field at the root `b`: `f^dr_b = 𝓘 ⟨G Υ⁰_b G⟩` (§6.1). -/
noncomputable def rootTraceDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : Λ → ℂ :=
  traceSolve S s G *ᵥ siteTraces (G * upsilonZero S s G b * G)

/-- `Υ_b = Υ⁰_b + τ diag(S f^dr_b)` (§6.1). -/
noncomputable def upsilon (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  upsilonZero S s G b + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ rootTraceDrift S s G b)

/-- The drift of `G` at the root `b`: `𝒲_b = G Υ_b G` (§6.1). -/
noncomputable def rootDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  G * upsilon S s G b * G

/-- The drift of `G`: `𝒲 = G Υ G` with `Υ = ∑_b Υ_b` (§6.1, Lemma 6.1). -/
noncomputable def resolventDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  G * (∑ b : Root Λ, upsilon S s G b) * G

/-- The drift of the trace field added by an input drift `H'_dr ds`: `f_dr = -𝓘 ⟨G H'_dr G⟩` (Lemma 6.1). -/
noncomputable def inputTraceDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  -(traceSolve S s G *ᵥ siteTraces (G * Hdr * G))

/-- The drift of `G` added by an input drift `H'_dr ds`: `-G (H'_dr - τ diag(S f_dr)) G` (Lemma 6.1). -/
noncomputable def inputDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G Hdr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  -(G * (Hdr - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ inputTraceDrift S s G Hdr)) * G)

/-- The martingale coefficient `G'_ι = -G V'_ι G` of the shifted resolvent in the direction `ι` ((6.5), Lemma 6.1:
`dG = -∑_ι G V'_ι G dW_ι + 𝒲 ds`), with the modified direction `V'_ι = QD.modDirection`. -/
noncomputable def resolventNoise (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  -(G * modDirection S s G (direction S ι) * G)

/-- The martingale coefficient `N_ι` of `X = 𝒳(G₁, G₂)` in the direction `ι` (§6.1): the sum of the two terms obtained by
replacing one factor by its martingale coefficient `G'_ι = -G_i V'_ι G_i` (`QD.resolventNoise`, each evaluated at its own
parameter). -/
noncomputable def pairNoise (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix Λ Λ ℂ :=
  twoRes (resolventNoise S s G₁ ι) G₂ + twoRes G₁ (resolventNoise S s G₂ ι)

/-- `Ψ_b` (§6.1): the two terms with `𝒲_b` in one place, plus, summed over `ι ∈ b`, the terms with the martingale
coefficients of the same `ι` in both places, omitting the product in which both directions are unmodified. -/
noncomputable def pairRootDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Matrix Λ Λ ℂ :=
  twoRes (rootDrift S s G₁ b) G₂ + twoRes G₁ (rootDrift S s G₂ b) +
    ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
      (twoRes (G₁ * modDirection S s G₁ (direction S ι) * G₁) (G₂ * modDirection S s G₂ (direction S ι) * G₂) -
        twoRes (G₁ * direction S ι * G₁) (G₂ * direction S ι * G₂))

end QD
