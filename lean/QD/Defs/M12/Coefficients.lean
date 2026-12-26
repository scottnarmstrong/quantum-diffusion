module

public import QD.Defs.M11.Coefficients
public import QD.Defs.Setting.Lengths
public import QD.Defs.Observables.Laws

/-!
# The diffusion matrix at length `J`, the limit coefficients, the range of the coefficients, the spectral pairs of §17

Sources: ("From the coefficients of Proposition 16.1 we define the diffusion matrix at length
`J` by (17.1) `𝒟_{M,J}(E) := (2v_*(E)/ρ_J(E)) a_J(E)`") (17.2), Proposition 17.2 ("The pairs `(a_J, ρ_J)` converge to
a deterministic pair `(a_M, ρ_M)`. With `𝒟_M := 2v_* a_M/ρ_M`"), §17.2 (17.13); §16.8 (`𝒟_{M,J} := 2v_* a_J/ρ_J`).

**The coefficients at length `J`.** `a_J` is characterized (`QD.IsCoeffMatrixJ`) and `ρ_J = QD.massJ`, both for the law
`P = QD.inputLaw μ` of the inputs and a map `sol` of upper solutions at `(s_J, E + iJ^{-10})` (`QD.IsUpperSolutionChoice (timeOf J)
(auxParam E J) sol`). They are the named pair of Proposition 16.1. `𝒟_{M,J} = QD.diffusionMatrixOf (v_*(E))
ρ_J a_J` (first defined ); `QD.IsDiffusionMatrixJ` says that a matrix is it.

**`𝒟_M` is not defined here.** It is `QD.IsDiffusionMatrix` (`QD/Defs/Setting/Diffusion.lean`, (3.4), §3.5),
the earlier definition, through the limit coefficients `QD.AreLimitCoefficients` of Proposition 3.6. `QD.IsCoeffLimit` is the
limit `(a_J, ρ_J) → (a_M, ρ_M)` of Proposition 17.2; that its limit pair is the pair of `QD.AreLimitCoefficients`, so that
`QD.diffusionMatrixOf (v_*(E)) ρ a` is `𝒟_M(E)`, is a separate statement.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD

/-- The diffusion matrix `(2v/ρ) a` ((17.1), §17; §16.8): with `v = v_*(E)`, `ρ = ρ_J(E)` and `a = a_J(E)` it is
`𝒟_{M,J}(E)` (`QD.IsDiffusionMatrixJ`). `𝒟_M(E)` is `QD.IsDiffusionMatrix` (the same formula, with the pair of
`QD.AreLimitCoefficients`). -/
noncomputable def diffusionMatrixOf (v ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * v / ρ) • a

/-- `D` is the diffusion matrix at length `J`, `𝒟_{M,J}(E) = (2v_*(E)/ρ_J(E)) a_J(E)` ((17.1), §17; §16.8), for the
law `P` of the inputs and the map `sol` of upper solutions: `D = QD.diffusionMatrixOf (v_*(E)) ρ_J a` for a matrix `a` with
`QD.IsCoeffMatrixJ` (`a = a_J`, unique when it exists) and `ρ_J = QD.massJ P sol E J`. Statements assert
`QD.IsUpperSolutionChoice (timeOf J) (auxParam E J) sol`, `P = QD.inputLaw μ` and `|E| < 2`; existence of `a_J` is part of
Proposition 16.1. -/
def IsDiffusionMatrixJ {M : ℕ} (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ a, IsCoeffMatrixJ P sol E J a ∧ D = diffusionMatrixOf (vStarReal E) (massJ P sol E J) a

/-- `(a, ρ)` is the limit `(a_M, ρ_M)` of the coefficients `(a_J, ρ_J)` along the lengths `J_j = QD.lengthJ M B j` (Proposition
17.2, "The
pairs `(a_J, ρ_J)` converge to a deterministic pair `(a_M, ρ_M)`"), for the conductance law `μ` and the energy `E`: for every choice
of upper solutions at `(s_{J_j}, E + iJ_j^{-10})` (such choices exist), the matrices `a_{J_j}` exist for every `j`, and for every
choice of them `a_{J_j} → a` and `ρ_{J_j} → ρ`. So the predicate is false when some `a_{J_j}` does not exist. Existence of the
limit is part of Proposition 17.2; the limit is unique. That the limit pair satisfies `QD.AreLimitCoefficients` (so that
`QD.diffusionMatrixOf (v_*(E)) ρ a` satisfies `QD.IsDiffusionMatrix`, the paper's `𝒟_M`) is a further statement. -/
def IsCoeffLimit (μ : Measure Cond) (M : ℕ) (B E : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) : Prop :=
  ∀ sol : ℕ → UpperSolMap M,
    (∀ j, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) (sol j)) →
    (∀ j, ∃ A, IsCoeffMatrixJ (inputLaw μ) (sol j) E (lengthJ M B j) A) ∧
    ∀ A : ℕ → Matrix (Fin 3) (Fin 3) ℝ, (∀ j, IsCoeffMatrixJ (inputLaw μ) (sol j) E (lengthJ M B j) (A j)) →
      Tendsto A atTop (𝓝 a) ∧ Tendsto (fun j => massJ (inputLaw μ) (sol j) E (lengthJ M B j)) atTop (𝓝 ρ)

/-- The compact convex set of pairs `(ρ, a)` of (17.13) (§17.2): `½ ≤ ρ ≤ 2`, `a` symmetric and
`(c_*/4) Id ⪯ a ⪯ ½ Id`. -/
def InCoeffRange (cstar ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  1 / 2 ≤ ρ ∧ ρ ≤ 2 ∧ a.IsSymm ∧ IsLoewnerBetween (cstar / 4) (1 / 2) a

/-- `(z₁, z₂)` is a pair of (17.2) (§17) about the energy `E` at the length `J`, the scale `r` and the exponent `ν`:
`z₁ = E₁ + iη`, `z₂ = E₂ - iη` with `|E₁ - E| + |E₂ - E| ≤ J^ν r^{-2}` and `J^{-ν} ≤ r²η ≤ J^ν`. "In either order" (Proposition
17.1) the statements use `(z₁, z₂)` and `(z₂, z₁)`. -/
def IsM12Pair (J r ν E : ℝ) (z₁ z₂ : ℂ) : Prop :=
  ∃ E₁ E₂ η : ℝ, z₁ = (E₁ : ℂ) + (η : ℂ) * Complex.I ∧ z₂ = (E₂ : ℂ) - (η : ℂ) * Complex.I ∧
    |E₁ - E| + |E₂ - E| ≤ J ^ ν * r ^ (-2 : ℝ) ∧ J ^ (-ν) ≤ r ^ 2 * η ∧ r ^ 2 * η ≤ J ^ ν

end QD
