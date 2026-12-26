module

public import QD.Defs.M1.Matrices

/-!
# Columns of the shifted resolvent, the fourth-power hypothesis, `R = L^{ν₀}`, normalized Schatten norms (§7)

Sources: ((7.1): the weights `pₓ = ‖G_{x x₀} ψ‖²` and the bound `‖p‖₂ ≤ υh`, required "at
every site, for every unit vector and in both orientations, that is, for `G` and `G^*`"), §7.1 (`R := L^{ν₀}`),
§7.2 (`‖Y‖_{m,M}`, the Schatten norm of order `m` computed with the trace `M⁻¹ Tr`). The same weights, for the displaced
resolvent `G^{(k)}`, are `p^{(k)}ₓ` of Definition 8.3 ((8.1)).

Vectors of `ℂ^M` are functions `Fin M → ℂ`; their Euclidean norm is written out (`QD.M3.euclidNormSq`), since the norm of
`Fin M → ℂ` in Lean is the sup norm. Orbital matrices are `Matrix (σ × Fin M) (σ × Fin M) ℂ`, blocks `QD.block`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M3

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] {M : ℕ}

/-- The squared Euclidean norm `∑ᵢ |vᵢ|²` of a complex vector with finitely many coordinates. -/
noncomputable def euclidNormSq (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- `ψ` is a unit vector for the Euclidean norm. -/
def IsUnitVec (ψ : ι → ℂ) : Prop :=
  euclidNormSq ψ = 1

/-- The weight `pₓ = ‖G_{x x₀} ψ‖²` of the site `x` in the column of `G` through the vector `ψ ∈ ℂ^M` at the site `x₀`
(§7, (7.1); §8). With the displaced resolvent `G^{(k)}` in place of `G` it is `p^{(k)}ₓ`
(Definition 8.3, (8.1)). -/
noncomputable def columnWeight (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ) (ψ : Fin M → ℂ) (x : σ) : ℝ :=
  euclidNormSq (block G x x₀ *ᵥ ψ)

/-- The hypothesis (7.1) (§7): `‖p‖₂ = (∑ₓ ‖G_{x x₀} ψ‖⁴)^{1/2} ≤ υ h`, "at every site, for every unit vector and
in both orientations, that is, for `G` and `G^*`". -/
def FourthPowerHyp (υ h : ℝ) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ)), ∀ x₀ : σ, ∀ ψ : Fin M → ℂ, IsUnitVec ψ →
    √(∑ x, columnWeight G' x₀ ψ x ^ 2) ≤ υ * h

/-- The length `R = L^{ν₀}` (§7.1, "Let `L ≥ 2` be the initial length and `R := L^{ν₀}`"; Definition 8.1). -/
noncomputable def lengthR (L ν₀ : ℝ) : ℝ :=
  L ^ ν₀

/-- The Schatten norm of order `p` computed with the normalized trace `M⁻¹ Tr` (§7.2, `‖Y‖_{m,M}`):
`(M⁻¹ Tr |Y|^p)^{1/p}`, written with the eigenvalues `λᵢ ≥ 0` of `Y^* Y` as `(M⁻¹ ∑ᵢ λᵢ^{p/2})^{1/p}`. The paper uses it for
`p ≥ 1` and `M ≥ 1` (statements assert `M ≥ 1`; at `M = 0` Lean's `0⁻¹ = 0`). It applies to orbital matrices and to `M × M`
blocks. -/
noncomputable def normSchattenM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : ℕ) (p : ℝ) (Y : Matrix m n ℂ) :
    ℝ :=
  ((M : ℝ)⁻¹ * ∑ i, (Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i ^ (p / 2)) ^ (1 / p)

end QD.M3
