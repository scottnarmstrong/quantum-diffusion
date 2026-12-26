module

public import QD.Defs.Model.Conductance
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The homogenized matrix `ā` of the walk (1.3)

Paper: §1.2: "The homogenized matrix `ā` of the walk is given, for `ξ ∈ ℝ³`, by
`ξᵗ ā ξ = inf_u 𝔼[∑_{j=1}^3 c_{0,e_j} (ξ_j + u_j)²]` (1.3), where `e_1, e_2, e_3` are the coordinate vectors and the infimum
is over the `L²` closure, under the law of `c`, of the stationary gradients `u_j(c) = f(τ_{e_j} c) - f(c)`, with
`(τ_z c)_xy := c_{x+z,y+z}` and the same bounded measurable function `f` in all three directions."

* `statGrad f` is the stationary gradient `(f(τ_{e_j} c) - f(c))_j`.
* `gradientFields μ` is the set of the classes in `L²(μ; ℝ³)` of the stationary gradients of bounded measurable `f`. The space
  `ℝ³` carries the sup norm here (`Fin 3 → ℝ`); every norm on `ℝ³` gives the same `L²` topology, hence the same closure.
* `ahomQuad μ ξ` is the right side of (1.3), literally: the infimum over the `L²` closure of `gradientFields μ`.
  Under (C3) the integrand is nonnegative and integrable on the closure, so the real infimum (`⨅` on `ℝ`) is the true infimum of
  a nonempty set bounded below; statements that read it assume (C3).
* `IsHomogenizedMatrix μ A`: `A` is the symmetric matrix with `ξᵗ A ξ = ahomQuad μ ξ` for every `ξ`. The paper defines `ā`
  through its quadratic form, so `ā` is characterized by this property, not constructed; a symmetric matrix is determined by its
  quadratic form (uniqueness), and existence (that `ahomQuad μ` is a quadratic form) is a separate statement.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD

/-- The stationary gradient `u_j(c) = f(τ_{e_j} c) - f(c)`, `j = 1, 2, 3`, of a function `f` of the conductances. -/
def statGrad (f : Cond → ℝ) (c : Cond) : Fin 3 → ℝ :=
  fun j => f (translate (coordVec j) c) - f c

/-- The stationary gradients of bounded measurable functions, as elements of `L²(μ; ℝ³)`. -/
def gradientFields (μ : Measure Cond) : Set (Lp (Fin 3 → ℝ) 2 μ) :=
  {u | ∃ f : Cond → ℝ, Measurable f ∧ (∃ C : ℝ, ∀ c, |f c| ≤ C) ∧ (u : Cond → Fin 3 → ℝ) =ᵐ[μ] statGrad f}

/-- The energy `𝔼[∑_j c_{0,e_j} (ξ_j + u_j)²]` of a field `u` in direction `ξ`. -/
noncomputable def ahomEnergy (μ : Measure Cond) (ξ : Fin 3 → ℝ) (u : Cond → Fin 3 → ℝ) : ℝ :=
  ∫ c, ∑ j : Fin 3, c 0 j * (ξ j + u c j) ^ 2 ∂μ

/-- The right side of (1.3): the infimum of the energy over the `L²(μ)` closure of the stationary gradients. -/
noncomputable def ahomQuad (μ : Measure Cond) (ξ : Fin 3 → ℝ) : ℝ :=
  ⨅ u : closure (gradientFields μ), ahomEnergy μ ξ ((u : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ)

/-- `A` is **the homogenized matrix `ā`** of the law `μ` of the conductances: `A` is symmetric and `ξᵗ A ξ` is the right side of
(1.3) for every `ξ ∈ ℝ³`. -/
def IsHomogenizedMatrix (μ : Measure Cond) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ ξ : Fin 3 → ℝ, dotProduct ξ (A *ᵥ ξ) = ahomQuad μ ξ

end QD
