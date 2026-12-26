module

public import QD.Defs.M11.Forms
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Stationary fields, `⟨·,·⟩_st`, the gradients, the projection `𝒫`, the stationary energy and the coefficients `a_J`, `ρ_J` (§16)

Sources: §16.1 ("A stationary field evaluated at `x` is a function of the inputs translated by `x`. We
write `⟨·,·⟩_st` and `‖·‖_st` for the inner product and norm in `L²` of the joint law at the origin, summing over components. …
We use real stationary fields with three edge components and a site component. On the edge components let `𝒫` be the orthogonal
projection onto the closure of gradients of square integrable stationary site functions. On the site component it acts as the
identity. … For `ξ ∈ ℝ³`, the coefficients are given by `ξᵗ a_J ξ := min_{p ∈ (ξ,0) + ran 𝒫} ⟨p, B_J p⟩_st`, `ρ_J := 𝔼 ϖ_J(0)`
(16.3)."), proof of Proposition 16.1 ("One may use only the conductances and the standardized Brownian values at `s_J`") ("By
coercivity the unique minimizer is `∑_i ξ_i p^{(i)}`").

**Encoding.** A stationary field is its value at the origin, a function `F : Input M → V` of the inputs; its value at `x` is
`F (inputShift x ω)`. `B_J` acts on it by its rows (`QD.statApply`): `(B_J F)(ω)_a = ∑_y ∑_b B_J(ω)_{(0,a),(y,b)} F(τ_y ω)_b`. The
inputs have the law `P = QD.inputLaw μ`, which is translation invariant under (C1) (Lemma 16.4).

* `QD.stInner`, `QD.stNorm`: `⟨·,·⟩_st` and `‖·‖_st` (integrals; finite for square integrable fields, which statements assert).
* `QD.stGradients P`: the classes in `L²(P; ℝ³)` (Euclidean `ℝ³`) of the gradients `(f(τ_{e_i}ω) - f(ω))_i` of square integrable
  `f`; `QD.stGradClosure P` the closure of their span (the gradients form a subspace; the span changes nothing); `QD.gradProj P` the
  orthogonal projection `𝒫` on the edge components.
* `QD.stEnergy P sol E J F = ⟨F, B_J F⟩_st`, `QD.coeffQuadJ P sol E J ξ`: the right side of (16.3), an infimum over the
  edge parts `ξ + u`, `u` in the closure of the gradients, and all square integrable scalars `w` (`ran 𝒫` on the scalar component is
  all of `L²`). The paper's `min` is attained (coercivity, Proposition 16.1); the real `⨅` is the infimum of a set bounded below
  there.
* `QD.IsCoeffMatrixJ P sol E J A`: `A` is `a_J`, the symmetric matrix with `ξᵗAξ = coeffQuadJ ξ`. As for `ā`, `a_J` is
  characterized by its quadratic form; uniqueness is elementary and existence is part of Proposition 16.1.
* `QD.IsCoeffMinimizer`: `(ξ + u, w)` attains the minimum; for `ξ = e_i` it is `p^{(i)}` ((16.21); the paper identifies the series
  with the unique minimizer, proof of Proposition 16.1).
* `ρ_J` is `QD.massJ P sol E J` (`QD/Defs/M11/Inputs.lean`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD

variable {M : ℕ}

/-- The stationary inner product `⟨F, G⟩_st = 𝔼 ∑_k F_k G_k` at the origin, summing over components (§16.1). -/
noncomputable def stInner {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (P : Measure Ω) (F G : Ω → κ → ℝ) : ℝ :=
  ∫ ω, ∑ k, F ω k * G ω k ∂P

/-- The stationary norm `‖F‖_st = (𝔼 ∑_k F_k²)^{1/2}` (§16.1). -/
noncomputable def stNorm {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (P : Measure Ω) (F : Ω → κ → ℝ) : ℝ :=
  √(stInner P F F)

/-- `B_J` applied to a stationary field `F` (its value at the origin), by the rows at the origin:
`(B_J F)(ω)_a = ∑_y ∑_b B_J(ω)_{(0,a),(y,b)} F(τ_y ω)_b` (proof of Proposition 16.1, "by the finite row
formula"). -/
noncomputable def statApply (sol : UpperSolMap M) (E J : ℝ) (F : Input M → Option (Fin 3) → ℝ) :
    Input M → Option (Fin 3) → ℝ :=
  fun ω a => ∑ᶠ y : Site, ∑ b : Option (Fin 3), statKernel sol E J ω 0 a y b * F (inputShift y ω) b

/-- The stationary energy `⟨F, B_J F⟩_st` (16.3). -/
noncomputable def stEnergy (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (F : Input M → Option (Fin 3) → ℝ) : ℝ :=
  stInner P F (statApply sol E J F)

/-- The classes in `L²(P; ℝ³)` of the stationary gradients `(f(τ_{e_i} ω) - f(ω))_{i}` of square integrable stationary site functions
`f` (§16.1). -/
def stGradients (P : Measure (Input M)) : Set (Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :=
  {u | ∃ f : Input M → ℝ, MemLp f 2 P ∧
    (u : Input M → EuclideanSpace ℝ (Fin 3)) =ᵐ[P] fun ω => WithLp.toLp 2 fun i => f (inputShift (coordVec i) ω) - f ω}

/-- The closure of the stationary gradients in `L²(P; ℝ³)` (§16.1). -/
noncomputable def stGradClosure (P : Measure (Input M)) : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :=
  (Submodule.span ℝ (stGradients P)).topologicalClosure

/-- The closure of the stationary gradients is complete. -/
instance stGradClosure.instCompleteSpace (P : Measure (Input M)) : CompleteSpace (stGradClosure P) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection `𝒫` onto the closure of the stationary gradients, on the edge components (§16.1); on the scalar
component `𝒫` is the identity. -/
noncomputable def gradProj (P : Measure (Input M)) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  (stGradClosure P).starProjection

/-- The stationary field `(ξ + u, w)` with edge part `ξ + u` and scalar part `w`. -/
noncomputable def edgeScalarOf (ξ : Fin 3 → ℝ) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ) :
    Input M → Option (Fin 3) → ℝ :=
  fun ω a => match a with
    | some i => ξ i + WithLp.ofLp (u ω) i
    | none => w ω

/-- The right side of (16.3) (§16.1): the infimum of `⟨p, B_J p⟩_st` over `p ∈ (ξ, 0) + ran 𝒫`, i.e. over the fields
`(ξ + u, w)` with `u` in the closure of the stationary gradients and `w` square integrable. -/
noncomputable def coeffQuadJ (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  ⨅ (u : stGradClosure P) (w : Lp ℝ 2 P),
    stEnergy P sol E J (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ))

/-- `A` is the coefficient matrix `a_J` ((16.3), §16.1): `A` is symmetric and `ξᵗ A ξ` is the minimum of
(16.3) for every `ξ ∈ ℝ³`. With `P = QD.inputLaw μ` and `sol` the upper solutions at `(s_J, E + iJ^{-10})`
(`QD.IsUpperSolutionChoice`), asserted by statements. -/
def IsCoeffMatrixJ (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ ξ : Fin 3 → ℝ, dotProduct ξ (A *ᵥ ξ) = coeffQuadJ P sol E J ξ

/-- The field `(ξ + u, w)`, `u` in the closure of the gradients and `w` square integrable, attains the minimum of (16.3);
for `ξ = e_i` it is the field `p^{(i)}` of (16.21) (proof of Proposition 16.1, "By coercivity the unique minimizer is
`∑_i ξ_i p^{(i)}`"). -/
def IsCoeffMinimizer (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (ξ : Fin 3 → ℝ) (u : stGradClosure P)
    (w : Lp ℝ 2 P) : Prop :=
  stEnergy P sol E J (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) = coeffQuadJ P sol E J ξ

end QD
