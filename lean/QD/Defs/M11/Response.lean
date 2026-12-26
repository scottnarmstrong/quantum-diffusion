module

public import QD.Defs.M11.Cube
public import QD.Defs.Model.Lattice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Algebra.Support

/-!
# Rescaled tests, the normalized inner product, smooth tests, the continuum and cube responses, the Fourier transform (§16)

Sources: §16.1 ("For `J^{200} ≤ r ≤ J^{200B}`, let `Λ` be the cube of side length `n = ⌈r⁴⌉` centered
within one site of the origin. For a function `f` on `ℝ³` let `f_r(x) := f(x/r)`. On lattice fields we use the inner product
`⟨·,·⟩_{(r)} := r^{-3}⟨·,·⟩_{ℓ²}`, conjugate linear in the first entry, with norm `‖·‖_{(r)} = r^{-3/2}‖·‖_{ℓ²}`. For
`f ∈ C^∞_c(ℝ³)` and `ζ ∈ ℂ` with `Re ζ > 0`, denote by `ū` the decaying solution on `ℝ³` and by `u` the solution on `Λ`, when
defined, of the respective equations `(-div a_J∇ + ζρ_J)ū = ρ_J f`, `(r²τ𝒞_s + ζ diag(ϖ))u = Tᵗ f_r`"), Proposition 16.2
("the support radius of `f` about `0`, its `C^{12}` norm"), Proposition 16.3 ("smooth tests `f, f₂` with support radii and `C^{12}`
norms at
most `J^{ν_h}`"), proof of Proposition 16.2 ("With the Fourier convention `f̂(ξ) = ∫_{ℝ³} e^{-iξ·x} f(x) dx`").

* `QD.sampleScaled r f x = f_r(x) = f(x/r)` at lattice sites (first defined here, §16.1; used again in §§17-18).
* `QD.IsTestFunctionWithin K f`: `f` is a smooth test with support radius about `0` and `C^{12}` norm at most `K` (the `C^{12}` norm
  read as the largest sup norm of the derivatives `D^k f`, `k ≤ 12`).
* `QD.IsDecayingSolution a ρ ζ f u`: `u` is a `C²` solution of `(-div a∇ + ζρ)u = ρf` (constant `a`, so `-div a∇u = -∑ a_{ij}∂_i∂_j u`)
  tending to zero at infinity. Existence and uniqueness are part of Proposition 16.2 (a separate statement).
* `QD.cubeResponseMatrix`, `QD.IsCubeResponse`: the cube equation and its solution ("when defined").
-/

@[expose] public section

open scoped ContDiff Matrix

namespace QD

/-- The rescaled function `f_r(x) = f(x/r)` at the lattice site `x` (§16.1). -/
noncomputable def sampleScaled {V : Type*} (r : ℝ) (f : EuclideanSpace ℝ (Fin 3) → V) (x : Site) : V :=
  f (r⁻¹ • Site.toE x)

/-- The normalized inner product `⟨φ, ψ⟩_{(r)} = r^{-3} ∑_x conj(φ_x) ψ_x` of lattice fields on a finite set of sites, conjugate linear
in the first entry (§16.1). -/
noncomputable def scaledInner {ι : Type*} [Fintype ι] (r : ℝ) (φ ψ : ι → ℂ) : ℂ :=
  ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ i, star (φ i) * ψ i

/-- The normalized norm `‖φ‖_{(r)} = r^{-3/2} ‖φ‖_{ℓ²}` (§16.1). -/
noncomputable def scaledNorm {ι : Type*} [Fintype ι] (r : ℝ) (φ : ι → ℂ) : ℝ :=
  r ^ (-(3 / 2 : ℝ)) * √(∑ i, ‖φ i‖ ^ 2)

/-- `f` is a smooth test with support radius about `0` and `C^{12}` norm at most `K` (§16.1, Proposition 16.2, Proposition 16.3):
`f` is smooth, its support
lies in the closed ball of radius `K` about `0`, and `‖D^k f(x)‖ ≤ K` for all `k ≤ 12` and `x`. -/
def IsTestFunctionWithin (K : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 K ∧
    ∀ k ≤ 12, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ K

/-- The second partial derivative `∂_i∂_j u(x)` of a function on `ℝ³`. -/
noncomputable def secondPartial (u : EuclideanSpace ℝ (Fin 3) → ℂ) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- `u` is the decaying solution on `ℝ³` of `(-div a∇ + ζρ)u = ρf` (§16.1) for the constant symmetric matrix
`a` (`a_J`) and the constant `ρ` (`ρ_J`): `u` is twice continuously differentiable, `-∑_{ij} a_{ij}∂_i∂_j u + ζρu = ρf` everywhere,
and `u(x) → 0` as `|x| → ∞`. -/
def IsDecayingSolution (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (f u : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ x, -(∑ i : Fin 3, ∑ j : Fin 3, ((a i j : ℝ) : ℂ) * secondPartial u i j x) + ζ * (ρ : ℂ) * u x = (ρ : ℂ) * f x) ∧
    Filter.Tendsto u (Filter.cocompact _) (nhds 0)

/-- The matrix `r²τ𝒞_s + ζ diag(ϖ)` of the cube equation (§16.1), from the symmetric part `Cs = 𝒞_s` and the mass
`ϖ = Tᵗ𝟙` (`QD.transposeSum`). -/
noncomputable def cubeResponseMatrix {Λ : Finset Site} (r τ : ℝ) (Cs : Matrix Λ Λ ℂ) (ϖ : Λ → ℂ) (ζ : ℂ) : Matrix Λ Λ ℂ :=
  ((r ^ 2 * τ : ℝ) : ℂ) • Cs + ζ • Matrix.diagonal ϖ

/-- The source `Tᵗ f_r` of the cube equation (§16.1) for the transform `T`. -/
noncomputable def cubeSource {Λ : Finset Site} (T : Matrix Λ Λ ℂ) (r : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) : Λ → ℂ :=
  Tᵀ *ᵥ fun x => sampleScaled r f x.1

/-- `u` solves the cube equation `(r²τ𝒞_s + ζ diag(ϖ))u = Tᵗ f_r` (§16.1) with `ϖ = Tᵗ𝟙`. -/
def IsCubeResponse {Λ : Finset Site} (r τ : ℝ) (Cs T : Matrix Λ Λ ℂ) (ζ : ℂ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (u : Λ → ℂ) : Prop :=
  cubeResponseMatrix r τ Cs (transposeSum T) ζ *ᵥ u = cubeSource T r f

/-- The Fourier transform `f̂(ξ) = ∫_{ℝ³} e^{-iξ·x} f(x) dx` (proof of Proposition 16.2; no factor
`2π`). -/
noncomputable def fourierR3 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * ((inner ℝ ξ x : ℝ) : ℂ))) * f x

end QD
