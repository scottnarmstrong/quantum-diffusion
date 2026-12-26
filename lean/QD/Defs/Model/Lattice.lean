module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The lattice `ℤ³`, the state space `ℓ²(ℤ³ × Fin M; ℂ)`, site projections, finitely supported vectors

Paper: §1 ("The state space is `𝓗 := ℓ²(ℤ³; ℂ^M)`, with standard basis `e_{x,o}`, where
`x ∈ ℤ³` and `o ∈ {1,…,M}`, and `P_x` denotes the orthogonal projection onto the `M` orbitals at `x`") ("Here `|·|` is
the Euclidean norm") ("finitely supported vectors"), §1.2 (`|·|₁`).

* `Site = Fin 3 → ℤ` is `ℤ³`; `coordVec j` is the coordinate vector `e_j`; `Site.toE x ∈ ℝ³` (Euclidean space) and `Site.norm x`
  is the Euclidean norm `|x|`; `Site.norm1 x = |x|₁`.
* `Hil M = ℓ²(ℤ³ × Fin M, ℂ)`, which is `ℓ²(ℤ³; ℂ^M)` with the orbital index made a second coordinate of the index set. The
  orbital set `{1,…,M}` is `Fin M = {0,…,M-1}`.
* `basisVec x o = e_{x,o}`; `siteSubspace M x` is the span of the `M` orbitals at `x`; `siteProjection M x = P_x` is the orthogonal
  projection onto it (Mathlib's `starProjection`).
* `finSupp M`: the finitely supported vectors, as a submodule.
-/

@[expose] public section

open scoped InnerProductSpace

namespace QD

/-- A site of the lattice `ℤ³`. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The coordinate vector `e_j` of `ℤ³` (paper, §1.2). -/
def coordVec (j : Fin 3) : Site :=
  Pi.single j 1

/-- A site as a point of `ℝ³` (Euclidean space). -/
noncomputable def Site.toE (x : Site) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (x i : ℝ)

/-- The Euclidean norm `|x|` of a site (paper, §1). -/
noncomputable def Site.norm (x : Site) : ℝ :=
  ‖Site.toE x‖

/-- The norm `|x|₁ = ∑ᵢ |xᵢ|` (paper, §1.2). -/
def Site.norm1 (x : Site) : ℤ :=
  ∑ i, |x i|

/-- The state space `𝓗 = ℓ²(ℤ³; ℂ^M)`, written `ℓ²(ℤ³ × Fin M, ℂ)`: the vector `v` has the amplitude `v (x, o)` on orbital `o`
at site `x`. -/
abbrev Hil (M : ℕ) : Type :=
  lp (fun _ : Site × Fin M => ℂ) 2

/-- The standard basis vector `e_{x,o}`. -/
noncomputable def basisVec {M : ℕ} (x : Site) (o : Fin M) : Hil M :=
  lp.single 2 (x, o) (1 : ℂ)

/-- The site basis `{e_{x,o}}`, indexed by `ℤ³ × Fin M`. -/
noncomputable def siteBasis (M : ℕ) (a : Site × Fin M) : Hil M :=
  basisVec a.1 a.2

/-- The span of the `M` orbitals at the site `x`. -/
noncomputable def siteSubspace (M : ℕ) (x : Site) : Submodule ℂ (Hil M) :=
  Submodule.span ℂ (Set.range (basisVec (M := M) x))

/-- The orbitals at one site span a finite-dimensional subspace. -/
instance siteSubspace.instFiniteDimensional (M : ℕ) (x : Site) : FiniteDimensional ℂ (siteSubspace M x) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The span of the orbitals at one site is complete. -/
instance siteSubspace.instCompleteSpace (M : ℕ) (x : Site) : CompleteSpace (siteSubspace M x) :=
  FiniteDimensional.complete ℂ _

/-- `P_x`, the orthogonal projection onto the `M` orbitals at the site `x` (paper, §1). -/
noncomputable def siteProjection (M : ℕ) (x : Site) : Hil M →L[ℂ] Hil M :=
  (siteSubspace M x).starProjection

/-- The finitely supported vectors of `𝓗` (paper, §1), as a submodule: the vectors with finitely many nonzero
amplitudes. -/
def finSupp (M : ℕ) : Submodule ℂ (Hil M) where
  carrier := {v | (Function.support (v : Site × Fin M → ℂ)).Finite}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at *
    exact (hv.union hw).subset (Function.support_add _ _)
  zero_mem' := by
    change (Function.support ((0 : Hil M) : Site × Fin M → ℂ)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.finite_empty
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at *
    exact hv.subset (Function.support_const_smul_subset c _)

end QD
