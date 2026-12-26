module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Unbounded operators: essential self-adjointness, resolvents, spectrum

Vocabulary for a densely defined operator `A : E →ₗ.[ℂ] E` (Mathlib's `LinearPMap`) on a complex Hilbert space `E`.

* `IsEssentiallySelfAdjoint A`: the closure `A.closure` (Mathlib's literal construction: the operator whose graph is the closure
  of the graph, `LinearPMap.closure`) is self-adjoint (Mathlib's `IsSelfAdjoint` for `LinearPMap`: `A† = A`).
* `IsResolvent A z R`: the bounded operator `R` is the two-sided inverse of `A - z` from `dom A` onto `E`. It is characterized by
  this property and is unique when it exists (the inverse of a bijection); no choice is made.
* `resolventSet A`, `spectrum A`: the complex `z` for which a bounded two-sided inverse of `A - z` exists, and the complement
  (Reed–Simon, Section VIII.1). Mathlib's `spectrum` is for elements of an algebra only.
* `IsResolventFamily A G`: `G z` is the resolvent at every non-real `z`.
* `HasBoundaryValue f E L`: `f (E + iη) → L` as `η ↓ 0`.
-/

@[expose] public section

open Filter Topology

namespace UnboundedSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Essential self-adjointness** (Reed–Simon, Section VIII.2): the closure of `A` is self-adjoint. Mathlib's
`LinearPMap.closure` is the operator whose graph is the closure of the graph of `A` when that closure is a graph, and `A`
otherwise; in the second case `IsSelfAdjoint A` would force `A` to be closed, so the predicate is then false, as it should be.
A self-adjoint closure has a dense domain, hence so has `A`. -/
def IsEssentiallySelfAdjoint (A : E →ₗ.[ℂ] E) : Prop :=
  IsSelfAdjoint A.closure

/-- `R` is **the resolvent** `(A - z)⁻¹` of `A` at `z`: a bounded operator which maps `E` into `dom A` with `(A - z) R y = y`,
and which inverts `A - z` on `dom A`. The bounded two-sided inverse is unique when it exists. -/
def IsResolvent (A : E →ₗ.[ℂ] E) (z : ℂ) (R : E →L[ℂ] E) : Prop :=
  (∀ y : E, ∃ h : R y ∈ A.domain, A ⟨R y, h⟩ - z • R y = y) ∧
    ∀ x : A.domain, R (A x - z • (x : E)) = x

/-- The **resolvent set**: the `z` for which `A - z` has a bounded two-sided inverse (Reed–Simon, Section VIII.1). An operator
with a nonempty resolvent set is closed. -/
def resolventSet (A : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | ∃ R : E →L[ℂ] E, IsResolvent A z R}

/-- The **spectrum** of an unbounded operator: the complement of the resolvent set. For a self-adjoint `A` it is a closed
subset of the real axis (a theorem). A real number `E` lies in the spectrum when `(E : ℂ) ∈ spectrum A`. -/
def spectrum (A : E →ₗ.[ℂ] E) : Set ℂ :=
  (resolventSet A)ᶜ

/-- `G` is **the resolvent family** of `A`: `G z = (A - z)⁻¹` at every non-real `z`. -/
def IsResolventFamily (A : E →ₗ.[ℂ] E) (G : ℂ → E →L[ℂ] E) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → IsResolvent A z (G z)

/-- `f` has the **boundary value** `L` at the real point `E` from the upper half-plane: `f (E + iη) → L` as `η ↓ 0`. This is
the paper's `f(E + i0) := lim_{η ↓ 0} f(E + iη)`; statements that read `f(E + i0)` assert the existence of the limit. -/
def HasBoundaryValue {X : Type*} [TopologicalSpace X] (f : ℂ → X) (E : ℝ) (L : X) : Prop :=
  Tendsto (fun η : ℝ => f ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 L)

end UnboundedSpectral
