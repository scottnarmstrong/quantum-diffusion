module

public import QD.Defs.Model.Semicircle
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Laws on `ℝ³`: Gaussian laws, Gaussian mixtures, weak convergence, the bounded-Lipschitz distance; Hölder and order bounds

Paper: §1.1 ("We write `N(a, Σ)` for the Gaussian law with mean `a` and covariance `Σ`,
with `N(a, 0) = δ_a`, and `Id_3` for the identity on `ℝ³`"), Theorem 1 (the mixture `∫_I N(0, 2 d_M(λ) Id_3) μ_ψ(dλ)`, "weakly"),
§1.2 ("We write `⪯` for the order of quadratic forms and `‖·‖` for the operator norm") ("We write `d_BL(ν, ν')` for the
supremum of `|∫ f dν - ∫ f dν'|` over the functions `f : ℝ³ → ℝ` bounded by one with Lipschitz constant at most one"), Theorem 2
("Hölder continuous function").

* `R3 = EuclideanSpace ℝ (Fin 3)`.
* `gaussianLaw a S`: Mathlib's `multivariateGaussian a S`, the image of the standard Gaussian under `x ↦ a + √S x`; it is the
  Gaussian law with mean `a` and covariance `S` for positive semidefinite `S`, degenerate `S` included, and `N(a, 0) = δ_a`. For
  `S` not positive semidefinite it is `δ_a` (junk); the statements use it only at positive semidefinite `S`.
* `gaussianMixture μ I D = ∫_I N(0, 2 D(λ)) μ(dλ)`, as `(μ|_I).bind (λ ↦ N(0, 2 D(λ)))`. For a kernel that is not
  almost everywhere measurable `Measure.bind` gives a junk value (Mathlib's `Measure.map` is then a Dirac mass at an arbitrary
  point); statements assert `D` Hölder on `I`, which makes the kernel measurable on `I`.
* `TendstoWeakly ν l νlim`: `∫ f dν_i → ∫ f dνlim` along `l` for every bounded continuous `f : X → ℝ`. For probability measures this
  is convergence in Mathlib's topology of `ProbabilityMeasure X` (`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`);
  it is written for measures so that statements need not package the position laws as probability measures.
* `dBL ν ν'`: the supremum over `f` with `|f| ≤ 1` and `LipschitzWith 1 f`. It is a real supremum; for finite measures the set
  is bounded by `ν(X) + ν'(X)`, and statements apply it to finite measures only.
* `IsHolderRealOn`, `IsHolderMatOn`: Hölder continuity on a set (some exponent in `(0, 1]` and constant), for real functions
  and for `3 × 3` real matrix functions in the operator norm.
* `IsLoewnerBetween lo hi A`: `lo · Id ⪯ A ⪯ hi · Id` in the order of quadratic forms.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix ProbabilityTheory

namespace QD

/-- The Euclidean space `ℝ³`. -/
abbrev R3 : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The Gaussian law `N(a, S)` on `ℝ³` with mean `a` and covariance `S` (paper, §1.1), `S` possibly degenerate:
Mathlib's `multivariateGaussian`. -/
noncomputable def gaussianLaw (a : R3) (S : Matrix (Fin 3) (Fin 3) ℝ) : Measure R3 :=
  multivariateGaussian a S

/-- The Gaussian mixture `∫_I N(0, 2 D(λ)) μ(dλ)` (paper, Theorem 1, Theorem 2). -/
noncomputable def gaussianMixture (μ : Measure ℝ) (I : Set ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Measure R3 :=
  (μ.restrict I).bind fun s => gaussianLaw 0 ((2 : ℝ) • D s)

/-- **Weak convergence** of measures along a filter: `∫ f dν_i → ∫ f dνlim` for every bounded continuous real `f`. -/
def TendstoWeakly {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ν : ι → Measure X) (l : Filter ι)
    (νlim : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂νlim))

/-- **The bounded-Lipschitz distance** `d_BL(ν, ν')` (paper, §1.2): the supremum of `|∫ f dν - ∫ f dν'|` over the functions
`f` bounded by one with Lipschitz constant at most one. -/
noncomputable def dBL {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (ν ν' : Measure X) : ℝ :=
  ⨆ f : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f}, |∫ x, f.1 x ∂ν - ∫ x, f.1 x ∂ν'|

/-- **Hölder continuity** of a real function on a set `I`: `|f(s) - f(t)| ≤ C |s - t|^α` on `I` for some `C` and some exponent
`α ∈ (0, 1]`. -/
def IsHolderRealOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ C α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ s ∈ I, ∀ t ∈ I, |f s - f t| ≤ C * |s - t| ^ α

/-- **Hölder continuity** of a function from a set `I ⊆ ℝ` to the real `3 × 3` matrices, in the operator norm. -/
def IsHolderMatOn (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (I : Set ℝ) : Prop :=
  ∃ C α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ s ∈ I, ∀ t ∈ I, matOpNorm (D s - D t) ≤ C * |s - t| ^ α

/-- `lo · Id ⪯ A ⪯ hi · Id` in the order of quadratic forms (paper, §1.2): `lo |ξ|² ≤ ξᵗ A ξ ≤ hi |ξ|²` for all `ξ ∈ ℝ³`. -/
def IsLoewnerBetween (lo hi : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ ξ : Fin 3 → ℝ, lo * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ) ∧ dotProduct ξ (A *ᵥ ξ) ≤ hi * dotProduct ξ ξ

end QD
