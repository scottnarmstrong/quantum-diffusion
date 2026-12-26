module

public import UnboundedSpectral.Defs.Operator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Spectral measures and the Borel functional calculus of a self-adjoint operator, by their characterizing properties

Nothing here is defined by a choice. Each object is given by a predicate that states its characterizing property; statements
quantify over every object with the property, and existence and uniqueness are separate theorems.

* `IsSpectralMeasure A ψ μ` (**the resolvent characterization**): `μ` is a finite Borel measure on `ℝ` whose Stieltjes transform
  is the diagonal matrix element of the resolvent, `∫ (s - z)⁻¹ dμ(s) = ⟪ψ, (A - z)⁻¹ ψ⟫` for every non-real `z`. The resolvent
  is not named: the identity is written for every `φ ∈ dom A` with `(A - z) φ = ψ`, which for a self-adjoint `A` is
  `φ = (A - z)⁻¹ ψ`.

  *Why this property.* (1) It refers to `A` only through its graph, so it is independent of any construction of the calculus.
  (2) Uniqueness is the Stieltjes uniqueness theorem for finite measures (a finite measure is determined by its Stieltjes
  transform on the upper half-plane), `ext_of_stieltjes_eq` (S. Armstrong, A. Loher). (3) Existence comes out of the construction
  (Cayley transform, Mathlib's continuous
  functional calculus, Riesz–Markov–Kakutani), where the resolvent is the continuous function `w ↦ (φ(w) - z)⁻¹` of the Cayley
  transform. (4) The paper reads spectral measures through the resolvent: Proposition 3.4(ii), `μ_ψ(dE) = π⁻¹ Im⟪ψ,
  G(E+i0)ψ⟫ dE`, and Stieltjes inversion in Lemma 15.6. The alternative through the Cayley transform needs the
  Cayley transform as an object in every statement.

* `IsFunctionOf A f T`: `T = f(A)` for a bounded Borel `f`: `A` is self-adjoint and every `ψ` has a spectral measure `μ` with
  `⟪ψ, T ψ⟫ = ∫ f dμ`. Since `μ` is unique and a bounded operator on a complex Hilbert space is determined by its quadratic form,
  `T` is unique.
* `IsBorelCalculus A Φ`: `Φ f = f(A)` for every bounded Borel `f : ℝ → ℂ`, with one spectral measure of `ψ` for all `f`.
* `IsSpectralProjection A B P` (`P = 1_B(A)`), `IsUnitaryGroup A U` (`U t = e^{-itA}`).
* `IsSpectralMeasureOfCalculus Φ ψ μ`: the paper's literal definition `μ_ψ(B) := ‖1_B(H)ψ‖²` (§1.1), read through a calculus.
* `IsPurelyACOn Φ I`: `1_N(A) = 0` for every Lebesgue-null Borel `N ⊆ I` (the spectrum is purely absolutely continuous in `I`).
* `IsSpectralDensityOn Φ b I ρ`, `HasInfiniteMultiplicityAE Φ b I`: densities of the complex spectral measures
  `B ↦ ⟪b i, 1_B(A) b j⟫` with respect to Lebesgue measure on `I`, and the rank form of "infinite multiplicity at almost every
  energy of `I`".
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace UnboundedSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The spectral measure of `ψ`**, characterized through the resolvent: `μ` is a finite Borel measure on `ℝ` and, for every
non-real `z` and every `φ ∈ dom A` with `(A - z) φ = ψ`, `∫ (s - z)⁻¹ dμ(s) = ⟪ψ, φ⟫`. For self-adjoint `A` the map `A - z` is a
bijection of `dom A` onto `E`, so this says `∫ (s - z)⁻¹ dμ(s) = ⟪ψ, (A - z)⁻¹ ψ⟫` for all non-real `z`; such a `μ` exists and is
unique (separate theorems), and its mass is `‖ψ‖²`. The inner product is linear in the second argument. -/
def IsSpectralMeasure (A : E →ₗ.[ℂ] E) (ψ : E) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ z : ℂ, z.im ≠ 0 → ∀ φ : A.domain, A φ - z • (φ : E) = ψ →
      ∫ s, ((s : ℂ) - z)⁻¹ ∂μ = ⟪ψ, (φ : E)⟫_ℂ

/-- `T = f(A)` (**the Borel functional calculus at one function**): `A` is self-adjoint and every vector `ψ` has a spectral
measure `μ` with `⟪ψ, T ψ⟫ = ∫ f dμ`. Meaningful for bounded Borel `f`; then `T` is unique, since the spectral measure is unique
and a bounded operator on a complex Hilbert space is determined by its quadratic form. -/
def IsFunctionOf (A : E →ₗ.[ℂ] E) (f : ℝ → ℂ) (T : E →L[ℂ] E) : Prop :=
  IsSelfAdjoint A ∧ ∀ ψ : E, ∃ μ : Measure ℝ, IsSpectralMeasure A ψ μ ∧ ⟪ψ, T ψ⟫_ℂ = ∫ s, f s ∂μ

/-- `Φ` is **the Borel functional calculus** of `A`: `A` is self-adjoint and, for every `ψ`, one spectral measure `μ` of `ψ`
gives `⟪ψ, Φ f ψ⟫ = ∫ f dμ` for every bounded Borel function `f : ℝ → ℂ`. The values of `Φ` at unbounded or non-measurable
functions are not constrained. The calculus exists and is unique on bounded Borel functions (separate theorems); it is then a
`*`-homomorphism (separate theorems). -/
def IsBorelCalculus (A : E →ₗ.[ℂ] E) (Φ : (ℝ → ℂ) → E →L[ℂ] E) : Prop :=
  IsSelfAdjoint A ∧
    ∀ ψ : E, ∃ μ : Measure ℝ, IsSpectralMeasure A ψ μ ∧
      ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → ⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ

/-- `P = 1_B(A)`, **the spectral projection** of `A` on the Borel set `B`. -/
def IsSpectralProjection (A : E →ₗ.[ℂ] E) (B : Set ℝ) (P : E →L[ℂ] E) : Prop :=
  IsFunctionOf A (B.indicator 1) P

/-- `U t = e^{-itA}` for every real `t`: **the unitary group** of the self-adjoint `A`, defined by the functional calculus (as in
the paper, §1); by Stone's theorem (a separate theorem) it is the strongly continuous unitary group generated by `-iA`. -/
def IsUnitaryGroup (A : E →ₗ.[ℂ] E) (U : ℝ → E →L[ℂ] E) : Prop :=
  IsSelfAdjoint A ∧
    ∀ ψ : E, ∃ μ : Measure ℝ, IsSpectralMeasure A ψ μ ∧
      ∀ t : ℝ, ⟪ψ, U t ψ⟫_ℂ = ∫ s, Complex.exp (-(Complex.I * (t : ℂ) * (s : ℂ))) ∂μ

/-- The paper's literal definition of the spectral measure (§1.1), read through a functional calculus `Φ`:
`μ(B) = ‖1_B(A) ψ‖²` for every Borel set `B ⊆ ℝ`, with `1_B(A) = Φ (B.indicator 1)`. A measure is determined by its values on
measurable sets, so `μ` is unique; for a Borel calculus `Φ` of `A` it exists and is the spectral measure of `ψ` (separate
theorems). -/
def IsSpectralMeasureOfCalculus (Φ : (ℝ → ℂ) → E →L[ℂ] E) (ψ : E) (μ : Measure ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → μ B = ENNReal.ofReal (‖Φ (B.indicator 1) ψ‖ ^ 2)

/-- **The spectrum is purely absolutely continuous in `I`**, for the operator whose Borel calculus is `Φ`: `1_N(A) = 0` for every
Borel set `N ⊆ I` of Lebesgue measure zero. Equivalently (a separate theorem), the spectral measure of every vector, restricted
to `I`, is absolutely continuous with respect to Lebesgue measure: the range of `1_I(A)` lies in the absolutely continuous
subspace (Reed–Simon, Section VII.2). This is the form in which the paper proves it (proof of Theorem 1). -/
def IsPurelyACOn (Φ : (ℝ → ℂ) → E →L[ℂ] E) (I : Set ℝ) : Prop :=
  ∀ N : Set ℝ, N ⊆ I → MeasurableSet N → volume N = 0 → Φ (N.indicator 1) = 0

/-- `ρ` is **a matrix of spectral densities on `I`** over the family `b`: for all indices `i, j`, the function `ρ i j` is
Lebesgue integrable on `I` and is a density, with respect to Lebesgue measure on `I`, of the complex spectral measure
`μ_{b i, b j}(B) = ⟪b i, 1_B(A) b j⟫` (`1_B(A) = Φ (B.indicator 1)`): `μ_{b i, b j}(B) = ∫_B ρ i j` for every Borel `B ⊆ I`.
That is, `ρ i j` is a Radon–Nikodym derivative of `μ_{b i, b j}` restricted to `I` with respect to Lebesgue measure; it is
unique up to a Lebesgue-null set (a separate theorem), and exists when the spectrum is purely absolutely continuous in `I`. -/
def IsSpectralDensityOn (Φ : (ℝ → ℂ) → E →L[ℂ] E) {ι : Type*} (b : ι → E) (I : Set ℝ) (ρ : ι → ι → ℝ → ℂ) : Prop :=
  ∀ i j : ι, IntegrableOn (ρ i j) I ∧
    ∀ B : Set ℝ, B ⊆ I → MeasurableSet B → ⟪b i, Φ (B.indicator 1) (b j)⟫_ℂ = ∫ s in B, ρ i j s

/-- **Infinite multiplicity at almost every energy of `I`, in the rank form**: a matrix of spectral densities on `I` over the
family `b` exists, and for every such matrix `ρ`, for almost every
`s ∈ I`, the infinite matrix `(ρ i j s)_{i,j}` has infinite rank: for every `k` some finite square submatrix
`(ρ i j s)_{i,j ∈ F}` has rank at least `k`. For a countable index set the choice of `ρ` does not matter (the densities are
unique up to a null set). For `b` a Hilbert basis this rank is the multiplicity of the absolutely continuous spectrum at `s`
(the dimension of the fibre `𝔥_s` of the direct-integral representation); that equivalence is a separate statement. -/
def HasInfiniteMultiplicityAE (Φ : (ℝ → ℂ) → E →L[ℂ] E) {ι : Type*} (b : ι → E) (I : Set ℝ) : Prop :=
  (∃ ρ : ι → ι → ℝ → ℂ, IsSpectralDensityOn Φ b I ρ) ∧
    ∀ ρ : ι → ι → ℝ → ℂ, IsSpectralDensityOn Φ b I ρ →
      ∀ᵐ s ∂(volume.restrict I), ∀ k : ℕ, ∃ F : Finset ι, k ≤ (Matrix.of fun i j : F => ρ i j s).rank

end UnboundedSpectral
