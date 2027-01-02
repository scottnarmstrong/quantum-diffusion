module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Quantum diffusion in Wegner's orbital model: Theorems 1, 2 and 3

The main theorems of the paper *Quantum diffusion in Wegner's orbital model*, with every definition they use. This file imports
only Mathlib. The definitions are copied word for word from the library; the file is named above each part. Places such as
§1.1 or (1.4) are those of the paper.

* `Theorem1`: Wegner's orbital model, copied from `QD.Main.Stmt`.
* `Theorems2and3`: random conductances, and diffusion at one energy, copied from `QD.RandomLocal.Stmt`. The two theorems share the
  diffusion matrix, so they are one statement.

The comments write `ā` for the homogenized matrix, which is called `a_hom` in the paper.

The last theorem states the results; its proof is in `Solution.lean`.
-/

@[expose] public section

namespace QDComparator.Main

/-! ### The lattice, the orbitals and the Hilbert space (`QD/Defs/Model/Lattice.lean`) -/

section

open scoped InnerProductSpace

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

end

/-! ### Conductances, (C1)-(C3) and the walk (`QD/Defs/Model/Conductance.lean`) -/

section

open MeasureTheory ProbabilityTheory

/-- A conductance field: `c x j = c_{x, x+e_j}` is the conductance of the bond `{x, x + e_j}`. -/
abbrev Cond : Type := Site → Fin 3 → ℝ

/-- The bonds of `ℤ³`: `(x, j)` is the bond `{x, x + e_j}`. -/
abbrev Bond : Type := Site × Fin 3

/-- The two endpoints of a bond. -/
def Bond.endpoints (b : Bond) : Set Site :=
  {b.1, b.1 + coordVec b.2}

/-- The conductance `c_xy` between two sites: `c x j` if `y = x + e_j`, `c y j` if `x = y + e_j`, and `0` if `|x - y| ≠ 1`.
At most one term of the sum is nonzero. It is symmetric in `x, y`. -/
noncomputable def Cond.bond (c : Cond) (x y : Site) : ℝ :=
  ∑ j : Fin 3, ((if y = x + coordVec j then c x j else 0) + (if x = y + coordVec j then c y j else 0))

/-- The total conductance `∑_y c_xy` at the site `x`: the six bonds `{x, x ± e_j}`. -/
def Cond.degree (c : Cond) (x : Site) : ℝ :=
  ∑ j : Fin 3, (c x j + c (x - coordVec j) j)

/-- The translation `(τ_z c)_xy := c_{x+z, y+z}` (paper, §1.2). -/
def translate (z : Site) (c : Cond) : Cond :=
  fun x j => c (x + z) j

/-- The constant field `c_xy = κ` on every bond (the case of Theorem 1, §4). -/
def constCond (κ : ℝ) : Cond :=
  fun _ _ => κ

/-- **(C1) Stationarity**: the law `μ` of `c` is invariant under the translations of `ℤ³`. -/
def IsStationary (μ : Measure Cond) : Prop :=
  ∀ z : Site, μ.map (translate z) = μ

/-- **(C2) Finite range of dependence `R`**: for every two sets of bonds whose sets of endpoints are at Euclidean distance (the
paper fixes `|·|` as the Euclidean norm at §1) greater than `R`, the restrictions of `c` to them are independent under `μ`. Distances between sites are square roots of
integers, so "the distance of the two sets of endpoints is greater than `R`" (an infimum) is the same as "every two endpoints are
at distance greater than `R`", which is the form used. -/
def HasFiniteRange (R : ℕ) (μ : Measure Cond) : Prop :=
  ∀ B₁ B₂ : Set Bond,
    (∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, ∀ p ∈ Bond.endpoints b₁, ∀ q ∈ Bond.endpoints b₂, (R : ℝ) < Site.norm (p - q)) →
      IndepFun (fun c : Cond => fun b : B₁ => c b.1.1 b.1.2) (fun c : Cond => fun b : B₂ => c b.1.1 b.1.2) μ

/-- **(C3) Ellipticity with constant `c_*`**: almost surely, `c_xy ≥ c_*` on every nearest-neighbour bond, and
`∑_y c_xy ≤ 1/2` at every site. -/
def IsElliptic (cstar : ℝ) (μ : Measure Cond) : Prop :=
  ∀ᵐ c ∂μ, (∀ x : Site, ∀ j : Fin 3, cstar ≤ c x j) ∧ ∀ x : Site, c.degree x ≤ 1 / 2

/-- **The law of the conductances under (C1)–(C3)**: `μ` is a probability measure on conductance fields, `c_* ∈ (0, 1/12]`,
`R ≥ 1` is an integer, and `μ` satisfies (C1), (C2) with `R_dep = R`, and (C3) with `c_*`. -/
def IsAdmissibleLaw (μ : Measure Cond) (cstar : ℝ) (R : ℕ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < cstar ∧ cstar ≤ 1 / 12 ∧ 1 ≤ R ∧
    IsStationary μ ∧ HasFiniteRange R μ ∧ IsElliptic cstar μ

/-- **The walk matrix** `S`: `S_xy = c_xy` for `x ≠ y` and `S_xx = 1 - ∑_y c_xy` (paper, §1.2). -/
noncomputable def walk (c : Cond) (x y : Site) : ℝ :=
  if x = y then 1 - c.degree x else c.bond x y

end

/-! ### The random matrix and its operator (`QD/Defs/Model/Hamiltonian.lean`) -/

section

open MeasureTheory ProbabilityTheory

/-- Complex matrices indexed by `(ℤ³ × Fin M)²`: `H a b = ⟨e_a, H e_b⟩`. -/
abbrev Mat (M : ℕ) : Type :=
  Site × Fin M → Site × Fin M → ℂ

/-- The column `b` of `H` as a vector of `𝓗`, and `0` if it is not square summable. -/
noncomputable def column {M : ℕ} (H : Mat M) (b : Site × Fin M) : Hil M :=
  open Classical in
  if h : Memℓp (fun a => H a b) 2 then ⟨fun a => H a b, h⟩ else 0

theorem support_smul_column_subset {M : ℕ} (H : Mat M) (v : Hil M) :
    Function.support (fun b => (v : Site × Fin M → ℂ) b • column H b) ⊆ Function.support (v : Site × Fin M → ℂ) := by
  intro b hb
  rw [Function.mem_support] at hb ⊢
  intro h
  exact hb (by rw [h, zero_smul])

/-- The action of the matrix `H` on finitely supported vectors: `v ↦ ∑_b v_b • column_b(H)`, a finite sum. -/
noncomputable def hamLin {M : ℕ} (H : Mat M) : finSupp M →ₗ[ℂ] Hil M where
  toFun v := ∑ᶠ b, (v : Hil M) b • column H b
  map_add' v w := by
    have hv : (Function.support fun b => (v : Hil M) b • column H b).Finite :=
      v.2.subset (support_smul_column_subset H v)
    have hw : (Function.support fun b => (w : Hil M) b • column H b).Finite :=
      w.2.subset (support_smul_column_subset H w)
    rw [← finsum_add_distrib hv hw]
    congr 1
    ext1 b
    simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, add_smul]
  map_smul' c v := by
    have hv : (Function.support fun b => (v : Hil M) b • column H b).Finite :=
      v.2.subset (support_smul_column_subset H v)
    rw [RingHom.id_apply, smul_finsum' c hv]
    congr 1
    ext1 b
    simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **The operator `H` on the finitely supported vectors** (paper, §1), as a densely defined operator on `𝓗`. -/
noncomputable def hamOp {M : ℕ} (H : Mat M) : LinearPMap (RingHom.id ℂ) (Hil M) (Hil M) where
  domain := finSupp M
  toFun := hamLin H

/-- The standard deviation `√(S_xy / M)` of the entry `H_ab`, `a = (x, o)`, `b = (y, o')`. -/
noncomputable def entrySd (M : ℕ) (c : Cond) (a b : Site × Fin M) : ℝ :=
  Real.sqrt (walk c a.1 b.1 / M)

/-- The Hermitian matrix built from a family `g` of real numbers, one for each ordered pair of indices:
`H_ab = (σ_ab / 2) ((g(a,b) + g(b,a)) + i (g(a,b) - g(b,a)))` with `σ_ab = entrySd M c a b`. -/
noncomputable def hamOfNoise (M : ℕ) (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) : Mat M :=
  fun a b => ((entrySd M c a b / 2 : ℝ) : ℂ) *
    (((g (a, b) + g (b, a) : ℝ) : ℂ) + Complex.I * ((g (a, b) - g (b, a) : ℝ) : ℂ))

/-- **The conditional law of `H` given the conductance field `c`** described by (H): the image of independent standard real
Gaussians under `hamOfNoise M c`. -/
noncomputable def hamLaw (M : ℕ) (c : Cond) : Measure (Mat M) :=
  (Measure.infinitePi fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1).map (hamOfNoise M c)

/-- **Assumption (H)** for random variables `c` (conductances) and `H` (matrix) on a measure space `(Ω, P)`: both are
measurable and, conditionally on `c`, `H` has the law `hamLaw M c`, i.e. `(c, H)` has the joint law
`P(c ∈ A, H ∈ B) = ∫_{A} hamLaw M c' (B) d(law of c)(c')` for all measurable `A`, `B`. -/
def IsConditionalHamiltonian (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M) :
    Prop :=
  Measurable c ∧ Measurable H ∧
    ∀ A : Set Cond, ∀ B : Set (Mat M), MeasurableSet A → MeasurableSet B →
      P (c ⁻¹' A ∩ H ⁻¹' B) = ∫⁻ c' in A, hamLaw M c' B ∂(P.map c)

/-- **Wegner's orbital model** (1.1) with parameter `κ`: `H` is a random variable with the law `hamLaw M (constCond κ)`. -/
def IsWegnerHamiltonian (κ : ℝ) (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → Mat M) : Prop :=
  Measurable H ∧ P.map H = hamLaw M (constCond κ)

end

/-! ### The homogenized matrix (`QD/Defs/Model/Homogenized.lean`) -/

section

open MeasureTheory Matrix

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

end

/-! ### The operator norm (`QD/Defs/Model/Semicircle.lean`) -/

section

open MeasureTheory
open scoped InnerProductSpace

/-- The operator norm of a square matrix acting on Euclidean space (`ℝⁿ` or `ℂⁿ`). -/
noncomputable def matOpNorm {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

end

/-! ### Laws, weak convergence, bounded Lipschitz distance (`QD/Defs/Observables/Laws.lean`) -/

section

open MeasureTheory Filter Topology Matrix ProbabilityTheory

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

end

/-! ### The position of the particle (`QD/Defs/Observables/Position.lean`) -/

section

open MeasureTheory

/-- `e^{-itH}` through a functional calculus `Φ`: `Φ (s ↦ e^{-its})`. -/
noncomputable def evol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Φ : (ℝ → ℂ) → E →L[ℂ] E) (t : ℝ) :
    E →L[ℂ] E :=
  Φ fun s => Complex.exp (-(Complex.I * (t : ℂ) * (s : ℂ)))

/-- The measure `∑_x ‖P_x v‖² δ_{x/r}` on `ℝ³`. -/
noncomputable def posMeasure (M : ℕ) (v : Hil M) (r : ℝ) : Measure R3 :=
  Measure.sum fun x : Site => ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) • Measure.dirac (r⁻¹ • Site.toE x)

/-- The squared displacement `∑_x |x - x₀|² ‖P_x v‖²`. -/
noncomputable def sqDisplacement (M : ℕ) (v : Hil M) (x₀ : Site) : ℝ :=
  ∑' x : Site, Site.norm (x - x₀) ^ 2 * ‖siteProjection M x v‖ ^ 2

/-- The squared displacement `∑_x |x - x₀|² ‖P_x v‖²` is finite. -/
def HasFiniteSqDisplacement (M : ℕ) (v : Hil M) (x₀ : Site) : Prop :=
  Summable fun x : Site => Site.norm (x - x₀) ^ 2 * ‖siteProjection M x v‖ ^ 2

/-- The matrix `∑_x (x - x₀)(x - x₀)ᵗ ‖P_x v‖²` of centred second moments. -/
noncomputable def secondMomentMatrix (M : ℕ) (v : Hil M) (x₀ : Site) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∑' x : Site, ((x - x₀) i : ℝ) * ((x - x₀) j : ℝ) * ‖siteProjection M x v‖ ^ 2

/-- A **local preparation of radius `l` about `x₀`** (paper, §1.2): a unit vector supported on the sites `x` with
`|x - x₀|₁ ≤ l`. -/
def IsLocalPreparation (M : ℕ) (l : ℕ) (x₀ : Site) (ψ : Hil M) : Prop :=
  ‖ψ‖ = 1 ∧ ∀ a : Site × Fin M, ψ a ≠ 0 → Site.norm1 (a.1 - x₀) ≤ l

/-- The filter function `s ↦ χ((s - E)/δ)`, so that `χ((H - E)/δ) = Φ (filterFn χ E δ)`. -/
noncomputable def filterFn (χ : ℝ → ℝ) (E δ : ℝ) (s : ℝ) : ℂ :=
  (χ ((s - E) / δ) : ℂ)

/-- The filtered state `φ_t = e^{-i r² t H} χ((H - E)/δ) ψ` (1.5). -/
noncomputable def filteredState {M : ℕ} (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ r t : ℝ) (ψ : Hil M) :
    Hil M :=
  evol Φ (r ^ 2 * t) (Φ (filterFn χ E δ) ψ)

/-- The retained mass `Z_H = ‖χ((H - E)/δ) ψ‖²` (1.5). -/
noncomputable def filterMass {M : ℕ} (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ : ℝ) (ψ : Hil M) : ℝ :=
  ‖Φ (filterFn χ E δ) ψ‖ ^ 2

/-- The law of the rescaled position `π_t = (1/Z_H) ∑_x ‖P_x φ_t‖² δ_{x/r}` (1.6); meaningful when `Z_H > 0`. -/
noncomputable def positionLaw {M : ℕ} (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ r t : ℝ) (ψ : Hil M) :
    Measure R3 :=
  (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ • posMeasure M (filteredState Φ χ E δ r t ψ) r

end

/-! ### Unbounded operators (`UnboundedSpectral/Defs/Operator.lean`) -/

section

open Filter Topology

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

end

/-! ### The Borel functional calculus (`UnboundedSpectral/Defs/Calculus.lean`) -/

section

open MeasureTheory Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The spectral measure of `ψ`**, characterized through the resolvent: `μ` is a finite Borel measure on `ℝ` and, for every
non-real `z` and every `φ ∈ dom A` with `(A - z) φ = ψ`, `∫ (s - z)⁻¹ dμ(s) = ⟪ψ, φ⟫`. For self-adjoint `A` the map `A - z` is a
bijection of `dom A` onto `E`, so this says `∫ (s - z)⁻¹ dμ(s) = ⟪ψ, (A - z)⁻¹ ψ⟫` for all non-real `z`; such a `μ` exists and is
unique (separate theorems), and its mass is `‖ψ‖²`. The inner product is linear in the second argument. -/
def IsSpectralMeasure (A : E →ₗ.[ℂ] E) (ψ : E) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ z : ℂ, z.im ≠ 0 → ∀ φ : A.domain, A φ - z • (φ : E) = ψ →
      ∫ s, ((s : ℂ) - z)⁻¹ ∂μ = ⟪ψ, (φ : E)⟫_ℂ

/-- `Φ` is **the Borel functional calculus** of `A`: `A` is self-adjoint and, for every `ψ`, one spectral measure `μ` of `ψ`
gives `⟪ψ, Φ f ψ⟫ = ∫ f dμ` for every bounded Borel function `f : ℝ → ℂ`. The values of `Φ` at unbounded or non-measurable
functions are not constrained. The calculus exists and is unique on bounded Borel functions (separate theorems); it is then a
`*`-homomorphism (separate theorems). -/
def IsBorelCalculus (A : E →ₗ.[ℂ] E) (Φ : (ℝ → ℂ) → E →L[ℂ] E) : Prop :=
  IsSelfAdjoint A ∧
    ∀ ψ : E, ∃ μ : Measure ℝ, IsSpectralMeasure A ψ μ ∧
      ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → ⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ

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

end

/-! ### The theorems -/

section

open MeasureTheory Filter Topology Matrix
open scoped ContDiff

/-- **Theorem 1**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `0 < κ ≤ 1/12`": `∀ κ : ℝ, 0 < κ → κ ≤ 1/12`.
* "let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b` with `-2 < a ≤ b < 2`. A compact interval is a closed
  bounded interval; a point is allowed (the deduction, §4, says "possibly a point").
* "There are `M_0, C < ∞`, depending only on `κ` and `I`" (proof of Theorem 1): `∃ M₀ C : ℝ` after `κ, a, b` and before everything else.
* "for every `M ≥ M_0`": `∀ M : ℕ, M₀ ≤ M`; `M` is the number of orbitals.
* "there is a deterministic Hölder continuous function `d_M : I → (0,∞)`": `∃ d : ℝ → ℝ` with `0 < d E` for `E ∈ I` and
  `IsHolderRealOn d I`; values off `I` are not used. Deterministic: `d` is chosen before the probability space.
* "`|d_M(E) - κ√(4-E²)| ≤ C M^{-1/3}` (`E ∈ I`)": literally, with `M^{-1/3}` the real power.
* "almost surely", with the law (1.1) of `H` (§4): for every probability space `(Ω, P)` (`Ω : Type`) and random
  matrix `H` with `IsWegnerHamiltonian κ M P H` (the law of `H` is `hamLaw M (constCond κ)`, which is (1.1): see
  `QD.Defs.Model.Hamiltonian`), `∀ᵐ w ∂P, …`.
* Added conclusion: every column of `H w` is finitely supported,
  `∀ b, (Function.support fun a => H w a b).Finite`. Then each column is square-summable, `column` never takes its `0`
  fallback, and `hamOp (H w)` is the matrix `H w` acting on `finSupp M`. It is a conclusion, not a hypothesis.
* "`H` is essentially self-adjoint on the finitely supported vectors" (proof of Theorem 1): `IsEssentiallySelfAdjoint (hamOp (H w))`, where
  `hamOp (H w)` is the matrix acting on `finSupp M`.
* Added conclusion: a Borel calculus of the closure exists,
  `∃ Φ, IsBorelCalculus (hamOp (H w)).closure Φ`, so the clauses below, stated for every such `Φ`, are not vacuous.
* "its closure, still denoted by `H`, has the following properties": the closure is `(hamOp (H w)).closure`; its functions
  `F(H)`, `1_B(H)`, `e^{-itH}` are read through its Borel functional calculus: `∀ Φ, IsBorelCalculus (hamOp (H w)).closure Φ → …`
  (the calculus is characterized by its property; it exists and is unique, separate statements), with `F(H) = Φ F`,
  `1_B(H) = Φ (B.indicator 1)`, `e^{-itH} = evol Φ t = Φ (s ↦ e^{-its})`. The spectral measure `μ_ψ(B) := ‖1_B(H)ψ‖²` is
  read as `∀ μ, IsSpectralMeasureOfCalculus Φ ψ μ → …` (that is the paper's definition verbatim; such `μ` is unique).
* (i) "The spectrum of `H` contains `I`": `∀ E ∈ I, (E : ℂ) ∈ spectrum (hamOp (H w)).closure`.
  "and is purely absolutely continuous in `I`": `IsPurelyACOn Φ I` (`1_N(H) = 0` for Lebesgue-null Borel `N ⊆ I`, the form, equivalent to the standard
  definition). "with infinite multiplicity at almost every energy of `I`":
  `HasInfiniteMultiplicityAE Φ (siteBasis M) I`, in rank form; the equivalence with the direct-integral multiplicity is a separate statement.
* (ii) "For every unit vector `ψ` in the range of `1_I(H)`" (§4.1): `∀ ψ, (∃ v, Φ (I.indicator 1) v = ψ) → ‖ψ‖ = 1 → …`.
  "as `|t| → ∞`, `∑_x ‖P_x e^{-itH}ψ‖² δ_{x/√|t|} → ∫_I N(0, 2 d_M(λ) Id_3) μ_ψ(dλ)` weakly":
  `TendstoWeakly (fun t => posMeasure M (evol Φ t ψ) √|t|) (comap |·| atTop) (gaussianMixture μ I (s ↦ d s • 1))`, where
  `posMeasure M v r = ∑_x ‖P_x v‖² δ_{x/r}` and `gaussianMixture μ I D = ∫_I N(0, 2 D(λ)) μ(dλ)`. Weak convergence is tested
  against bounded continuous functions (equivalent to Mathlib's topology on probability measures).
* (iii) "For every `F ∈ C^∞_c(ℝ)` supported in the interior of `I`": `∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Ioo a b`
  (compact support follows from `tsupport F ⊆ Ioo a b`). `F` is complex-valued: the paper does not say
  real, the complex reading is standard and stronger, and the proof (proof of Theorem 1, with `μ_φ = |F|² μ_ψ`) covers it.
  "and every finitely supported `ψ`": `ψ ∈ finSupp M`. "`φ := F(H)ψ`": `Φ F ψ`. "`lim_{|t|→∞} (1/|t|) ∑_x |x|² ‖P_x e^{-itH} φ‖² = 6 ∫_I d_M dμ_φ`":
  `Tendsto (fun t => |t|⁻¹ * sqDisplacement M (evol Φ t φ) 0) (comap |·| atTop) (𝓝 (6 * ∫ s in I, d s ∂μ))` for every `μ` with
  `IsSpectralMeasureOfCalculus Φ φ μ`. Difference: the conclusion has the added conjunct "eventually in `|t| → ∞` the
  sum is finite" (`HasFiniteSqDisplacement`), because `sqDisplacement` is a `tsum` with junk value `0` on non-summable families;
  the paper's limit of these sums presupposes that they are finite for large `|t|` (a conclusion, never a
  hypothesis).
-/
def Theorem1 : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ M₀ C : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∃ d : ℝ → ℝ,
    (∀ E ∈ Set.Icc a b, 0 < d E) ∧ IsHolderRealOn d (Set.Icc a b) ∧
    (∀ E ∈ Set.Icc a b, |d E - κ * Real.sqrt (4 - E ^ 2)| ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M),
      IsWegnerHamiltonian κ M P H →
      ∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        IsEssentiallySelfAdjoint (hamOp (H w)) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          -- clause (i)
          ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ spectrum (hamOp (H w)).closure) ∧
            IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
          -- clause (ii)
          (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop)
                (gaussianMixture μ (Set.Icc a b) fun s => d s • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
          -- clause (iii)
          (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (6 * ∫ s in Set.Icc a b, d s ∂μ)))

/-- **Theorems 2 and 3**, as one statement.

Quantifier order: `∀` law `μc` of `c` with `c_*`, `R_dep` satisfying (C1)–(C3), `∀ I`, `∃ M₀ C` and `∃ M₁ : (χ, l) ↦ M₁ χ l`,
[`ā` exists] `∧ ∀ M ≥ M₀`, `∃ D_M` with the deterministic bounds, such that for every probability space carrying `(c, H)` with `law(c) = μc`
and (H): [a.s. Theorem 2] `∧ ∀ χ l, M ≥ M₁ χ l →` [a.s. Theorem 3 for all `C_supp, T, δ_·`].

Why one statement: Theorem 3 says "`D_M` is the matrix of Theorem 2"; the paper defines `D_M` by a construction
in Part II (3.4), not in the statements, so the two theorems are joined with `D_M` under one existential.

Clause map, Theorem 2:
* "Assume (C1)–(C3)" (§1.2): `IsAdmissibleLaw μc cstar R`: `μc` is a probability measure on conductance fields, `c_* ∈ (0,
  1/12]`, `R_dep = R ≥ 1` an integer, (C1) stationarity, (C2) finite range of dependence `R`, (C3) ellipticity with `c_*`.
  In (C2) "distance" is the Euclidean distance, as the paper fixes `|·|` at §1.
  Since `cstar, R` do not occur in the conclusion, `∀ cstar R, IsAdmissibleLaw μc cstar R → …` says "if `μc` satisfies
  (C1)–(C3) for some `c_*`, `R_dep`", and the constants depend only on `μc` and `I` (as the paper says).
* "and (H)": for every probability space `(Ω, P)` (`Ω : Type`), random field `c` and random matrix `H` with
  `P.map c = μc` and `IsConditionalHamiltonian M P c H` (conditionally on `c`, `H` has the law (H) with variances `S_xy/M`).
* "let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2`.
* "There are `M_0, C < ∞`, depending only on the law of `c` and on `I`": `∃ M₀ C` after `μc` and `I`.
* "for every `M ≥ M_0`, there is a deterministic Hölder continuous function `D_M` from `I` to the symmetric `3×3` matrices":
  `∀ M : ℕ, M₀ ≤ M → ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ` with `(D E).IsSymm` on `I` and `IsHolderMatOn D I` (operator
  norm); chosen before the probability space, hence deterministic.
* (1.4) "`C⁻¹ Id_3 ⪯ D_M(E) ⪯ C Id_3`": `IsLoewnerBetween C⁻¹ C (D E)` on `I`. "`‖D_M(E) - √(4-E²) ā‖ ≤ C M^{-1/3}`":
  `∀ A, IsHomogenizedMatrix μc A → ∀ E ∈ I, matOpNorm (D E - √(4-E²) • A) ≤ C * M^{-1/3}`. Difference: `ā` is characterized by
  (1.3) (`ξᵗ ā ξ` = the infimum), so the bound is stated for every symmetric matrix with that quadratic form (uniqueness is
  elementary), and the conclusion contains the conjunct `∃ A, IsHomogenizedMatrix μc A` (existence of `ā`, which the paper
  takes for granted), so that the bound is not vacuous; it is placed before `∀ M`, since `ā` depends
  on the law only. Its existence is also a separate statement.
* "almost surely `H` is essentially self-adjoint on the finitely supported vectors and its closure satisfies (i)–(iii) of
  Theorem 1, with `d_M(λ) Id_3` replaced by `D_M(λ)` in (ii) and `6 d_M(λ)` by `2 Tr D_M(λ)` in (iii)" (Theorem 2): as in
  `Theorem1` (see its clause map: Borel calculus `Φ` of the closure, spectral measures by `IsSpectralMeasureOfCalculus`,
  the rank form of multiplicity in (i), `F : ℝ → ℂ` in (iii), the finiteness conjunct of the conclusion in (iii)), with
  `gaussianMixture μ I D` in (ii) and `∫_I 2 Tr D dμ_φ` in (iii).
* Added conclusions under `∀ᵐ w`: every column of `H w` is finitely supported
  (`∀ b, (Function.support fun a => H w a b).Finite`, so `hamOp (H w)` is the matrix `H w` on `finSupp M`),
  and a Borel calculus of the closure exists (`∃ Φ, IsBorelCalculus (hamOp (H w)).closure Φ`). Conclusions, not hypotheses.

Clause map, Theorem 3:
* "Fix … a nonzero real `χ ∈ C^∞_c((-1,1))` and `l ∈ ℕ_0`. There is `M_0 < ∞`, depending only on the law of `c` and on `I`,
  `χ` and `l`": `∃ M₁ : (ℝ → ℝ) → ℕ → ℝ` after `μc` and `I` (so it depends on them and on its arguments `χ, l` only),
  then `∀ χ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-1) 1 → χ ≠ 0 → ∀ l : ℕ, M₁ χ l ≤ M → …`. The theorem's threshold is
  `max M₀ (M₁ χ l)`: the joint statement sits inside `∀ M ≥ M₀`, where `D_M` exists.
* "for every `M ≥ M_0`, almost surely the following holds for all `C_supp, T ∈ [0,∞)` and every family of widths `δ_r > 0` with
  `δ_r → 0` and `r²δ_r → ∞` as `r → ∞`": `∀ᵐ w ∂P, ∀ Φ (Borel calculus of the closure), ∀ Csupp T ≥ 0, ∀ δ : ℝ → ℝ`
  with `0 < δ r` for `r > 0`, `Tendsto δ atTop (𝓝 0)`, `Tendsto (r ↦ r² δ r) atTop atTop`. The block also concludes, under
  its own `∀ᵐ w`, that every column of `H w` is finitely supported and that a Borel calculus `Φ` of the closure exists, so the clauses for every such `Φ` are not vacuous.
* "Define `φ_t, Z_H, π_t` by (1.5) and (1.6) with `δ = δ_r`": `filteredState Φ χ E (δ r) r t ψ`,
  `filterMass Φ χ E (δ r) ψ`, `positionLaw Φ χ E (δ r) r t ψ`.
* "Then, for all large `r`, we have `Z_H > 0` for all `E ∈ I`, all `|x_0| ≤ C_supp r` and all local preparations `ψ` of radius
  `l` about `x_0`": `∀ᶠ r in atTop, ∀ E ∈ I, ∀ x₀, Site.norm x₀ ≤ Csupp * r → ∀ ψ, IsLocalPreparation M l x₀ ψ →
  0 < filterMass … ∧ …`. Difference: the conclusion has the added conjunct `∀ t, |t| ≤ T → HasFiniteSqDisplacement M φ_t x₀`
  (the second moments in (1.7) are finite; a conclusion, never a hypothesis), because the matrix of second moments is a `tsum` with junk value `0`; the paper's second
  limit presupposes these sums are finite.
* (1.7), "`lim_{r→∞} sup_{E, x_0, ψ, |t| ≤ T} d_BL(π_t, N(x_0/r, 2|t| D_M(E))) = 0`" and the same for
  "`‖(1/(r² Z_H)) ∑_x (x - x_0)(x - x_0)ᵗ ‖P_x φ_t‖² - 2|t| D_M(E)‖`" (Theorem 3): `∀ ε > 0, ∀ᶠ r in atTop, ∀ E ∈ I, ∀ x₀` with
  `|x₀| ≤ C_supp r`, `∀ ψ` local preparation, `∀ t, |t| ≤ T →` both quantities are `≤ ε`. This is the limit of the supremum
  being `0`, written without a real supremum (whose junk value could matter for unbounded sets); the suprema "are over the
  same `E, x_0, ψ`".
-/
def Theorems2and3 : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ M₀ C : ℝ, ∃ M₁ : (ℝ → ℝ) → ℕ → ℝ,
  (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A) ∧
  ∀ M : ℕ, M₀ ≤ M →
  ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ E ∈ Set.Icc a b, (D E).IsSymm) ∧ IsHolderMatOn D (Set.Icc a b) ∧
    (∀ E ∈ Set.Icc a b, IsLoewnerBetween C⁻¹ C (D E)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → ∀ E ∈ Set.Icc a b,
      matOpNorm (D E - Real.sqrt (4 - E ^ 2) • A) ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
      P.map c = μc → IsConditionalHamiltonian M P c H →
      -- Theorem 2
      (∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        IsEssentiallySelfAdjoint (hamOp (H w)) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          -- clause (i)
          ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ spectrum (hamOp (H w)).closure) ∧
            IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
          -- clause (ii)
          (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D)) ∧
          -- clause (iii)
          (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ s in Set.Icc a b, 2 * (D s).trace ∂μ)))) ∧
      -- Theorem 3
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
      ∀ l : ℕ, M₁ χ l ≤ M →
      ∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
        ∀ Csupp T : ℝ, 0 ≤ Csupp → 0 ≤ T →
        ∀ δ : ℝ → ℝ, (∀ r : ℝ, 0 < r → 0 < δ r) → Tendsto δ atTop (𝓝 0) →
          Tendsto (fun r : ℝ => r ^ 2 * δ r) atTop atTop →
          (∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
            ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
              0 < filterMass Φ χ E (δ r) ψ ∧
              ∀ t : ℝ, |t| ≤ T → HasFiniteSqDisplacement M (filteredState Φ χ E (δ r) r t ψ) x₀) ∧
          (∀ ε > 0, ∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
            ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ → ∀ t : ℝ, |t| ≤ T →
              dBL (positionLaw Φ χ E (δ r) r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ ε ∧
              matOpNorm ((r ^ 2 * filterMass Φ χ E (δ r) ψ)⁻¹ •
                  secondMomentMatrix M (filteredState Φ χ E (δ r) r t ψ) x₀ - (2 * |t|) • D E) ≤ ε)

end

/-- **Theorems 1, 2 and 3.** A quantum particle moves on the lattice `ℤ³` with `M` orbitals at each site. Its Hamiltonian `H` is a random
Hermitian matrix. Its entries on and above the diagonal are independent and Gaussian, and they couple the orbitals of the same site and of
neighboring sites. It is sampled once and does not change in time. Let `I` be a compact interval in `(-2, 2)`. If the fixed number `M`
is large enough, then almost surely:

* **Theorem 1.** The spectrum in `I` is purely absolutely continuous, with infinite multiplicity. For every unit vector with energies in
  `I`, the law of the position at the time `t`, divided by `√|t|`, converges weakly as `|t| → ∞` to a mixture of the Gaussian laws
  `N(0, 2 d(E) Id)`, where the energy `E` has its law in this state. The function `d` is deterministic, positive and Hölder continuous.
  After a smooth cutoff in the energy, the mean square displacement of a finitely supported state, divided by `|t|`, converges as well.
* **Theorem 2.** The same holds if the variances of the entries are given by random conductances, which are stationary, elliptic and have a
  finite range of dependence. The entries on and above the diagonal are then independent conditionally on the conductances.
  A matrix `D(E)` replaces `d(E) Id`.
* **Theorem 3.** Take a state supported near one site, and keep only its energies in a window of width `δ_r` around `E ∈ I`, where
  `δ_r → 0` and `r² δ_r → ∞` as `r → ∞`. Then the law of its position at the time `r² t`, divided by `r`, is close to one Gaussian law with
  the covariance `2 |t| D(E)`, uniformly in `E`, in the state and in bounded `t`. Here the lower bound for `M` also depends on the cutoff
  function and on the size of the support.

The lower bounds for `M` are not computed. -/
theorem main : Theorem1 ∧ Theorems2and3 := by
  sorry

end QDComparator.Main
