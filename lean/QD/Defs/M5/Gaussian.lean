module

public import QD.Defs.M5.Linear
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Gaussian objects of §9: block Gaussian matrices on a graph, the exterior σ-field, polynomials of Gaussians

* `gaussMatOfNoise sd g`, `gaussMatLaw sd`: the Hermitian random matrix whose entries on and above the diagonal are
  independent centered Gaussians, real on the diagonal and circular complex above it, with `𝔼|H'_{ab}|² = sd(a,b)²`. Constructed
  as `hamLaw` (`QD/Defs/Model/Hamiltonian.lean`): from independent standard real Gaussians `g(a,b)`, one for each ordered
  pair, `H'_{ab} = (sd_{ab}/2)((g(a,b) + g(b,a)) + i(g(a,b) - g(b,a)))`. For symmetric `sd` this is Hermitian, `H'_{aa} = sd_{aa}
  g(a,a)`, and for `a ≠ b` the real and imaginary parts of `H'_{ab}` are independent `N(0, sd_{ab}²/2)` (an orthogonal image of
  `(g(a,b), g(b,a))`); entries on distinct unordered pairs are independent. No order on the coordinates is needed.
* `M5.IsBlockGaussianLaw G c_g C_g M μ` (§9): the law of the paper's `H'` on a finite graph.
* `exteriorEntries 𝓘` (§9.2): the entries generating `𝓕_Ω` for `𝓘` the orbitals of `Ω`.
* `IsMultiaffine p` (Proposition 9.5), `HasGroupDegreeAtMost p grp d` (Lemma 9.6), `stdGaussianVec κ`, `gaussPolyNorm p`
  (`‖p‖_{L²}` for standard Gaussian variables ).
* `circGaussianLaw Cov` (§9.7): the centered circular complex Gaussian vector with covariance `Σ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace QD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix built from a family `g` of reals, one for each ordered pair of coordinates:
`H'_{ab} = (sd_{ab}/2)((g(a,b) + g(b,a)) + i(g(a,b) - g(b,a)))` (`hamOfNoise` on a finite index set). -/
noncomputable def gaussMatOfNoise (sd : ι → ι → ℝ) (g : ι × ι → ℝ) : Matrix ι ι ℂ :=
  fun a b => ((sd a b / 2 : ℝ) : ℂ) * (((g (a, b) + g (b, a) : ℝ) : ℂ) + Complex.I * ((g (a, b) - g (b, a) : ℝ) : ℂ))

/-- The law of the Hermitian matrix with independent centered Gaussian entries on and above the diagonal, real on the diagonal and
circular complex above it, with `𝔼|H'_{ab}|² = sd_{ab}²` (§9): the image of independent standard real Gaussians under
`QD.gaussMatOfNoise sd`. The paper's standard deviations are symmetric, `sd_{ab} = sd_{ba} ≥ 0`; statements (and
`QD.M5.IsBlockGaussianLaw`) assert it. -/
noncomputable def gaussMatLaw (sd : ι → ι → ℝ) : Measure (Matrix ι ι ℂ) :=
  (Measure.pi fun _ : ι × ι => gaussianReal 0 1).map (gaussMatOfNoise sd)

namespace M5

/-- The Gaussian law of §9 on a finite graph `G` of sites with `M` orbitals at each site: "The entries of `H'` on and
above the diagonal are independent centered Gaussians, real on the diagonal and circular complex above it. The blocks on the sites
and edges are full, with a common variance in each block between `c_g/M` and `C_g/M` … The remaining blocks vanish." The common
variance of the block at `(x, y)` is `v x y` (symmetric). The paper takes `0 < c_g ≤ C_g < ∞`, and a degree bound on `G`
(`G.maxDegree`); statements assert them. -/
def IsBlockGaussianLaw {σ : Type*} [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (cg Cg : ℝ) (M : ℕ)
    (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)) : Prop :=
  ∃ v : σ → σ → ℝ, (∀ x y, v x y = v y x) ∧ (∀ x, cg / M ≤ v x x ∧ v x x ≤ Cg / M) ∧
    (∀ x y, G.Adj x y → cg / M ≤ v x y ∧ v x y ≤ Cg / M) ∧ (∀ x y, x ≠ y → ¬ G.Adj x y → v x y = 0) ∧
    μ = gaussMatLaw fun a b => √(v a.1 b.1)

end M5

/-- The entries of a matrix outside the block `𝓘 × 𝓘`. For `𝓘` the orbitals of `Ω` these are the exterior matrix and the blocks
joining `Ω` to its exterior, which generate `𝓕_Ω` (§9.2): `𝓕_Ω` is `MeasurableSpace.comap (exteriorEntries 𝓘 ∘ H') inferInstance`
for a random matrix `H'`. -/
def exteriorEntries (I : Finset ι) (H : Matrix ι ι ℂ) : {p : ι × ι // ¬ (p.1 ∈ I ∧ p.2 ∈ I)} → ℂ :=
  fun p => H p.1.1 p.1.2

/-! ### Polynomials of Gaussian variables -/

variable {κ : Type*}

/-- A complex polynomial affine in each variable separately (Proposition 9.5): every monomial has degree at most one in each
variable. -/
def IsMultiaffine (p : MvPolynomial κ ℂ) : Prop :=
  ∀ m ∈ p.support, ∀ i, m i ≤ 1

/-- The polynomial `p` has total degree at most `d` in each group of variables, the group of the variable `i` being `grp i`
(Lemma 9.6, with `d = 2`): every monomial of `p` has degree at most `d` in the variables of each group. -/
def HasGroupDegreeAtMost {β : Type*} (p : MvPolynomial κ ℂ) (grp : κ → β) (d : ℕ) : Prop :=
  open Classical in
  ∀ m ∈ p.support, ∀ j, ∑ i ∈ m.support.filter (fun i => grp i = j), m i ≤ d

/-- The law of independent standard real Gaussians indexed by a finite type `κ`. -/
noncomputable def stdGaussianVec (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

/-- `‖p‖_{L²}`: the `L²` norm of a complex polynomial of independent standard real Gaussians (Lemma 9.6),
`(𝔼|p(x)|²)^{1/2}`, as a value in `[0, ∞]`. -/
noncomputable def gaussPolyNorm [Fintype κ] (p : MvPolynomial κ ℂ) : ENNReal :=
  (∫⁻ x, ‖MvPolynomial.eval (fun i => (x i : ℂ)) p‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ) ^ (1 / 2 : ℝ)

/-! ### Circular complex Gaussian vectors -/

/-- The law of the centered circular complex Gaussian vector `w` with covariance `𝔼 w w^* = Cov` (§9.7): `w = Cov^{1/2} ξ` with
`ξ_i = (g_i + i g'_i)/√2` for independent standard real Gaussians `g, g'`. `Cov^{1/2}` is the continuous functional calculus of
`√·`; statements assert `Cov` positive semidefinite (otherwise this is not the paper's object). -/
noncomputable def circGaussianLaw (Cov : Matrix ι ι ℂ) : Measure (ι → ℂ) :=
  (Measure.pi fun _ : ι × Bool => gaussianReal 0 1).map fun g =>
    cfc Real.sqrt Cov *ᵥ fun i => (((g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ)) / (√2 : ℝ))

end QD
