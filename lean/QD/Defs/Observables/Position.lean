module

public import QD.Defs.Observables.Laws
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Position laws, local preparations, the filtered state

Paper: §1 ("the probability of finding it at `x` at time `t` is `‖P_x e^{-itH} ψ‖²`"),
Theorem 1 (`∑_x ‖P_x e^{-itH}ψ‖² δ_{x/√|t|}`) (`(1/|t|) ∑_x |x|² ‖P_x e^{-itH} φ‖²`), §1.2:
"Let `x_0 ∈ ℤ³` and `l ∈ ℕ_0`. A *local preparation of radius `l` about `x_0`* is a unit vector `ψ ∈ 𝓗` supported on the sites `x`
with `|x - x_0|_1 ≤ l` … For an energy `E`, a width `δ > 0` and a scale `r > 0`, let
`φ_t := e^{-i r² t H} χ((H - E)/δ) ψ` and `Z_H := ‖χ((H - E)/δ) ψ‖² = ‖φ_t‖²` (1.5).
When `Z_H > 0`, the law of the rescaled position is `π_t := (1/Z_H) ∑_x ‖P_x φ_t‖² δ_{x/r}` (1.6)", Theorem 3 (the matrix
`(1/(r² Z_H)) ∑_x (x - x_0)(x - x_0)ᵗ ‖P_x φ_t‖²`).

The functions of `H` are read through a functional calculus `Φ : (ℝ → ℂ) → (𝓗 →L 𝓗)`; the statements take `Φ` to be the Borel
calculus of the closure of `H` (`UnboundedSpectral.IsBorelCalculus`), so `Φ f = f(H)`.

* `evol Φ t = e^{-itH} = Φ (s ↦ e^{-its})`.
* `posMeasure M v r = ∑_x ‖P_x v‖² δ_{x/r}` (for `r = √|t|`, `v = e^{-itH}ψ`, the law of `x/√|t|` in clause (ii)).
* `sqDisplacement M v x₀ = ∑_x |x - x₀|² ‖P_x v‖²`, `HasFiniteSqDisplacement`: this sum converges.
* `secondMomentMatrix M v x₀ = ∑_x (x - x₀)(x - x₀)ᵗ ‖P_x v‖²` (entrywise sums).
* `IsLocalPreparation M l x₀ ψ`.
* `filterFn χ E δ = (s ↦ χ((s - E)/δ))`, `filteredState`, `filterMass` (`Z_H`), `positionLaw` (`π_t`).

Real sums are `tsum`s: they are the paper's sums when the families are summable (sums of nonnegative terms, or absolutely
summable when the second moment is finite, which `HasFiniteSqDisplacement` asserts); statements assert summability where a
junk value could matter.
-/

@[expose] public section

open MeasureTheory

namespace QD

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

end QD
