module

public import QD.Defs.M11.Recon
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Differences, their adjoints, `𝓛 = ∂*∂`, the polynomials `Φ_R`, `Υ_R`, the approximate projection `𝒫_R`, and box averages (§16)

Sources: §16.1 ("Let `∂_i v(x) := v(x + e_i) - v(x)` and let `∂` be the vector of these differences"),
§16.6 ("Let `∂*` be the adjoint of the gradient, with `∂*_i v(x) = v(x - e_i) - v(x)` on the lattice and the corresponding
reverse shift on stationary fields. … The operator `𝓛 := ∂*∂` has spectrum in `[0, 12]` on both spaces. For integers `R ≥ 2` and
`0 ≤ λ ≤ 12` let `Φ_R(λ) := (sin(R arcsin √(λ/12))/(R √(λ/12)))⁴`, `Υ_R(λ) := (1 - Φ_R(λ))/λ`, with the values at zero given by
continuity. … Thus both functions in (16.23) are polynomials. … Let `𝒫_R` act by `∂Υ_R(𝓛)∂*` on edges and by the
identity on the scalar. … Here functions of `𝓛` act componentwise.") ("`(∂*·Σ)_{i'} = ∑_i ∂*_i Σ_{ii'}`"), §16.7
(`‖Y‖_{2,Q}`).

**One construction for both spaces.** Lattice fields and stationary fields are functions on a type `α` with an action of the
translations `sh : ℤ³ → α → α`: on the lattice `α = ℤ³`, `sh z x = x + z` (`QD.latticeShift`); on stationary fields `α = Input M`,
`sh = QD.inputShift`. The differences are `(∂f)(x)_i = f(sh e_i x) - f(x)` and `(∂*v)(x) = ∑_i (v(sh (-e_i) x)_i - v(x)_i)`.

**Functions of `𝓛`.** `Φ_R` and `Υ_R` are polynomials: with `sin θ = √(λ/12)`, `θ ∈ [0, π/2]`,
`sin(Rθ)/(R sin θ) = U_{R-1}(cos θ)/R` (Chebyshev polynomial of the second kind), whose fourth power is an even polynomial in
`cos θ = √(1 - λ/12)`. So `Φ_R(λ) = R⁻⁴ P(1 - λ/12)` with `P = contract 2 (U_{R-1}⁴)` (`QD.phiRPoly`), and `Υ_R = (1 - Φ_R)/X`
(`QD.upsilonRPoly`, `Polynomial.divX`). Functions of `𝓛` are these polynomials evaluated at `𝓛` (`Polynomial.aeval`), acting
componentwise on edge fields. That the polynomials agree with the formulas `QD.phiR`, `QD.upsilonR` on `[0, 12]` is a claim of the
paper, to be a separate statement.
-/

@[expose] public section

open Polynomial

namespace QD

variable {α : Type*}

/-- The translations of the lattice: `sh z x = x + z`. -/
def latticeShift (z x : Site) : Site :=
  x + z

/-- The differences `(∂f)(x)_i = f(sh e_i x) - f(x)` of a scalar field (§16.1; on stationary fields with `sh = inputShift`). -/
def fieldGrad (sh : Site → α → α) : (α → ℝ) →ₗ[ℝ] (α → Fin 3 → ℝ) where
  toFun f x i := f (sh (coordVec i) x) - f x
  map_add' f g := by
    funext x i
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext x i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The adjoint differences `(∂*v)(x) = ∑_i ∂*_i v_i(x)`, `∂*_i v(x) = v(sh (-e_i) x) - v(x)` (§16.6; "For a vector this is
the scalar adjoint difference" ). -/
def fieldDiv (sh : Site → α → α) : (α → Fin 3 → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun v x := ∑ i : Fin 3, (v (sh (-coordVec i) x) i - v x i)
  map_add' v w := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    congr 1
    funext i
    ring
  map_smul' a v := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    funext i
    ring

/-- `𝓛 = ∂*∂` on scalar fields (§16.6). -/
def fieldLap (sh : Site → α → α) : Module.End ℝ (α → ℝ) :=
  fieldDiv sh ∘ₗ fieldGrad sh

/-- A linear map on scalar fields acting componentwise on edge fields (§16.6, "functions of `𝓛` act componentwise"). -/
def edgewise (T : Module.End ℝ (α → ℝ)) (v : α → Fin 3 → ℝ) : α → Fin 3 → ℝ :=
  fun x i => T (fun y => v y i) x

/-- The tensor divergence `(∂*·Σ)_{i'} = ∑_i ∂*_i Σ_{ii'}`, contracting the first index (§16.6). -/
def tensorDiv (sh : Site → α → α) (Sig : α → Fin 3 → Fin 3 → ℝ) : α → Fin 3 → ℝ :=
  fun x i' => ∑ i : Fin 3, (Sig (sh (-coordVec i) x) i i' - Sig x i i')

/-- `Φ_R(λ) = (sin(R arcsin √(λ/12))/(R √(λ/12)))⁴` for `0 < λ ≤ 12`, and `Φ_R(0) = 1` by continuity ((16.23),
§16.6). -/
noncomputable def phiR (R : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.sin (R * Real.arcsin √(t / 12)) / (R * √(t / 12))) ^ 4

/-- `Υ_R(λ) = (1 - Φ_R(λ))/λ` for `λ ≠ 0`, and its value at zero by continuity, `(R² - 1)/18` ((16.23), §16.6):
`sin(Rθ)/(R sin θ) = 1 - (R² - 1)θ²/6 + O(θ⁴)` and `θ² = λ/12 + O(λ²)`, so `Φ_R(λ) = 1 - (R² - 1)λ/18 + O(λ²)`. -/
noncomputable def upsilonR (R : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then ((R : ℝ) ^ 2 - 1) / 18 else (1 - phiR R t) / t

/-- The polynomial `Φ_R`: `R⁻⁴ P(1 - λ/12)` with `P = contract 2 (U_{R-1}⁴)`, `U_{R-1}` the Chebyshev polynomial of the second kind
(§16.6). -/
noncomputable def phiRPoly (R : ℕ) : ℝ[X] :=
  C ((R : ℝ) ^ 4)⁻¹ * (contract 2 (Chebyshev.U ℝ ((R : ℤ) - 1) ^ 4)).comp (1 - C (1 / 12 : ℝ) * X)

/-- The polynomial `Υ_R = (1 - Φ_R)/λ` (§16.6). -/
noncomputable def upsilonRPoly (R : ℕ) : ℝ[X] :=
  divX (1 - phiRPoly R)

/-- `Φ_R(𝓛)` on scalar fields (§16.6). -/
noncomputable def phiROp (sh : Site → α → α) (R : ℕ) : Module.End ℝ (α → ℝ) :=
  aeval (fieldLap sh) (phiRPoly R)

/-- `Υ_R(𝓛)` on scalar fields (§16.6). -/
noncomputable def upsilonROp (sh : Site → α → α) (R : ℕ) : Module.End ℝ (α → ℝ) :=
  aeval (fieldLap sh) (upsilonRPoly R)

/-- The approximate projection `𝒫_R` (§16.6): `∂Υ_R(𝓛)∂*` on the edge components and the identity on the scalar component. -/
noncomputable def projR (sh : Site → α → α) (R : ℕ) (p : EdgeScalarField α) : EdgeScalarField α :=
  fun x a => match a with
    | some i => fieldGrad sh (upsilonROp sh R (fieldDiv sh fun y j => p y (some j))) x i
    | none => p x none

/-- The box average `‖Y‖_{2,Q} = (|Q|⁻¹ ∑_{x ∈ Q} |Y(x)|²)^{1/2}` with all components counted at their site (§16.7). -/
noncomputable def boxRms {κ : Type*} [Fintype κ] (Q : Finset Site) (Y : Site → κ → ℝ) : ℝ :=
  √((Q.card : ℝ)⁻¹ * ∑ x ∈ Q, ∑ k, Y x k ^ 2)

end QD
