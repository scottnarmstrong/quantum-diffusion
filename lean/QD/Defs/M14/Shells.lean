module

public import QD.Defs.M10.Coupling
public import UnboundedSpectral.Defs.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Shells about a centre, the shell coefficients and polynomial, the shell bounds (§19)

Paper: Definition 19.1, §19.1.

Definition 19.1: "Let `H` be a self-adjoint operator on `𝓗`, essentially self-adjoint on the finitely supported
vectors, with `H_xy = 0` for `|x - y|₁ > 1`. Let `x₀ ∈ ℤ³` and `l ∈ ℕ₀`. Let `𝒮_k := {x : |x - x₀|₁ = k}`, let
`𝖢 := 𝒮_0 ∪ ⋯ ∪ 𝒮_l`, `∂𝖢 := 𝒮_l`, `∂⁺𝖢 := 𝒮_{l+1}` and `𝖢⁺ := 𝖢 ∪ ∂⁺𝖢`. For `λ ∈ ℝ` and `u` on `∂𝖢` let
`A(λ) := H_{𝖢𝖢} - λ - i P_{∂𝖢}`, `ℛu := (iu, H_{∂⁺𝖢 ∂𝖢} u)`, the two components of `ℛu` being on `∂𝖢` and `∂⁺𝖢`. For `E ∈ ℝ`
with `A(E)` invertible, `δ > 0` and `ψ` on `𝖢`, the *shell coefficients* and the *shell polynomial* are
`w_k := -δ^k ℛ P_{∂𝖢} A(E)^{-(k+1)} ψ (0 ≤ k ≤ l)`, `w_{l+1} := δ^{l+1} A(E)^{-(l+1)} ψ`, `p(θ) := ∑_{k=0}^{l+1} θ^k w_k`."
§19.1: "For a set of sites the corresponding block includes all its orbitals. We extend vectors by zero."

Lean forms. `H` is the matrix `H : Mat M` (entries `H a b = ⟨e_a, H e_b⟩`); the operator is the closure of `hamOp H`, and
functions of it are read through a Borel calculus `Φ` (statements assert `IsBorelCalculus (hamOp H).closure Φ`).
* `shellSet x₀ k = 𝒮_k`, `shellBall x₀ l = 𝖢` (so `∂𝖢 = shellSet x₀ l`, `∂⁺𝖢 = shellSet x₀ (l+1)`, `𝖢⁺ = shellBall x₀ (l+1)`),
  finite sets of sites. Vectors on a finite set `S` of sites are `S × Fin M → ℂ`; D1's `extendCubeVec` extends them by zero to
  `𝓗` and `restrictToCube` restricts.
* `IsShellSetting H`: `H` Hermitian, `H_ab = 0` when `|a.1 - b.1|₁ > 1`, and `hamOp H` essentially self-adjoint.
* `matCompress H S T = H_{ST}`, the block of the matrix between the orbitals of two finite sets of sites.
* `ballMatrix H x₀ l z = H_{𝖢𝖢} - z - i P_{∂𝖢}`: `A(λ)` at real `z = λ` (Definition 19.1), and `A_{s_J}(z)` of §19.4 (with the
  cube matrix and complex `z`); `shellLoad H x₀ l = ℛ` (a matrix from `∂𝖢 × Fin M` to `𝖢⁺ × Fin M`: the first component of `ℛu`
  is `iu` on `∂𝖢 ⊆ 𝖢⁺`, the second `H_{∂⁺𝖢 ∂𝖢} u` on `∂⁺𝖢 ⊆ 𝖢⁺`, and `0` at the other sites of `𝖢⁺`).
* `shellCoeff H x₀ l E δ ψ k = w_k` as a vector on `𝖢⁺` (`w_{l+1}` is on `𝖢`, extended by zero; `w_k = 0` for `k > l + 1`), for
  `ψ ∈ 𝓗` (restricted to `𝖢`; the paper's `ψ` is on `𝖢`). `A(E)^{-(k+1)}` is `(A(E)⁻¹)^{k+1}`. **Side condition:** `A(E)` invertible
  (Lean's inverse is `0` otherwise); statements assert it.
* `shellPoly … θ = p(θ)`.
* `ShellBoundsWith H Φ x₀ l K 𝒥 Y` (Definition 19.2, §19.1) for a given map `Y`, and `ShellBounds … = ∃ Y, ShellBoundsWith …`:
  "(i) `‖H_{𝖢⁺𝖢⁺}‖ ≤ K`; `‖H_{𝒮_{k+1}𝒮_k} u‖ ≥ K⁻¹‖u‖` for `u` on `𝒮_k` and `0 ≤ k < l`; and `‖A(λ)^{-1}‖ ≤ K` for `λ ∈ 𝒥`;
  (ii) there is a measurable map `Y` from `𝒥` to the positive semidefinite operators on `ℓ²(𝖢⁺; ℂ^M)`, with `‖Y(λ)‖ ≤ K`, such
  that for all `v, v'` on `𝖢⁺` the restriction to `𝒥` of the measure `⟨v, 𝟙_{(·)}(H) v'⟩` is `π⁻¹⟨v, Y(λ)v'⟩ dλ`;
  (iii) `ℛ^* Y(λ) ℛ ⪰ K⁻¹ Id` on `ℓ²(∂𝖢; ℂ^M)` for `λ ∈ 𝒥`."
  Clause (i) includes that `A(λ)` is invertible (the paper's `‖A(λ)^{-1}‖` presupposes it). Measurability: `𝒥.indicator Y` is
  measurable ("In integrals we extend `Y` by zero outside `𝒥`", §19.1). The measure identity is stated on Borel `B ⊆ 𝒥`.
  **Side conditions** (hypotheses of Definition 19.2, asserted by statements): `K ≥ 1`, `𝒥` a closed interval, `IsShellSetting H`
  and `Φ` the Borel calculus of the closure.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ComplexOrder InnerProductSpace

namespace QD

variable {M : ℕ}

/-- The shell `𝒮_k = {x : |x - x₀|₁ = k}` (Definition 19.1 ). -/
def shellSet (x₀ : Site) (k : ℕ) : Finset Site :=
  (Finset.Icc (x₀ - fun _ => (k : ℤ)) (x₀ + fun _ => (k : ℤ))).filter fun x => Site.norm1 (x - x₀) = k

/-- The ball `𝖢 = 𝒮_0 ∪ ⋯ ∪ 𝒮_l = {x : |x - x₀|₁ ≤ l}` (Definition 19.1 ). -/
def shellBall (x₀ : Site) (l : ℕ) : Finset Site :=
  (Finset.Icc (x₀ - fun _ => (l : ℤ)) (x₀ + fun _ => (l : ℤ))).filter fun x => Site.norm1 (x - x₀) ≤ l

/-- The setting of Definition 19.1: `H` Hermitian, `H_xy = 0` for `|x - y|₁ > 1`, essentially self-adjoint on the finitely
supported vectors. -/
def IsShellSetting (H : Mat M) : Prop :=
  (∀ a b, H a b = star (H b a)) ∧ (∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → H a b = 0) ∧
    UnboundedSpectral.IsEssentiallySelfAdjoint (hamOp H)

/-- The block `H_{ST}` of a matrix between the orbitals of two finite sets of sites (§19.1). -/
def matCompress (H : Mat M) (S T : Finset Site) : Matrix (S × Fin M) (T × Fin M) ℂ :=
  fun a b => H (a.1.1, a.2) (b.1.1, b.2)

/-- The matrix `A(λ) = H_{𝖢𝖢} - λ - i P_{∂𝖢}` on the ball (Definition 19.1 ), at a complex parameter `z` (`A_{s_J}(z)`,
§19.4). -/
noncomputable def ballMatrix (H : Mat M) (x₀ : Site) (l : ℕ) (z : ℂ) :
    Matrix (shellBall x₀ l × Fin M) (shellBall x₀ l × Fin M) ℂ :=
  matCompress H (shellBall x₀ l) (shellBall x₀ l) - z • 1 -
    I • Matrix.diagonal fun a => if a.1.1 ∈ shellSet x₀ l then 1 else 0

/-- The map `ℛu = (iu, H_{∂⁺𝖢 ∂𝖢} u)` from `∂𝖢` to `𝖢⁺` (Definition 19.1 ), as a matrix. -/
noncomputable def shellLoad (H : Mat M) (x₀ : Site) (l : ℕ) :
    Matrix (shellBall x₀ (l + 1) × Fin M) (shellSet x₀ l × Fin M) ℂ :=
  fun a b => if a.1.1 = b.1.1 ∧ a.2 = b.2 then I
    else if a.1.1 ∈ shellSet x₀ (l + 1) then H (a.1.1, a.2) (b.1.1, b.2) else 0

/-- The restriction `P_{∂𝖢}` from the ball to the outer shell, as a matrix. -/
def ballToBoundary (x₀ : Site) (l : ℕ) : Matrix (shellSet x₀ l × Fin M) (shellBall x₀ l × Fin M) ℂ :=
  fun a b => if a.1.1 = b.1.1 ∧ a.2 = b.2 then 1 else 0

/-- The extension by zero from `𝖢` to `𝖢⁺`, as a matrix. -/
def ballToPlus (x₀ : Site) (l : ℕ) : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ l × Fin M) ℂ :=
  fun a b => if a.1.1 = b.1.1 ∧ a.2 = b.2 then 1 else 0

/-- **The shell coefficients** (Definition 19.1 ), as vectors on `𝖢⁺`: `w_k = -δ^k ℛ P_{∂𝖢} A(E)^{-(k+1)} ψ` for `k ≤ l`,
`w_{l+1} = δ^{l+1} A(E)^{-(l+1)} ψ` (extended by zero), `0` for `k > l + 1`. -/
noncomputable def shellCoeff (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (k : ℕ) :
    shellBall x₀ (l + 1) × Fin M → ℂ :=
  if k ≤ l then
    -((δ : ℂ) ^ k) • ((shellLoad H x₀ l * ballToBoundary x₀ l * (ballMatrix H x₀ l (E : ℂ))⁻¹ ^ (k + 1)) *ᵥ
      restrictToCube (shellBall x₀ l) ψ)
  else if k = l + 1 then
    ((δ : ℂ) ^ (l + 1)) • ((ballToPlus x₀ l * (ballMatrix H x₀ l (E : ℂ))⁻¹ ^ (l + 1)) *ᵥ restrictToCube (shellBall x₀ l) ψ)
  else 0

/-- **The shell polynomial** `p(θ) = ∑_{k=0}^{l+1} θ^k w_k` (Definition 19.1 ). -/
noncomputable def shellPoly (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (θ : ℝ) :
    shellBall x₀ (l + 1) × Fin M → ℂ :=
  ∑ k ∈ Finset.range (l + 2), ((θ : ℂ) ^ k) • shellCoeff H x₀ l E δ ψ k

/-- The Euclidean norm `(∑ |u_i|²)^{1/2}` of a finite complex vector. -/
noncomputable def vecNorm2 {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  √(∑ i, ‖u i‖ ^ 2)

/-- **The shell bounds with constant `K` on `𝒥`**, for a given map `Y` (Definition 19.2, §19.1), clauses (i)–(iii); `Φ` is
the Borel calculus of `H`. -/
def ShellBoundsWith (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (x₀ : Site) (l : ℕ) (K : ℝ) (𝒥 : Set ℝ)
    (Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) : Prop :=
  -- (i)
  (matOpNorm (matCompress H (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤ K ∧
    (∀ k : ℕ, k < l → ∀ u : shellSet x₀ k × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress H (shellSet x₀ (k + 1)) (shellSet x₀ k) *ᵥ u)) ∧
    ∀ s ∈ 𝒥, IsUnit (ballMatrix H x₀ l (s : ℂ)) ∧ matOpNorm (ballMatrix H x₀ l (s : ℂ))⁻¹ ≤ K) ∧
  -- (ii)
  (Measurable (𝒥.indicator Y) ∧ (∀ s ∈ 𝒥, (Y s).PosSemidef ∧ matOpNorm (Y s) ≤ K) ∧
    ∀ v v' : shellBall x₀ (l + 1) × Fin M → ℂ, ∀ B : Set ℝ, MeasurableSet B → B ⊆ 𝒥 →
      ⟪extendCubeVec v, Φ (B.indicator 1) (extendCubeVec v')⟫_ℂ =
        ((Real.pi : ℂ))⁻¹ * ∫ s in B, star v ⬝ᵥ (Y s *ᵥ v')) ∧
  -- (iii)
  ∀ s ∈ 𝒥, ((shellLoad H x₀ l)ᴴ * Y s * shellLoad H x₀ l - ((K⁻¹ : ℝ) : ℂ) • 1).PosSemidef

/-- **The shell bounds with constant `K` on `𝒥`** (Definition 19.2, §19.1): some measurable `Y` satisfies (i)–(iii). -/
def ShellBounds (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (x₀ : Site) (l : ℕ) (K : ℝ) (𝒥 : Set ℝ) : Prop :=
  ∃ Y, ShellBoundsWith H Φ x₀ l K 𝒥 Y

end QD
