module

public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Localization: energy floors, anchored parts, meshes of horizons, nets, restriction to subcubes (§6)

Sources: §6.6 ((6.24)), Definition 6.9, Lemma 6.15 (the mesh `𝒩` of
horizons and the next horizon `s'`), §6.5 (`ε`-nets of the complex unit sphere), §6.9 (the extension by
zero `Ĝ_{Λ₂}` and the weight `wₓ`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The energy floor (6.24) (§6.6): `ℰ` is a spectral function of `1 - S` (a function of the Hermitian matrix
`1 - S` in the sense of the functional calculus) and `ℰ ⪰ c₁ min(1, r²(1 - S))`. `S` is symmetric (as the walk of the paper
is); the conjunct rules out the junk value `cfc φ A = 0` for non-self-adjoint `A`. The paper requires `r > 0`, `c₁ > 0`; statements
assert them. -/
def IsEnergyFloor (S : Matrix σ σ ℝ) (ℰ : Matrix σ σ ℂ) (r c₁ : ℝ) : Prop :=
  S.IsSymm ∧ (∃ φ : ℝ → ℝ, ℰ = cfc φ (1 - cplx S)) ∧
    Matrix.PosSemidef (ℰ - (c₁ : ℂ) • cfc (fun u : ℝ => min 1 (r ^ 2 * u)) (1 - cplx S))

/-- The part of a site matrix `Z` in `P ⊆ Λ × Λ` (the paper's `𝒫`) anchored at `o` (Definition 6.9 ):
`Z^𝒫 = ∑_{(x,y) ∈ 𝒫} Z_{xy} (eₓ - e_o)(e_y - e_o)ᵗ`. The paper takes `Z` with both sums zero (`QD.HasZeroSums`); the formula is
total and statements assert that hypothesis. -/
def anchoredPart (Z : Matrix σ σ ℂ) (o : σ) (P : Finset (σ × σ)) : Matrix σ σ ℂ :=
  ∑ p ∈ P, Z p.1 p.2 • Matrix.vecMulVec (Pi.single p.1 1 - Pi.single o 1) (Pi.single p.2 1 - Pi.single o 1)

/-- The mesh of horizons of Lemma 6.15: a finite set `𝒩 ⊆ [s_in, s_fin]` containing `s_fin` and meeting every
interval `[s, s + δ]` with `s_in ≤ s ≤ s_fin - δ`. -/
def IsHorizonMesh (δ sIn sFin : ℝ) (𝒩 : Finset ℝ) : Prop :=
  (∀ t ∈ 𝒩, sIn ≤ t ∧ t ≤ sFin) ∧ sFin ∈ 𝒩 ∧ ∀ s, sIn ≤ s → s ≤ sFin - δ → ∃ t ∈ 𝒩, s ≤ t ∧ t ≤ s + δ

/-- The horizon `s'` of a time `s`: the least point of `𝒩` with `s' ≥ s` (Lemma 6.15); it exists for `s ≤ max 𝒩`, otherwise
the value is the junk `sInf ∅ = 0`. -/
noncomputable def nextHorizon (𝒩 : Finset ℝ) (s : ℝ) : ℝ :=
  sInf {t | t ∈ 𝒩 ∧ s ≤ t}

/-- `N` is an `ε`-net of the complex unit sphere of `ℂ^M` (§6.5): its points are unit vectors and every unit vector is
within distance `ε` of one of them. -/
def IsSphereNet (M : ℕ) (ε : ℝ) (N : Finset (EuclideanSpace ℂ (Fin M))) : Prop :=
  (∀ u ∈ N, ‖u‖ = 1) ∧ ∀ u : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ∃ w ∈ N, ‖u - w‖ ≤ ε

/-- The extension `Ĝ_{Λ₂}` by zero of an orbital matrix on `Λ₂ ⊆ Λ₁` to `Λ₁` (§6.9). -/
def extendByZero {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ} (G : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ) :
    Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ :=
  fun p q => if h : p.1.1 ∈ Λ₂ ∧ q.1.1 ∈ Λ₂ then G (⟨p.1.1, h.1⟩, p.2) (⟨q.1.1, h.2⟩, q.2) else 0

/-- The weight `wₓ = |g_{Λ₂,x} - g_{Λ₁,x}| / √(Im g_{Λ₁,x} Im g_{Λ₂,x})` of Lemma 6.17 (§6.9), from the two values
`g₁ = g_{Λ₁,x}` and `g₂ = g_{Λ₂,x}`. -/
noncomputable def agreementWeight (g₁ g₂ : ℂ) : ℝ :=
  ‖g₂ - g₁‖ / √(g₁.im * g₂.im)

/-- The polynomial inverse of (6.33) (Lemma 6.14):
`β₀ ∑_{j=0}^{k-1} (1 - β₀ Z_b^* Z_b)^j Z_b^*`, the truncated geometric series for `(Z_b^* Z_b)⁻¹ Z_b^*`, for a square (block)
matrix `Z_b` on any finite index type (in the paper `Λ × Fin M`). A formula with no junk value; the lemma takes `k ≥ 1` and
`β₀ > 0` depending only on `C₁` (statements quantify `β₀` existentially, before `k`). The polynomial has range at most `(2k+1)b`
when `Z_b` has range `b` (a claim of the lemma). -/
noncomputable def polyInverse (β₀ : ℂ) (k : ℕ) (Zb : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  β₀ • ∑ j ∈ Finset.range k, (1 - β₀ • (Zbᴴ * Zb)) ^ j * Zbᴴ

end QD
