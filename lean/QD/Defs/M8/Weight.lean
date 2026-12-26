module

public import QD.Defs.M2.Displacement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The weight of the corrections and its Fejér average (§13.3)

Source: ((13.11), `Ψ`, `Ψ₋`, `Ψ_j`) (`Ψ̂`).

The data of (13.26) (§13.6) are those of (7.22) (§7.3, of §7): with `f = 𝟙_{Λ_obs}`
(`QD.indicator`), `b = QD.M3.boxMass X⁺ f`, `q₁ = X⁺ *ᵥ f`, `q₂ = (X⁺)ᵀ *ᵥ f`, `Q_f = QD.M3.boxQ h X⁺ f`, and the normalized
Schatten norm `‖·‖_{p,M}` is `QD.M3.normSchattenM M p`.

The displaced matrices `G^{(k')}` are `QD.orbDisplaceNorm γ k' G` ((8.1), Definition 8.3), with the denominators `γ` of
(7.16) at the common length `h̃`, extended to the order zero (`γ₀ = 1`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The weight `Ψ` (§13.3) -/

/-- The multi-indices `k' ∈ ℕ³` with `|k'| ≤ q`. -/
def ordersUpTo (q : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (q + 1)).filter fun k => multiIndexAbs k ≤ q

/-- The positive matrix of (13.11) (§13.3) over a set `P` of parameter indices and a set `K` of orders:
`ℓ_in^{12} Id + ∑_{j ∈ P, k' ∈ K} h_j^{-2} (G^{(k')}(z_j)^* G^{(k')}(z_j) + G^{(k')}(z_j) G^{(k')}(z_j)^*)`, with `G j` the shifted
resolvent at `z_j` at the current time, `h j = h_j` and `γ` the denominators of (7.16). -/
noncomputable def weightMatrix (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((ℓin ^ (12 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) +
    ∑ j ∈ P, ∑ k ∈ K, ((h j ^ (-2 : ℝ) : ℝ) : ℂ) •
      ((orbDisplaceNorm γ k (G j))ᴴ * orbDisplaceNorm γ k (G j) + orbDisplaceNorm γ k (G j) * (orbDisplaceNorm γ k (G j))ᴴ)

/-- `Ψ` (§13.3): all parameters `0 ≤ j ≤ j_fin` and all orders `0 ≤ |k'| ≤ q_max`. -/
noncomputable def weightFull (jfin qmax : ℕ) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  weightMatrix (Finset.range (jfin + 1)) (ordersUpTo qmax) ℓin γ h G

/-- `Ψ₋` (§13.3): the retained orders `|k'| ≤ q_max - 3` only, keeping `ℓ_in^{12} Id`. -/
noncomputable def weightRetained (jfin qmax : ℕ) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  weightMatrix (Finset.range (jfin + 1)) (ordersUpTo (qmax - 3)) ℓin γ h G

/-- `Ψ_j` (§13.3): only the order zero at the parameters `z_{j'}` with `j ≤ j' ≤ j_fin`, keeping `ℓ_in^{12} Id`. -/
noncomputable def weightFrom (j jfin : ℕ) (ℓin : ℝ) (γ : ℕ → ℝ) (h : ℕ → ℝ) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  weightMatrix (Finset.Icc j jfin) {0} ℓin γ h G

/-! ### The Fejér average `Ψ̂` (§13.3) -/

/-- The probability density on `ℝ³` proportional to `∏ᵢ (sin uᵢ / uᵢ)²` (§13.3): `π^{-3} ∏ᵢ (sin uᵢ / uᵢ)²` (each factor
has integral `π`). At `uᵢ = 0` Lean's `0 / 0 = 0` changes the density on a null set only. -/
noncomputable def fejerDensity (u : Fin 3 → ℝ) : ℝ :=
  (Real.pi ^ 3)⁻¹ * ∏ i, (Real.sin (u i) / u i) ^ 2

/-- The phase `e^{i u·x/h̃}` of the diagonal unitary `𝒮_u` at the site `x` (§13.3). -/
noncomputable def fejerPhase (hTilde : ℝ) (u : Fin 3 → ℝ) (x : Fin 3 → ℤ) : ℂ :=
  Complex.exp (Complex.I * (((∑ i, u i * (x i : ℝ)) / hTilde : ℝ) : ℂ))

/-- `Ψ̂` (§13.3): the average of `𝒮_u^* Ψ 𝒮_u` with `𝒮_u(x) = e^{i u·x/h̃} Id`, over `u ∈ ℝ³` with the density
`QD.M8.fejerDensity`, entrywise. That it multiplies the `xy` block by `∏ᵢ (1 - |xᵢ - yᵢ|/(2h̃))₊` (`QD.M8.fejerMultiplier`) is a
statement `M8AverageClaim`. -/
noncomputable def fejerAverage (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => ∫ u : Fin 3 → ℝ,
    (fejerDensity u : ℂ) * (conj (fejerPhase hTilde u p.1.1) * Ψ p q * fejerPhase hTilde u q.1.1)

/-- The block multiplier `∏ᵢ (1 - |xᵢ - yᵢ|/(2h̃))₊` applied to `Ψ` (§13.3). -/
noncomputable def fejerMultiplier (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => ((∏ i, max (1 - |((p.1.1 i - q.1.1 i : ℤ) : ℝ)| / (2 * hTilde)) 0 : ℝ) : ℂ) * Ψ p q

end QD.M8
