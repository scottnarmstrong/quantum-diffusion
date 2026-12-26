module

public import QD.Defs.M8.Weight
public import QD.Defs.M3.Families
public import QD.Defs.M8.Setup

/-!
# Claim `M8AverageClaim` (the Fejér average of the weight, (13.14)): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8AverageClaim

/-- **Claim `M8AverageClaim`**, §13.3.

"Let `Ψ̂` be the average of `𝒮_u^*Ψ𝒮_u`, where `𝒮_u(x) = e^{iu·x/h̃} Id` and the probability density of `u ∈ ℝ³` is proportional to
`∏ᵢ (sin uᵢ/uᵢ)²`. The Fourier transform multiplies the `xy` block by `∏ᵢ(1 - |xᵢ - yᵢ|/(2h̃))₊`. The diagonal blocks are unchanged,
the norm does not increase, and `Ψ₋ ⪯ ℓ_in^{80} Ψ̂`" ((13.14)) ("since `q_*` is fixed and `q_max = O(log ℓ_in)`").

Clause map (paper clause; Lean form; difference and reason):

* For every orbital matrix `Ψ` and `h̃ > 0`: (1) `fejerAverage h̃ Ψ = fejerMultiplier h̃ Ψ`; (2) `(Ψ̂)_{xx} = Ψ_{xx}` and
  `‖Ψ̂‖ ≤ ‖Ψ‖`. These hold for any matrix (an average of unitary conjugates).
* (3) (13.14): `Ψ = M8.weightFull`, `Ψ₋ = M8.weightRetained` (same parameters, same `h_j > 0`, same matrices `G_j`), the
  denominators (7.16) (`M3.jumpDenominators ℓ_in h̃ q_*`), `ℓ_in^{80}Ψ̂ - Ψ₋` positive semidefinite. Hypotheses read off the
  proof: `q_*` fixed (`∀ q_*` first), `3 ≤ q_max ≤ C_q log ℓ_in` (`∀ C_q`, then `∃ ℓ₀`, `ℓ_in ≥ ℓ₀`), `h̃ ≥ 1`; the matrices
  `G_j` are arbitrary (the argument is a Sobolev bound for each `G^{(k')}`, no property of resolvents is used).

Uses: Lemma 13.6 (the replacement of `Ψ₋` by the range-`2h̃` matrix `Ψ̂`).

Not vacuous: (3) with `G = 0` reads `ℓ_in^{12}(ℓ_in^{80} - 1) ≥ 0`.

Words of the proof: Fejér kernel Fourier transform; fundamental theorem of calculus and Cauchy–Schwarz on `[-1,1]³`; derivatives
in `u` raise the order by `k'' ∈ {0,1}³` with ratio `γ_{|k'|+|k''|}/(h̃^{|k''|}γ_{|k'|}) ≤ ℓ_in^{35}`. -/
def Stmt : Prop :=
  (∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 < hTilde →
    M8.fejerAverage hTilde Ψ = M8.fejerMultiplier hTilde Ψ ∧
    (∀ x : Λ, block (M8.fejerAverage hTilde Ψ) x x = block Ψ x x) ∧
    matOpNorm (M8.fejerAverage hTilde Ψ) ≤ matOpNorm Ψ) ∧
  ∀ qStar : ℕ, ∀ Cq : ℝ, 0 < Cq → ∃ ℓ₀ : ℝ, ∀ ℓin : ℝ, ℓ₀ ≤ ℓin →
  ∀ (jfin qmax : ℕ), 3 ≤ qmax → (qmax : ℝ) ≤ Cq * Real.log ℓin →
  ∀ (hTilde : ℝ), 1 ≤ hTilde →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (h : ℕ → ℝ) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ), (∀ j, 0 < h j) →
    let γ := M3.jumpDenominators ℓin hTilde qStar
    Matrix.PosSemidef ((((ℓin ^ (80 : ℕ) : ℝ)) : ℂ) • M8.fejerAverage hTilde (M8.weightFull jfin qmax ℓin γ h G) -
      M8.weightRetained jfin qmax ℓin γ h G)

end QD.M8AverageClaim
