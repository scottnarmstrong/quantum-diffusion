module

public import QD.Defs.M2.Displacement
public import QD.Defs.M3.Band

/-!
# Claim `M7aFourierCutoffClaim` (displacement times a smooth cutoff): the exact statement

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance `Matrix.Norms.L2Operator`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M7aFourierCutoffClaim

/-- **Claim `M7aFourierCutoffClaim`**, proof of Lemma 11.2 (inside the proof of Lemma 11.2; also used
in Proposition 11.5 and Proposition 12.3, §12).

"For the base family, cut off smoothly at distance `r = J^{1+10^{-8}/2}`, with the cutoff equal to one up to this distance and zero
beyond twice it. In this part displacement of order `q_*` divided by `h_d^{q_*}` gives a factor `C_{q_*}J^{-10^{-8}q_*/2}`, both
pointwise and in operator norm. Indeed, Fourier inversion of the rescaled smooth multiplier gives an integral of left and right
unitary diagonal multiplications with this bound on the integral of the absolute coefficients."

Clause map (paper clause; Lean form; difference and reason):

* The cutoff: a fixed `χ` with `M3.IsCubeCutoff χ` (smooth, one on the unit `ℓ^∞` ball, zero beyond `2`); "rescaled": `χ(d/r)`.
  The displacement of multi-index `k` divided by `ℓ^{|k|}` (`ℓ = h_d` there): the multiplier
  `m(d) = χ(d/r) ∏ᵢ (dᵢ/ℓ)^{kᵢ}`. The factor is `C (r/ℓ)^{|k|}` (`= C_{q_*} J^{-10^{-8}q_*/2}` there), `C` depending on `χ, k`.
* "pointwise": `|m(d)| ≤ C (r/ℓ)^{|k|}` for every `d ∈ ℤ³`.
* "in operator norm": for any matrix `Z` whose rows and columns carry sites `π₁, π₂` (orbital, site or concatenated matrices, as in
  Lemma 6.4), `‖[m(π₁ p - π₂ q) Z_{pq}]‖ ≤ C (r/ℓ)^{|k|} ‖Z‖`.

Uses: Lemma 11.2 (base family), Proposition 11.5 (§12.3), Proposition 12.3.

Not vacuous: `Z = 0` or `k = 0`.

Words of the proof: `m(d) = ∫ m̂(ξ) e^{iξ·d} dξ`, `∫|m̂| ≤ C(r/ℓ)^{|k|}` by scaling; each `e^{iξ·(π₁p - π₂q)}` is a product of
unitary diagonal multiplications. -/
def Stmt : Prop :=
  ∀ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ → ∀ k : Fin 3 → ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ r ℓ : ℝ, 0 < r → 0 < ℓ →
    let m : (Fin 3 → ℤ) → ℝ := fun d => χ (fun i => (d i : ℝ) / r) * ∏ i, ((d i : ℝ) / ℓ) ^ k i
    (∀ d : Fin 3 → ℤ, |m d| ≤ C * (r / ℓ) ^ multiIndexAbs k) ∧
    ∀ (m₁ n₁ : Type) [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
      (π₁ : m₁ → Fin 3 → ℤ) (π₂ : n₁ → Fin 3 → ℤ) (Z : Matrix m₁ n₁ ℂ),
      ‖Matrix.of fun p q => (m (π₁ p - π₂ q) : ℂ) * Z p q‖ ≤ C * (r / ℓ) ^ multiIndexAbs k * ‖Z‖

end QD.M7aFourierCutoffClaim
