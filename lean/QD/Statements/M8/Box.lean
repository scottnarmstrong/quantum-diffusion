module

public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions
public import QD.Defs.M3.Band

/-!
# Proposition 13.2 (Starting estimate of the count): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.Box

/-- **Proposition 13.2** (setting §13, §13.1; proof Proposition 13.3, §13.7).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed and satisfies (C3) (`0 < c_* ≤ 1/12`), the law is (H): a Brownian family `W`
  and the path from zero `H_s = hermitianBM S W s`; `E ∈ I = [a, b] ⊂ (-2, 2)`. "Constants `C, c` ... depend on `I, c_*` and the
  fixed parameters": `c, C` (`cB`, `CB`) are chosen after `b₁, b₂` and before `c_box` ("Only the threshold for `M` may depend on `c_box`").
* Setup: `M8.IsSetup M b₁ b₂ c_box Θ ℓ`; `Λ` a cube of side `n = ⌈ℓ^{100}⌉` (`M8.sideLength`), `S = walkMatrix c Λ`;
  `k = ⌊Θ^{1/4}⌋ ≥ 1` (asserted: `M8.nObs` divides by `k`); `Λ_obs ⊆ Λ` a prescribed cube of side `n_obs = M8.nObs M Θ c_box`;
  `ℓ_in = M8.ellIn M Θ`; a prescribed grid of boxes with diameter at most `C_grid ℓ_in` (`∀ C_grid`), averaging matrix `𝒬`;
  the profile constant `C_pr` of §M6 (`∀ C_pr ≥ 1`, first: it is fixed by the walk estimate before these choices).
* "Choose `μ₀(I, c_*) > 0` sufficiently small and `q_in(I, c_*, b₂)` sufficiently large": `∃ μ₀` after `c_*, I`;
  `∃ q_in⁰, ∀ q_in ≥ q_in⁰` after `b₂` (`b₁ ≤ b₂` quantified with `b₂`).
* "In the first case of (13.1) assume that the event of Definition 13.1 for these choices has probability at least `9/10`":
  `M ≤ Θ^{10^{-25}} → P(M8.InitialEstimate S 𝒬 C_pr q_in μ₀ E ℓ ℓ_in Λ_obs H_{s₀}) ≥ 9/10`, `s₀ = M8.startTime ℓ_in`.
* "For all sufficiently large `M`, outside an event of probability at most `e^{-2Θ}`, there exists `0 ⪯ Y ⪯ ℓ_in[Im G₁(E+iℓ^{-2})]_obs`
  such that (13.3)": `∃ M₀, ∀ M ≥ M₀`, `P(¬∃ Y, M8.BoxBounds cB CB E ℓ ℓ_in n_obs Λ_obs H₁ Y ∧ ...) ≤ e^{-2Θ}`; "In the second case one
  also has `max_x ‖Y_xx‖ ≤ C`": `¬(M ≤ Θ^{10^{-25}}) → M8.BoxDiagBound C Λ_obs Y` inside the existential.
* `G₁` is the resolvent of `H₁ = hermitianBM S W 1` (Hermitian), as in `M8.BoxBounds`.

Uses: `l.M9.*` (§14, the comparison of imaginary parts), Theorem 3.3 via §14.

Not vacuous: in the second case there is no hypothesis on the law.

Words of the proof: change of law `M8LawClaim`; corrections Lemma 13.6, `M8RankClaim`; stopping rule; Lemma 13.4, Lemma 13.7,
Lemma 13.8, Lemma 13.9, Proposition 8.11; Lemma 13.10; clipping Lemma 9.12; contradiction with the conditioning. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ →
  ∃ qin₀ : ℝ, ∀ qin : ℝ, qin₀ ≤ qin →
  ∃ cB CB : ℝ, 0 < cB ∧ 0 < CB ∧
  ∀ cbox : ℝ, 0 < cbox → ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ s₀ : ℝ≥0, (s₀ : ℝ) = M8.startTime (M8.ellIn M Θ) →
    let S := walkMatrix c Λ
    let ℓin := M8.ellIn M Θ
    (M8.IsSmallOrbitalCase M Θ →
      (9 / 10 : ℝ≥0∞) ≤
        P {ω | M8.InitialEstimate S (cellAverage 𝒢) Cpr qin μ₀ E ℓ ℓin Λobs (hermitianBM S W s₀ ω)}) →
    P {ω | ¬ ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        M8.BoxBounds cB CB E ℓ ℓin (M8.nObs M Θ cbox) Λobs (hermitianBM S W 1 ω) Y ∧
        (¬ M8.IsSmallOrbitalCase M Θ → M8.BoxDiagBound CB Λobs Y)} ≤
      ENNReal.ofReal (Real.exp (-(2 * Θ)))

end QD.Box
