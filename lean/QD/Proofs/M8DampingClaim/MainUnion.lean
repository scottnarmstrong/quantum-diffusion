module

public import QD.Statements.M8.M8DampingClaim

/-!
# Main part of (13.21): the bad set of one stretch and the shape of the one-stretch bound (proof of Lemma 13.8)

The union bound of the proof (§13.4, "we estimate the probability of reaching that time and violating the bound there")
runs over the correction time `s_a` (the start of the stretch `[s_a, s_b)`), the parameter `j ≤ j_fin`, the error `i` and the
level `v = k/K` (`k ≤ K`) of `MainLevel`. This file fixes the bad set of one term and the shape of the bound of one term.

**The bad set of one term** (`stretchBad … sa sb j i v δ`): the samples with a reached time `t ∈ (s_a, s_b)` with `h̃(t) ≤ 2h_j(t)`,
upper solutions `g_a` at `s_a` and `g_t` at `t`, and a bound `u_*` of the three errors on `[s_a, t]` with `min(u_*, 1) ≤ v`
(exactly the input of `MainMem.mem_levelSet_of_reached`), at which the error `i` at `t` exceeds
`e^{-101b}u₀ + (1 - e^{-101b})/101 · (10v + 1) + δ`, `b = ∫_{s_a}^t h_j²` (the bound of Lemma 7.12 at the level `v`, with
`ε₃ ≤ 1`; `MainLevel.level_bound`). The error is `pathErr` (the statement's `err`, unfolded).

**The one-stretch bound** (`StretchHyp`; to be proved in `MainStretch*`, then the hypothesis of `MainUnionProof.of_stretch` is
discharged): the statement's quantifier prefix through `C_grid`, with the constants `μ_max`, `μ₀,max`, `q*₀` chosen by the
stretch proof, then `∀ δ > 0, ∃ C ≥ 0, c' > 0, M₁`, and for `M ≥ M₁` and the whole setting of the statement (without `ε`), for
consecutive correction times `s_a < s_b`, `j ≤ j_fin`, `i` and `v ∈ [0, 1]`:
`P'(stretchBad … sa sb j i v δ) ≤ C n³ e^{-c' ℓ_in^{0.001}}` (`n = M8.sideLength ℓ`; the bound of Lemma 7.13 with
`w = ℓ_in^{0.001}`, plus the null sets of the construction).

**Names.** `pathErr`, `stretchBad`, `StretchHyp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized error `i` at the parameter `z_j` and time `t` of an upper solution `g` on the comparison path. -/
noncomputable def pathErr (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j : ℕ)
    (i : Fin 3) (t : ℝ) (g : Λ → ℂ) : ℝ :=
  displacementError (1 - t) (M8.param E ℓ j).im i
    (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g)
      (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g)ᴴ)
    (walkKernel S t (scStieltjes (M8.param E ℓ j)) (scStieltjes (conj (M8.param E ℓ j))))

/-- **The bad samples of one stretch** `[s_a, s_b)` at the parameter `j`, the error `i` and the level `v`, with the margin `δ`. -/
def stretchBad {Ω : Type} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qStar : ℕ) (Hhat Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → ℕ → Λ → ℂ) (sa sb : ℝ) (j : ℕ)
    (i : Fin 3) (v δ : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, sa < t ∧ t < sb ∧
    M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t ∧
    heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) (M8.eta ℓ j) ∧
    ∃ (ga gt : Λ → ℂ) (ustar : ℝ),
      IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) sa) S sa (M8.param E ℓ j) ga ∧
      IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) S t (M8.param E ℓ j) gt ∧
      min ustar 1 ≤ v ∧
      (∀ t' : ℝ, sa ≤ t' → t' ≤ t → ∀ g' : Λ → ℂ,
        IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t') S t' (M8.param E ℓ j) g' →
        ∀ i' : Fin 3, pathErr S E ℓ ℓin (Hhat ω) (Ytilde ω) j i' t' g' ≤ ustar) ∧
      ¬ (pathErr S E ℓ ℓin (Hhat ω) (Ytilde ω) j i t gt ≤
        Real.exp (-(101 * ∫ t' in sa..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2)) *
            pathErr S E ℓ ℓin (Hhat ω) (Ytilde ω) j i sa ga +
          (1 - Real.exp (-(101 * ∫ t' in sa..t, heightLength (1 - t') (M8.eta ℓ j) ^ 2))) / 101 * (10 * v + 1) + δ)}

/-- **The shape of the one-stretch bound** (see the module docstring). -/
def StretchHyp : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ δ : ℝ, 0 < δ →
  ∃ C c' M₁ : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ M : ℕ, M₁ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ sF : ℝ≥0, (sF : ℝ) = M8.finTime ℓ →
  ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
  ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    M8.IsLawDrift P[|F] ℱ ℱ' (walkMatrix c Λ) W What Hdot sF →
  ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
    (∀ ω, M8.IsCorrectionRule (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar c₁ C₁
      (fun s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
  ∀ sa sb : ℝ, M8.IsCorrectionTime ℓ (M8.ellIn M Θ) sa → M8.IsCorrectionTime ℓ (M8.ellIn M Θ) sb → sa < sb →
    (∀ s', M8.IsCorrectionTime ℓ (M8.ellIn M Θ) s' → ¬ (sa < s' ∧ s' < sb)) →
  ∀ j, j ≤ M8.jFin ℓ (M8.ellIn M Θ) → ∀ (i : Fin 3) (v : ℝ), 0 ≤ v → v ≤ 1 →
    P[|F] (stretchBad (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar
      (fun ω s => hermitianBM (walkMatrix c Λ) What s.toNNReal ω) Ytilde g₀ sa sb j i v δ) ≤
      ENNReal.ofReal (C * (M8.sideLength ℓ : ℝ) ^ 3 * Real.exp (-(c' * M8.ellIn M Θ ^ (1 / 1000 : ℝ))))

end QD.M8DampingClaim
