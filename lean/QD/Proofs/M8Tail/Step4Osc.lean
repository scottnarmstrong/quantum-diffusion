module

public import QD.Proofs.M8Tail.Step1Row

/-!
# The oscillation between mesh points in Step 4 of Lemma 13.9

"Between consecutive points on a continuous stretch the row bracket bound in Step 1 and the drift bound `CR⁸h⁴` including
`XSX` show that the stopped oscillation of every `Xf` is below `ℓ_in^{-100}` in maximum norm outside probability `o(1)`, by the
same scalar martingale inequality and (13.10)."

`OscBound` is this bound for one deterministic mesh point `t_k ≥ s₀` (right value of the path at `t_k`), one deterministic test
`f` (`‖f‖_∞ ≤ 1`), parameter `z_j` and orientation, in the setting and with the quantifier prefix of `RowBound`: the `P'`-outer
measure of the samples at which the left side of some `t ∈ (t_k, t_k + ℓ_in^{-10C_vol-300}]`, `t ≤ s_fin`, with no correction
time in `(t_k, t)`, is reached and `|(op(X_t - X_{t_k})f)_x| > ℓ_in^{-0.015}h(t_k)²` for some `x` is at most `ℓ_in^{-K}`. The
threshold `ℓ_in^{-0.015}h(t_k)²` is weaker than the paper's `ℓ_in^{-100}` and is all Step 4 uses. At a time `t` that is not a
correction time the left value of the path is its value, so this covers both sides there.

Status: statement only. Its proof is the Step 1 machinery on one stretch (`stretch_ito` with direction `0`, `row_union` with the
rates of `live_noise_rate`, `live_resid_rate` and `‖XSX‖_{∞→∞} ≤ CR⁸h⁴`, the live states of `stretch_mem_live`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Tail

/-- **The oscillation of Step 4** (proof of Lemma 13.9) after one deterministic mesh point, as an outer-measure bound under
`P'`. -/
def OscBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μosc : ℝ, 0 < μosc ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μosc →
  ∃ μ₀osc : ℝ, 0 < μ₀osc ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀osc →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ K : ℝ,
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    let jfin := M8.jFin ℓ ℓin
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    ∀ (tk : ℝ) (tr : Bool) (j : ℕ) (f : Λ → ℂ),
      s₀ ≤ tk → j ≤ jfin → (∀ x, ‖f x‖ ≤ 1) →
    let z := M8.param E ℓ j
    let hk := heightLength (1 - tk) (M8.eta ℓ j)
    let op : Matrix Λ Λ ℂ → Matrix Λ Λ ℂ := fun A => if tr = true then Aᵀ else A
    P' {ω | ∃ t : ℝ, tk < t ∧ t ≤ tk + ℓin ^ (-(10 * Cvol + 300)) ∧ t ≤ sFin ∧
        (∀ u, tk < u → u < t → ¬ M8.IsCorrectionTime ℓ ℓin u) ∧ RL ω t ∧ ∃ gk g : Λ → ℂ,
        IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) tk) S tk z gk ∧
        IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) S t z g ∧
        let Gk := shiftedResolvent (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) tk) S tk z gk
        let G := shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) S t z g
        ∃ x : Λ, ℓin ^ (-0.015 : ℝ) * hk ^ 2 < ‖(op (twoRes G Gᴴ - twoRes Gk Gkᴴ) *ᵥ f) x‖} ≤
      ENNReal.ofReal (ℓin ^ (-K))

end QD.M8Tail
