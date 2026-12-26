module

public import QD.Statements.M8.M8Tail

/-!
# The statement of (13.24) (proof of Lemma 13.9), the end of Step 1 of Lemma 13.9

"At every reached `s'` under consideration this gives, for the fixed test, `‖(X_{s'} - X̄_{s'})f‖_∞ ≤ ℓ_in^{-0.015}h(s')²`."

`RowBound` is this bound for one deterministic test, in the setting of `QD.M8Tail.Stmt`, as a probability under `P' = P[|F]`:
for a deterministic time `s'` in the range `h̃ ≤ hℓ_in^{10^{-8}}`, a side of `s'`, a parameter `z_j`, a deterministic `f` with
`‖f‖_∞ ≤ 1`, an orientation (`tr = true`: the transpose) and a deterministic `s₁ ∈ [s₀, s')` with
`h(s₁) ≥ h(s')ℓ_in^{-4·10^{-8}}` (the paper's choice `h(s₁) = max(h(s₀), h(s')ℓ_in^{-4·10^{-8}})` satisfies this), the `P'`-outer
measure of the samples at which `(s', side)` is reached and the bound fails is at most `ℓ_in^{-K}`, for every `K` once `M` is
large. `X̄_{s'}` is the deterministic continuation of `X_{s₁}`, the two-resolvent matrix `X⁺` at the right value of `s₁`
(after a correction at `s₁`). The paper's case `s₁ = s'` (difference zero) is left out: there `X̄_{s'} = X_{s'}` at the same side.

Constants: `∀ cstar a b Cpr c₁ C₁`,
`∃ μrow`, `∀ μ ≤ μrow`, `∃ μ₀row`, `∀ μ₀ ≤ μ₀row`, `∀ b₁ b₂ Cvol`, `∀ qpol ≥ 2·10⁵Cvol`, `∃ qStar₀`, `∀ qStar ≥ qStar₀`, every
`q_in`, `cbox`, `Cgrid`, `K` (the jumps need `QD.M8XjumpClaim.Stmt`, which holds only there); the probability is
`Cn³e^{-cℓ_in^{0.001}}` in the paper, so it is below every power of `ℓ_in` for large `M`. The bad event uses every upper solution
at `s₁` and at `s'` (they are unique).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Tail

/-- **(13.24)** (proof of Lemma 13.9) for one deterministic test, as an outer-measure bound under `P'`. -/
def RowBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μrow : ℝ, 0 < μrow ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μrow →
  ∃ μ₀row : ℝ, 0 < μ₀row ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀row →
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
    let Reached : Ω → ℝ → Bool → Prop := fun ω t side =>
      if side = true then M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
      else M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω t side =>
      if side = true then M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t
      else M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t
    ∀ (s₁ s' : ℝ) (side tr : Bool) (j : ℕ) (f : Λ → ℂ),
      s₀ ≤ s₁ → s₁ < s' → s' ≤ sFin → j ≤ jfin → (∀ x, ‖f x‖ ≤ 1) →
      heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) →
      1 - s₁ + M8.eta ℓ j ≤ ℓin ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s' + M8.eta ℓ j) →
    let z := M8.param E ℓ j
    let h := heightLength (1 - s') (M8.eta ℓ j)
    let op : Matrix Λ Λ ℂ → Matrix Λ Λ ℂ := fun A => if tr = true then Aᵀ else A
    P' {ω | Reached ω s' side ∧ ∃ g₁ g : Λ → ℂ,
        IsUpperSolution (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) s₁) S s₁ z g₁ ∧
        IsUpperSolution (Hside ω s' side) S s' z g ∧
        let G₁ := shiftedResolvent (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) s₁) S s₁ z g₁
        let G := shiftedResolvent (Hside ω s' side) S s' z g
        ∃ x : Λ, ℓin ^ (-0.015 : ℝ) * h ^ 2 <
          ‖(op (twoRes G Gᴴ - continuation S (s' - s₁) (twoRes G₁ G₁ᴴ)) *ᵥ f) x‖} ≤
      ENNReal.ofReal (ℓin ^ (-K))

end QD.M8Tail
