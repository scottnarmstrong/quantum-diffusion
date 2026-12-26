module

public import QD.Proofs.M8Tail.Step2Hyp
public import QD.Proofs.M8Tail.Step2

/-!
# The conclusion of Steps 2–3 of Lemma 13.9

"In both cases the normalized tail of `X̄_{s'}` is `o(ℓ_in^{-3·10^{-8}})`."

`DetTail` is this conclusion along one deterministic path (`Ĥ`, `Ḣ`, `Ỹ'`, `g₀`: values of one sample, `Ĥ`, `Ḣ` Hermitian of
range one, `Ỹ'` following the rule of §13), in the setting and with the quantifier prefix of `RowBound` (no `K`), at the lattice
radius `r = ⌊h̃(s')ℓ_in^{10^{-8}}⌋` of the test of Step 4 and in either orientation:
* at `s' ∈ [s₀, s_fin]` in the range `h̃ ≤ hℓ_in^{10^{-8}}`, with `s₁ = stepStart ℓ_in η_j s'` (the paper's `s₁`), the right side
  of `s₁` reached and, if `s₁ < s'`, unstopped: for every upper solution `g₁` at the right value of `s₁`,
  `h(s')^{-2}·(far row mass of op X̄_{s'}) ≤ ℓ_in^{-3·10^{-8}}`, `X̄_{s'} = 𝒴_{s'-s₁}(X⁺_{s₁})` (Step 2 if `s₁ > s₀`, Step 3 if
  `s₁ = s₀`; `s₁ = s' = s₀` is included, there `X̄ = X⁺_{s₀}`, the data after the first correction);
* at the left side of `s₀` (the initial data, reached): the same bound for `X⁺` itself (the profile of `InitialEstimate`).

Status: statement only. Its proof is `step2_set` with the numerics of Step 2 (case `s₁ > s₀`) and Step 3 (`s₁ = s₀`:
`step3_far_le`, `xjump_row`, the profile of order `q_in`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M8Tail

/-- **The tail of the deterministic continuation** (Steps 2–3, proof of Lemma 13.9) along one path.
-/
def DetTail : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μdet : ℝ, 0 < μdet ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μdet →
  ∃ μ₀det : ℝ, 0 < μ₀det ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀det →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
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
    ∀ (Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ),
      (∀ u, (Hhat u).IsHermitian ∧ IsRangeOne (Hhat u)) → (∀ u, (Hdot u).IsHermitian ∧ IsRangeOne (Hdot u)) →
      M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ Hhat Hdot Ytilde g₀ →
    let L := ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))
    (∀ (s' : ℝ) (j : ℕ) (tr : Bool) (y : Λ), s₀ ≤ s' → s' ≤ sFin → j ≤ jfin →
      heightLength (1 - s') 0 ≤ heightLength (1 - s') (M8.eta ℓ j) * L →
      let s₁ := stepStart ℓin (M8.eta ℓ j) s'
      let z := M8.param E ℓ j
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s₁ →
      (s₁ < s' → M8.UnstoppedRight S 𝒬 E ℓ ℓin μ qpol qStar Hhat Ytilde g₀ s₁) →
      ∀ g₁ : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁) S s₁ z g₁ →
      let G₁ := shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde s₁) S s₁ z g₁
      (heightLength (1 - s') (M8.eta ℓ j) ^ 2)⁻¹ *
          wMass (orient tr (continuation S (s' - s₁) (twoRes G₁ G₁ᴴ))) (fun _ => 1) y
            (farSet y.1 ⌊heightLength (1 - s') 0 * L⌋₊) ≤ ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) ∧
    (∀ (j : ℕ) (tr : Bool) (y : Λ), j ≤ jfin →
      heightLength (1 - s₀) 0 ≤ heightLength (1 - s₀) (M8.eta ℓ j) * L →
      let z := M8.param E ℓ j
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ s₀ →
      ∀ g : Λ → ℂ, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde s₀) S s₀ z g →
      let G := shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde s₀) S s₀ z g
      (heightLength (1 - s₀) (M8.eta ℓ j) ^ 2)⁻¹ *
          wMass (orient tr (twoRes G Gᴴ)) (fun _ => 1) y (farSet y.1 ⌊heightLength (1 - s₀) 0 * L⌋₊) ≤
        ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))))

end QD.M8Tail
