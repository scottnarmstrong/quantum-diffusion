module

public import QD.Proofs.M8Distances.CBound
public import QD.Lib.M8Lengths

/-!
# Lemma 13.8, Step 3: `CIntervalBound` from the per-interval bound with a threshold on `ℓ_in`

`PerIntervalBound` is `CIntervalBound` with the last constant `M₀` replaced by a threshold `L₀` on `ℓ_in = M8.ellIn M Θ`
(chosen in the same place, after `ε`): it is the statement of `perInterval_bound` (the probability at one
`(K, [c', c''), j, s')`, proved by `perInterval_of_sample`, `sampleBound_of_loc` and `locCircBound_holds`, where `μ_max`,
`K, p`, `q*₀` and `L₀` are chosen).

`cIntervalBound_of_perInterval`: `CIntervalBound` from `PerIntervalBound`, with `μ_max` and `q*₀` passed on and
`M₀ = max(L₀, 1)^{1/e}`, `e = 0.9·10⁻⁹`: `ℓ_in ≥ M^e` (`Lib.M8Lengths.ellIn_bounds`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The per-interval bound with a threshold on `ℓ_in`** (the statement of `perInterval_bound`). See the module docstring. -/
def PerIntervalBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax → ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ < μ →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol → ∀ Cm : ℕ,
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid → ∀ ε : ℝ, 0 < ε →
  ∃ L₀ : ℝ, ∀ M : ℕ, 1 ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → L₀ ≤ M8.ellIn M Θ → 1 ≤ M8.cellSide Θ →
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
    QD.Lib.M8LawSetting.ForallLawSample S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁ sFin
      fun Ω _ P _ _ _ F _ What _ g₀ Ytilde =>
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let Reached : Ω → ℝ → Bool → Prop := fun ω t side => if side = true then RR ω t else RL ω t
    let Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω t side =>
      if side = true then M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t else M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    ∀ K : ℝ, ∀ c' c'' : ℝ, IsCorrectionInterval ℓ ℓin c' c'' → ∀ j, j ≤ jfin →
    ∀ s' ∈ meshHorizons ℓ ℓin Cm, c' ≤ s' →
    P' {ω | ∃ t : ℝ, c' ≤ t ∧ t < c'' ∧ RL ω t ∧
        (∀ u, s₀ ≤ u → u < t → ∀ side : Bool, Reached ω u side → ∀ j', j' ≤ jfin → ∀ g : Λ → ℂ,
          IsUpperSolution (Hside ω u side) S u (M8.param E ℓ j') g →
          Good S 𝒬 E ℓ ℓin K (G0 ω j') (Hside ω u side) u j' g) ∧
        ¬ IntervalConcl S 𝒬 ℓin (kCorr ℓ ℓin) (M8.param E ℓ j) c' t s'
          (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) c') (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t)} ≤
      ENNReal.ofReal (ε / (5 * kCorr ℓ ℓin * (jfin + 1) * (meshHorizons ℓ ℓin Cm).ncard))

/-- The exponent `e = 0.9·10⁻⁹` of `ℓ_in ≥ M^e` (`Lib.M8Lengths.ellIn_bounds`). -/
noncomputable def ellInExp : ℝ := 9 / 10 * (10 : ℝ) ^ (-9 : ℤ)

lemma ellInExp_pos : 0 < ellInExp := by unfold ellInExp; positivity

/-- `M ≥ max(L₀, 1)^{1/e}` gives `ℓ_in ≥ L₀`. -/
lemma le_ellIn_of_le {M : ℕ} {b₁ b₂ cbox Θ ℓ L₀ : ℝ} (hS : M8.IsSetup M b₁ b₂ cbox Θ ℓ)
    (hM : max L₀ 1 ^ ellInExp⁻¹ ≤ M) : 1 ≤ M ∧ L₀ ≤ M8.ellIn M Θ := by
  have h1 : (1 : ℝ) ≤ max L₀ 1 ^ ellInExp⁻¹ :=
    Real.one_le_rpow (le_max_right _ _) (inv_nonneg.2 ellInExp_pos.le)
  have hM1 : 1 ≤ M := by exact_mod_cast h1.trans hM
  refine ⟨hM1, le_trans (le_max_left _ 1) (le_trans ?_ (QD.Lib.M8Lengths.ellIn_bounds hM1 hS).1)⟩
  calc max L₀ 1 = (max L₀ 1 ^ ellInExp⁻¹) ^ ellInExp :=
        (Real.rpow_inv_rpow (by positivity) ellInExp_pos.ne').symm
    _ ≤ (M : ℝ) ^ ellInExp := Real.rpow_le_rpow (by positivity) hM ellInExp_pos.le

/-- **`CIntervalBound` from the per-interval bound**. See the module docstring. -/
theorem cIntervalBound_of_perInterval (h : PerIntervalBound) : CIntervalBound := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ h1 h2 h3
  obtain ⟨μmax, hμ, h⟩ := h cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ h1 h2 h3
  refine ⟨μmax, hμ, fun μ hμ0 hμm μ₀ h0 h01 b₁ b₂ hb1 hb12 Cvol hCvol qpol hq Cm => ?_⟩
  obtain ⟨q₀, h⟩ := h μ hμ0 hμm μ₀ h0 h01 b₁ b₂ hb1 hb12 Cvol hCvol qpol hq Cm
  refine ⟨q₀, fun qStar hqs qin cbox hcb Cgrid hCg ε hε => ?_⟩
  obtain ⟨L₀, h⟩ := h qStar hqs qin cbox hcb Cgrid hCg ε hε
  refine ⟨max L₀ 1 ^ ellInExp⁻¹, fun M hM Θ ℓ hS => ?_⟩
  obtain ⟨hM1, hL⟩ := le_ellIn_of_le hS hM
  exact h M hM1 Θ ℓ hS hL

end QD.M8Distances
