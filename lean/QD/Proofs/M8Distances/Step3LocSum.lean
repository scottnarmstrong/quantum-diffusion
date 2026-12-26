module

public import QD.Proofs.M8Distances.Step3LocTail
public import QD.Proofs.M8Distances.Step3Loc

/-!
# Lemma 13.8, Step 3 (Step 3 ): the localized tail of a sum of group increments

"On intervals starting with `h̃_in ≤ 2h_in`, group the sites and bonds as in Step 2. … The tails of the integrated coefficients
satisfy the estimate of that step by the scalar exponential martingale inequality applied entrywise to the stopped coefficients of
Step 1. … Thus (6.28) and the block bound for the diagonal give `ℓ_in^{-0.015}` in the distance."

`loc_tail_of_groups` (`Step3.lean`): for group increments `I k` (`QD.M3.IsGroupIncrement`, `k : K`) up to a
stopping time `σ ≤ s_in + 1` whose increments `I k t - I k s_in` add up to `Y t` and have zero sums (a.s., on `[s_in, σ]`), whose
noise and drift coefficients have entries `≤ δ`, `≤ δ_D` outside `U k × U k` (boxes of sides `≤ n₁`, overlap `≤ m`, `o k ∈ U k`,
`h₀ ≤ n₁`), and whose norms exceed `ε₀` with probability `≤ p₁` given `A ∈ ℱ_{s_in}`: the relative norm
`‖Y t‖_{ℰ_{τ,η}}` exceeds `C m (n₁/h₀)²(ε₀ + ε₂) + C(1 + τn²)ε₂`, `ε₂ = |K||Λ|²(2√(2w)(#dirs + 1)^{1/2}δ + δ_D)`, for some
`t ∈ [s_in, σ]` with probability `≤ |K|(p₁ + 2|Λ × Λ × Bool|e^{-w})` given `A`. Union bound over the groups of `group_far_tail`
(far entries) and of the norm tails; on the complement `relNorm_groups_le` with `farSum_le_of_entry`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace QD.M8Distances

/-- **The localized tail of a sum of group increments** (proof of Lemma 13.8). See the module docstring.
-/
theorem loc_tail_of_groups (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (M : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ Wc →
    ∀ (sIn : ℝ≥0) (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, (σ ω : ℝ) ≤ sIn + 1) →
    ∀ (K : Type) [Fintype K] (𝒮 : K → Finset (Root Λ)) (N : K → CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ)
      (D : K → ℝ≥0 → Ω → Matrix Λ Λ ℂ) (I : K → ℝ≥0 → Ω → Matrix Λ Λ ℂ),
      (∀ k, M3.IsGroupIncrement P ℱ Wc (𝒮 k) sIn σ (N k) (D k) (I k)) →
    ∀ Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      (∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω → ∑ k, (I k t ω - I k sIn ω) = Y t ω) →
      (∀ k, ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω → HasZeroSums (I k t ω - I k sIn ω)) →
    ∀ (U : K → Finset (Fin 3 → ℤ)) (o : K → Λ) (n₁ : ℝ) (m : ℕ),
      (∀ k, (o k).1 ∈ U k) → (∀ k, IsBoxWithSidesAtMost n₁ (U k)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
    ∀ δ δD w ε₀ : ℝ, 0 < δ → 0 ≤ δD → 0 < w → 0 ≤ ε₀ →
      (∀ k ω ι t, ι.root ∈ 𝒮 k → sIn < t → t ≤ σ ω → ∀ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) →
        ‖N k ι t ω x y‖ ≤ δ) →
      (∀ k ω t, sIn < t → t ≤ σ ω → ∀ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) → ‖D k t ω x y‖ ≤ δD) →
    ∀ (p₁ : ℝ≥0∞) (A : Set Ω), MeasurableSet[ℱ sIn] A →
      (∀ k, P (A ∩ {ω | ∃ t, sIn ≤ t ∧ t ≤ σ ω ∧ ε₀ < matOpNorm (I k t ω - I k sIn ω)}) ≤ p₁ * P A) →
    let ε₂ : ℝ := Fintype.card K * ((Fintype.card Λ : ℝ) ^ 2 *
      (2 * (√(2 * w) * (√(Fintype.card (CubeDirection Λ M) + 1) * δ)) + δD))
    P (A ∩ {ω | ∃ t, sIn ≤ t ∧ t ≤ σ ω ∧
        ENNReal.ofReal (C * m * (n₁ / h₀) ^ 2 * (ε₀ + ε₂) + C * (1 + τ * n ^ 2) * ε₂) <
          relNorm (energyForm (walkMatrix cd Λ) τ η) (Y t ω)}) ≤
      (Fintype.card K : ℝ≥0∞) * (p₁ + 2 * Fintype.card (Λ × Λ × Bool) * ENNReal.ofReal (Real.exp (-w))) * P A := by
  obtain ⟨C, hC, hrel⟩ := relNorm_groups_le hEnt hFl hc0 hc1
  refine ⟨C, hC, ?_⟩
  intro n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h M Ω mΩ P ℱ Wc hW sIn σ hσ hσ1 K _ 𝒮 N D I hI Y hY hZ U o n₁ m
    hU hbox hm hr δ δD w ε₀ hδ hδD hw hε₀ hN hD p₁ A hA htail ε₂
  classical
  set β : ℝ := 2 * (√(2 * w) * (√(Fintype.card (CubeDirection Λ M) + 1) * δ)) + δD with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hfar : ∀ k, P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ σ ω ∧ ∃ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) ∧
      β < ‖(I k t ω - I k sIn ω) x y‖}) ≤
        (2 * Fintype.card (Λ × Λ × Bool) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-w)) * P A := fun k =>
    group_far_tail hItoF hVille hW hσ hσ1 (hI k) (fun x y : Λ => ¬(x.1 ∈ U k ∧ y.1 ∈ U k)) hδ hδD hw (hN k) (hD k) hA
  have hnull : ∀ᵐ ω ∂P, (∀ t, sIn ≤ t → t ≤ σ ω → ∑ k, (I k t ω - I k sIn ω) = Y t ω) ∧
      ∀ k t, sIn ≤ t → t ≤ σ ω → HasZeroSums (I k t ω - I k sIn ω) := hY.and (ae_all_iff.2 hZ)
  refine le_trans (measure_mono_ae (t := (⋃ k, A ∩ {ω | ∃ t, sIn ≤ t ∧ t ≤ σ ω ∧
      ε₀ < matOpNorm (I k t ω - I k sIn ω)}) ∪ ⋃ k, A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ σ ω ∧
      ∃ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) ∧ β < ‖(I k t ω - I k sIn ω) x y‖}) ?_) ?_
  · filter_upwards [hnull] with ω hω
    rintro ⟨hωA, t, h1, h2, hbig⟩
    by_cases hk : ∃ k, ε₀ < matOpNorm (I k t ω - I k sIn ω)
    · obtain ⟨k, hk⟩ := hk
      exact Or.inl (Set.mem_iUnion.2 ⟨k, hωA, t, h1, h2, hk⟩)
    by_cases hf : ∃ k, ∃ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) ∧ β < ‖(I k t ω - I k sIn ω) x y‖
    · obtain ⟨k, x, y, hxy, hb⟩ := hf
      exact Or.inr (Set.mem_iUnion.2 ⟨k, hωA, t, h1, h2, x, y, hxy, hb⟩)
    exfalso
    have hk' : ∀ k, matOpNorm (I k t ω - I k sIn ω) ≤ ε₀ := fun k => le_of_not_gt fun h => hk ⟨k, h⟩
    have hf' : ∀ k (x y : Λ), ¬(x.1 ∈ U k ∧ y.1 ∈ U k) → ‖(I k t ω - I k sIn ω) x y‖ ≤ β :=
      fun k x y hxy => le_of_not_gt fun hb => hf ⟨k, x, y, hxy, hb⟩
    have key := hrel n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h K (fun k => I k t ω - I k sIn ω)
      (fun k => hω.2 k t h1 h2) U o n₁ m hU hbox hm hr ε₀ ε₂ hε₀ hk'
      (farSum_le_of_entry (fun k => I k t ω - I k sIn ω) U hβ0 hf')
    rw [hω.1 t h1 h2] at key
    exact absurd key (not_le.2 hbig)
  · refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)).trans ?_
    refine (add_le_add (Finset.sum_le_sum fun k _ => htail k) (Finset.sum_le_sum fun k _ => hfar k)).trans ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    exact le_of_eq (by ring)

end QD.M8Distances
