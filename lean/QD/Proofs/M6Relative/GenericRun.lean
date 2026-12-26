module

public import QD.Proofs.M6Relative.GenericStep4

/-!
# Lemma 10.7, Steps 2–4 (generic, for `C°` and `𝒞`): one horizon

"By (10.29), (10.22) and `s' - s_a ≤ h₀⁻²`, simultaneously for every box and all integration endpoints up to `s'`
and the stopping time, `‖Y_{Λ'}‖ ≤ C_qM^{-0.52}` … For each tail entry, (10.22) and integration of the drift give at most
`CM^{0.48}` times the coefficient error of Step 3 … Applying (6.29) … gives the desired bound."

`horizon_run`: a process `Φ` decomposed on the live times of `[s₀, s₁]` into box increments
`Y_b(t) = J_b(t) - J_b(s₀) + ∫_{s₀}^t D_b` with zero sums (the output of `boxes_of_decomp`), whose box coefficients have
variance `≤ a` and drift `≤ d`, and whose middle and outer cuts (`midCut`, `outCut`) have variance `≤ a₁`, `≤ a₂` and drift
`≤ d₁`, `≤ d₂`, satisfies, outside an event of probability `3|β|·2|Λ|e^{-u²/2}` and at every live time `t`, the bound of
`relNorm_boxes_of_cuts` on the relative norm of `Φ_t - Φ_{s₀}` with `ε₀ = u√((s₁ - s₀)a) + d(t - s₀)` and the same form for the
cuts. The coefficient bounds of the cuts are those of Step 3 (`norm_midCut_le_of_approx`, `familyVariance_le_sum_sq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- **One horizon, Steps 2–4**, for any process decomposed into box increments with zero sums. -/
theorem horizon_run (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (β : Type) [Fintype β] [DecidableEq β] (box : Root Λ → β) (U₁ U₂ : β → Finset (Fin 3 → ℤ)) (o : β → Λ)
      (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
      (∀ b, U₁ b ⊆ U₂ b ∧ (o b).1 ∈ U₁ b) →
      (∀ b, IsBoxWithSidesAtMost n₁ (U₁ b) ∧ IsBoxWithSidesAtMost n₂ (U₂ b)) →
      HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → h₀ ≤ n₁ → n₁ ≤ n₂ →
    ∀ N₂ : ℝ, (∀ b, ((Finset.univ.filter fun x : Λ => x.1 ∈ U₂ b).card : ℝ) ≤ N₂) →
    ∀ (M : ℕ) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) →
    ∀ (B B₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)) (J D : β → ℝ≥0 → Ω → (Λ → Λ → ℂ))
      (Φ : ℝ≥0 → Ω → (Λ → Λ → ℂ)) (σ : Ω → ℝ≥0) (s₀ s₁ : ℝ≥0), s₀ ≤ s₁ →
      (∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b)) →
      (∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s₁ ∧ t ≤ σ ω then B₀ ι t ω else 0) →
      (∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
        Φ t ω = Φ s₀ ω + ∑ b, (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t) ∧
        ∀ b, HasZeroSums (Matrix.of (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t))) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
        IntervalIntegrable (fun r : ℝ => D b r.toNNReal ω) volume s₀ t) →
    ∀ a d a₁ d₁ a₂ d₂ u : ℝ, 0 < a → 0 ≤ d → 0 < a₁ → 0 ≤ d₁ → 0 < a₂ → 0 < u →
      (∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω → ∀ b,
        familyVariance (fun ι => (Matrix.of (if box ι.root = b then B₀ ι t ω else 0) : Matrix Λ Λ ℂ)) ≤ a ∧
        ‖(Matrix.of (D b t ω) : Matrix Λ Λ ℂ)‖ ≤ d ∧
        familyVariance (fun ι => (Matrix.of (midCut (U₁ b) (U₂ b) (if box ι.root = b then B₀ ι t ω else 0)) :
          Matrix Λ Λ ℂ)) ≤ a₁ ∧
        ‖(Matrix.of (midCut (U₁ b) (U₂ b) (D b t ω)) : Matrix Λ Λ ℂ)‖ ≤ d₁ ∧
        familyVariance (fun ι => (Matrix.of (outCut (U₂ b) (if box ι.root = b then B₀ ι t ω else 0)) :
          Matrix Λ Λ ℂ)) ≤ a₂ ∧
        ‖(Matrix.of (outCut (U₂ b) (D b t ω)) : Matrix Λ Λ ℂ)‖ ≤ d₂) →
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (3 * (Fintype.card β * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t, s₀ ≤ t → t ≤ s₁ → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ η) (Matrix.of (Φ t ω - Φ s₀ ω)) ≤
          ENNReal.ofReal (C * m₁ * (n₁ / h₀) ^ 2 * ((u * √(((s₁ : ℝ) - s₀) * a) + d * ((t : ℝ) - s₀)) +
              N₂ ^ 2 * (u * √(((s₁ : ℝ) - s₀) * a₁) + d₁ * ((t : ℝ) - s₀)) +
              Fintype.card β * Fintype.card Λ ^ 2 * (u * √(((s₁ : ℝ) - s₀) * a₂) + d₂ * ((t : ℝ) - s₀))) +
            C * m₂ * (n₂ / h₀) ^ 2 * (N₂ ^ 2 * (u * √(((s₁ : ℝ) - s₀) * a₁) + d₁ * ((t : ℝ) - s₀))) +
            C * (1 + τ * n ^ 2) *
              (Fintype.card β * Fintype.card Λ ^ 2 * (u * √(((s₁ : ℝ) - s₀) * a₂) + d₂ * ((t : ℝ) - s₀)))) := by
  obtain ⟨C, hC, h4⟩ := relNorm_boxes_of_cuts hEnt hFl hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β _ _ box U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr
    hn₁₂ N₂ hN M Ω mΩ P ℱ W hW B B₀ J D Φ σ s₀ s₁ hs hJ hB hdec hint a d a₁ d₁ a₂ d₂ u ha hd ha₁ hd₁ ha₂ hu hco => ?_⟩
  obtain ⟨E₀, hE₀, k₀⟩ := box_increments hMax hW box σ hs hJ hB ha hu
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).1)
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).2.1) hint
  obtain ⟨E₁, hE₁, k₁⟩ := cut_increments hMax hW box (fun b => midCut (U₁ b) (U₂ b)) σ hs hJ hB ha₁ hu
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).2.2.1)
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).2.2.2.1) hint
  obtain ⟨E₂, hE₂, k₂⟩ := cut_increments hMax hW box (fun b => outCut (U₂ b)) σ hs hJ hB ha₂ hu
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).2.2.2.2.1)
    (by filter_upwards [hco] with ω h t h0 h1 h2 b using (h t h0 h1 h2 b).2.2.2.2.2) hint
  refine ⟨E₀ ∪ E₁ ∪ E₂, ?_, ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) hE₂).trans ?_)
    refine (add_le_add (add_le_add hE₀ hE₁) le_rfl).trans (le_of_eq ?_)
    have h0 : 0 ≤ (Fintype.card β : ℝ) * (2 * Fintype.card Λ) * Real.exp (-(u ^ 2) / 2) := by positivity
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0]
    congr 1
    ring
  filter_upwards [k₀, k₁, k₂, hdec] with ω g₀ g₁ g₂ gd hω t h0 h1 h2
  have hω₀ : ω ∉ E₀ := fun h => hω (Or.inl (Or.inl h))
  have hω₁ : ω ∉ E₁ := fun h => hω (Or.inl (Or.inr h))
  have hω₂ : ω ∉ E₂ := fun h => hω (Or.inr h)
  obtain ⟨hdecω, hz⟩ := gd t h0 h1 h2
  set Y : β → Matrix Λ Λ ℂ := fun b => Matrix.of (J b t ω - J b s₀ ω + timeIntegral (fun r => D b r ω) s₀ t) with hY
  have eΦ : (Matrix.of (Φ t ω - Φ s₀ ω) : Matrix Λ Λ ℂ) = ∑ b, Y b := by
    rw [hdecω, add_sub_cancel_left]
    ext x y
    simp only [hY, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) - s₀ := sub_nonneg.2 (NNReal.coe_le_coe.2 h0)
  rw [eΦ]
  exact h4 n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β Y hz U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂ N₂ _ _ _ hN
    (by positivity) (by positivity) (g₀ hω₀ t h0 h1 h2) (g₁ hω₁ t h0 h1 h2) (g₂ hω₂ t h0 h1 h2)

end QD.M6Relative
