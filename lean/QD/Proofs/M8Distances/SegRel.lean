module

public import QD.Proofs.M8Distances.RelDeriv

/-!
# Lemma 13.8: Corollary 6.11 with one enlargement along the segment (proof of Lemma 13.8)

"Apply Corollary 6.11 with one enlargement, `ℰ = ℰ_{τ,η_j}` and `r = h_in`, allowed by (5.30). The terms inside
the enlargements contribute at most `Cℓ_in^{10·10⁻⁸-800}`. By Step 1 those outside contribute at most `ℓ_in^{-10⁵C_vol}` ..."

`relNorm_sub_le_of_oneEnlarge`: `relNorm_sub_le_of_boxDeriv` with `U₁ = U₂ = U` (one enlargement). The middle sums are empty,
so the bound is `K m (n₁/h₀)²(ε₀ + ε₂) + K(1 + τn²)ε₂`: `ε₀` the norm of each group derivative (`norm_circDeriv_shift_le`,
`SegFactors.lean`), `ε₂` the entries outside the enlargements summed over the groups (Step 1, the far-sum step).
-/

@[expose] public section

open Set
open scoped Matrix ENNReal

namespace QD.M8Distances

/-- **The relative change along the segment with one enlargement.** -/
theorem relNorm_sub_le_of_oneEnlarge (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (ι : Type) [Fintype ι] (C : ℝ → Matrix Λ Λ ℂ) (Y : ℝ → ι → Matrix Λ Λ ℂ),
      (∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun v => Matrix.of.symm (C v)) (Matrix.of.symm (∑ i, Y u i)) u) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, HasZeroSums (Y u i)) →
    ∀ (U : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ : ℝ) (m : ℕ),
      (∀ i, (o i).1 ∈ U i) → (∀ i, IsBoxWithSidesAtMost n₁ (U i)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
    ∀ ε₀ ε₂ : ℝ, 0 ≤ ε₀ → 0 ≤ ε₂ →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, matOpNorm (Y u i) ≤ ε₀) →
      (∀ u ∈ Icc (0 : ℝ) 1, (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y u i p.1 p.2‖) ≤ ε₂) →
      relNorm (energyForm (walkMatrix cd Λ) τ η) (C 1 - C 0) ≤
        ENNReal.ofReal (K * m * (n₁ / h₀) ^ 2 * (ε₀ + ε₂) + K * (1 + τ * n ^ 2) * ε₂) := by
  obtain ⟨K, hK, h⟩ := relNorm_sub_le_of_boxDeriv hEnt hFl hc0 hc1
  refine ⟨K, hK, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι _ C Y hd hz U o n₁ m hU hbox hm hr
    ε₀ ε₂ hε₀ hε₂ h0 h2 => ?_⟩
  have hmid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∑ p : Λ × Λ with (p.1.1 ∈ U i ∧ p.2.1 ∈ U i) ∧ ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i),
      ‖Y u i p.1 p.2‖ ≤ 0 := fun u _ i => by
    rw [Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp).2.2]
  have hb := h n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι C Y hd hz U U o n₁ n₁ m m
    (fun i => ⟨subset_rfl, hU i⟩) (fun i => ⟨hbox i, hbox i⟩) hm hm hr le_rfl ε₀ 0 ε₂ hε₀ le_rfl hε₂ h0 hmid h2
  refine hb.trans_eq ?_
  congr 1
  ring

end QD.M8Distances
