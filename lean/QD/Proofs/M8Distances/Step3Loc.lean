module

public import QD.Lib.BoxEntries

/-!
# Lemma 13.8, Step 3 (Step 3 ): the relative norm of a sum of group increments, one enlargement

"On intervals starting with `h̃_in ≤ 2h_in`, group the sites and bonds as in Step 2. … Thus (6.28) and the block
bound for the diagonal give `ℓ_in^{-0.015}` in the distance." The grouping of Step 2 uses one enlargement ("Apply
Corollary 6.11 with one enlargement, `ℰ = ℰ_{τ,η_j}` and `r = h_in`, allowed by (5.30)").

* `relNorm_groups_le`: `QD.Lib.BoxEntries.relNorm_sum_boxes_le` (Corollary 6.11, `M1FloorClaim`) with `U₁ = U₂ = U` for a family
  of increments `Y i` with zero sums (`zeroSums_of_live`), norms `≤ ε₀` (`increments_of_live`, class `up₂ = false`) and far entry
  sums `≤ ε₂` (`group_far_tail`): `‖∑ Y_i‖_ℰ ≤ C m (n₁/h₀)²(ε₀ + ε₂) + C(1 + τn²)ε₂`.
* `farSum_le_of_entry`: far entries `≤ ε` give the far entry sum `≤ |ι||Λ|²ε`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M8Distances

/-- **The relative norm of a sum of group increments with one enlargement** (proof of Lemma 13.8). -/
theorem relNorm_groups_le (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (ι : Type) [Fintype ι] (Y : ι → Matrix Λ Λ ℂ), (∀ i, HasZeroSums (Y i)) →
    ∀ (U : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ : ℝ) (m : ℕ),
      (∀ i, (o i).1 ∈ U i) → (∀ i, IsBoxWithSidesAtMost n₁ (U i)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
    ∀ ε₀ ε₂ : ℝ, 0 ≤ ε₀ → (∀ i, matOpNorm (Y i) ≤ ε₀) →
      (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖) ≤ ε₂ →
      relNorm (energyForm (walkMatrix cd Λ) τ η) (∑ i, Y i) ≤
        ENNReal.ofReal (C * m * (n₁ / h₀) ^ 2 * (ε₀ + ε₂) + C * (1 + τ * n ^ 2) * ε₂) := by
  obtain ⟨C, hC, h⟩ := QD.Lib.BoxEntries.relNorm_sum_boxes_le hEnt hFl hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι _ Y hY U o n₁ m hU hbox hm hr ε₀ ε₂ hε₀ h0 h2 => ?_⟩
  have hmid : ∀ i, ∑ p : Λ × Λ with (p.1.1 ∈ U i ∧ p.2.1 ∈ U i) ∧ ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖ ≤ 0 :=
    fun i => (Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp).2.2).le
  refine (h n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι Y hY U U o n₁ n₁ m m (fun i => ⟨subset_rfl, hU i⟩)
    (fun i => ⟨hbox i, hbox i⟩) hm hm hr le_rfl ε₀ 0 ε₂ hε₀ le_rfl h0 hmid h2).trans_eq ?_
  congr 1
  ring

/-- Far entries at most `ε` give the far entry sum at most `|ι| |Λ|² ε`. -/
lemma farSum_le_of_entry {Λ : Finset (Fin 3 → ℤ)} {ι : Type} [Fintype ι] (Y : ι → Matrix Λ Λ ℂ)
    (U : ι → Finset (Fin 3 → ℤ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hY : ∀ i (x y : Λ), ¬(x.1 ∈ U i ∧ y.1 ∈ U i) → ‖Y i x y‖ ≤ ε) :
    (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖) ≤
      Fintype.card ι * ((Fintype.card Λ : ℝ) ^ 2 * ε) := by
  have h1 : ∀ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖ ≤ (Fintype.card Λ : ℝ) ^ 2 * ε := by
    intro i
    calc _ ≤ ∑ _p : Λ × Λ with ¬(_p.1.1 ∈ U i ∧ _p.2.1 ∈ U i), ε :=
          Finset.sum_le_sum fun p hp => hY i p.1 p.2 (Finset.mem_filter.1 hp).2
      _ ≤ ∑ _p : Λ × Λ, ε := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ ∑ _i : ι, (Fintype.card Λ : ℝ) ^ 2 * ε := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QD.M8Distances
