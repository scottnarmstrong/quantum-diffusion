module

public import QD.Statements.M2.M2Entries
public import QD.Statements.M1.M1FloorClaim

/-!
# Library: the relative norm of a sum of box increments (Corollary 6.11 with `ℰ = ℰ_{τ,η}`, `r = h₀`)

"We apply Corollary 6.11 with `ℰ = ℰ_{τ',η}` and `r = h₀`, which is admissible by (5.30)." For a family of
increments `Y_i` (one per box) with zero sums, boxes `U₁ i ⊆ U₂ i` (the two enlargements) containing the anchor `o i`, and bounds
`ε₀` on each operator norm, `ε₁` on each middle part and `ε₂` on the total outer part, the relative norm of `∑ Y_i` is at most
`C m₁ (n₁/h₀)²(ε₀ + ε₁ + ε₂) + C m₂ (n₂/h₀)² ε₁ + C(1 + τn²) ε₂`, for every `0 < h₀ ≤ h(τ) = (τ + η)^{-1/2}`. The anchored split
itself is inside Corollary 6.11.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.Lib.BoxEntries

/-- **Step 4**: Corollary 6.11 with `ℰ = ℰ_{τ,η}`, `r = h₀`, admissible by `M1FloorClaim`. -/
theorem relNorm_sum_boxes_le (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (ι : Type) [Fintype ι] (Y : ι → Matrix Λ Λ ℂ), (∀ i, HasZeroSums (Y i)) →
    ∀ (U₁ U₂ : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
      (∀ i, U₁ i ⊆ U₂ i ∧ (o i).1 ∈ U₁ i) →
      (∀ i, IsBoxWithSidesAtMost n₁ (U₁ i) ∧ IsBoxWithSidesAtMost n₂ (U₂ i)) →
      HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → h₀ ≤ n₁ → n₁ ≤ n₂ →
    ∀ ε₀ ε₁ ε₂ : ℝ, 0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ i, matOpNorm (Y i) ≤ ε₀) →
      (∀ i, ∑ p : Λ × Λ with (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i), ‖Y i p.1 p.2‖ ≤ ε₁) →
      (∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i), ‖Y i p.1 p.2‖) ≤ ε₂ →
      relNorm (energyForm (walkMatrix cd Λ) τ η) (∑ i, Y i) ≤
        ENNReal.ofReal (C * m₁ * (n₁ / h₀) ^ 2 * (ε₀ + ε₁ + ε₂) + C * m₂ * (n₂ / h₀) ^ 2 * ε₁ +
          C * (1 + τ * n ^ 2) * ε₂) := by
  obtain ⟨C, hC, hE⟩ := hEnt cstar (1 / 2) hc0 hc1 (by norm_num)
  refine ⟨C, hC, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h ι _ Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂
    ε₀ ε₁ ε₂ hε₀ hε₁ h₀' h₁' h₂' => ?_⟩
  have hbx : IsBox Λ := by
    obtain ⟨a, rfl⟩ := hΛ
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    exact ⟨fun i => a i + 1, fun i => a i + n, fun i => by dsimp only; linarith, rfl⟩
  have hfloor := (hFl cstar hc0 hc1 Λ hbx cd hcd hdeg τ η η hτ.le hη le_rfl (by linarith)).2.1 h₀ hh₀ hh₀h
  refine (hE n Λ hΛ cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hfloor ι Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hβ₂0 : 0 ≤ ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i), ‖Y i p.1 p.2‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hε₂ : 0 ≤ ε₂ := hβ₂0.trans h₂'
  have hs₀ : (⨆ i, matOpNorm (Y i)) ≤ ε₀ := Real.iSup_le h₀' hε₀
  have hs₁ : (⨆ i, ∑ p : Λ × Λ with (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i),
      ‖Y i p.1 p.2‖) ≤ ε₁ := Real.iSup_le h₁' hε₁
  have hs₁0 : 0 ≤ ⨆ i, ∑ p : Λ × Λ with (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i),
      ‖Y i p.1 p.2‖ := Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs₀0 : 0 ≤ ⨆ i, matOpNorm (Y i) := Real.iSup_nonneg fun _ => norm_nonneg _
  have k₁ : 0 ≤ C * m₁ * (n₁ / h₀) ^ 2 := by positivity
  have k₂ : 0 ≤ C * m₂ * (n₂ / h₀) ^ 2 := by positivity
  have k₃ : 0 ≤ C * (1 + τ * n ^ 2) := by positivity
  gcongr
