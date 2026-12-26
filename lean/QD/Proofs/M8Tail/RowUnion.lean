module

public import QD.Proofs.M8Tail.RowTail

/-!
# The union of the row tails over the stretches (proof of Lemma 13.9)

"By the scalar exponential martingale inequality with `w = ℓ_in^{0.001}` and a union over all rows, the supremum of the stochastic
integral in maximum norm ... outside probability `Cn³e^{-cw}`."

The stretches `[c_i, c_{i+1}]`, `i < k`, each carry their own stopped Itô integral `N_i` (from `stretch_ito`). If every row of
every `N_i` has bracket rate at most `ρ` up to its stop and `ρ(c_{i+1} - c_i) ≤ K`, then the event that some increment
`N_i(t) - N_i(c_i)` (`c_i ≤ t ≤ c_{i+1}`, `t ≤ τ_i`) has an entry of size `≥ 2u` has probability at most
`4k|σ|e^{-u²/(2K)}` (`row_union`: `row_tail` with `A = Ω` and a union bound).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Tail

variable {Ω κ σ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] [Fintype σ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The union over the stretches.** -/
theorem row_union (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {k : ℕ} {c : ℕ → ℝ≥0} {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : ∀ i < k, IsStoppingTime ℱ (τ i))
    {B : ℕ → κ → ℝ≥0 → Ω → σ → ℂ} {N : ℕ → ℝ≥0 → Ω → σ → ℂ} (hN : ∀ i < k, IsItoIntegral P ℱ W (B i) (N i))
    {ρ K u : ℝ} (hK : 0 < K) (hρ : 0 ≤ ρ) (hρK : ∀ i < k, ρ * ((c (i + 1) : ℝ) - c i) ≤ K) (hu : 0 ≤ u)
    (hb : ∀ i < k, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, c i ≤ s → s ≤ c (i + 1) → (s : WithTop ℝ≥0) ≤ τ i ω →
      ∀ x, ∑ ι, ‖B i ι s ω x‖ ^ 2 ≤ ρ) :
    P {ω | ∃ i < k, ∃ t : ℝ≥0, c i ≤ t ∧ t ≤ c (i + 1) ∧ (t : WithTop ℝ≥0) ≤ τ i ω ∧
        ∃ x, 2 * u ≤ ‖N i t ω x - N i (c i) ω x‖} ≤
      ENNReal.ofReal (4 * k * Fintype.card σ * Real.exp (-(u ^ 2) / (2 * K))) := by
  have hP : IsProbabilityMeasure P := hW.1
  set e : ℝ := 4 * Fintype.card σ * Real.exp (-(u ^ 2) / (2 * K)) with he
  set E : ℕ → Set Ω := fun i => Set.univ ∩ {ω | ∃ t : ℝ≥0, c i ≤ t ∧ t ≤ c (i + 1) ∧ (t : WithTop ℝ≥0) ≤ τ i ω ∧
    ∃ x, 2 * u ≤ ‖N i t ω x - N i (c i) ω x‖} with hE
  have hEi : ∀ i < k, P (E i) ≤ ENNReal.ofReal e := fun i hi => by
    have h := row_tail hItoF hVille hW (hN i hi) (hτ i hi) hK hρ (hρK i hi) hu (hb i hi) MeasurableSet.univ
    rwa [measure_univ, mul_one] at h
  have hsub : {ω | ∃ i < k, ∃ t : ℝ≥0, c i ≤ t ∧ t ≤ c (i + 1) ∧ (t : WithTop ℝ≥0) ≤ τ i ω ∧
      ∃ x, 2 * u ≤ ‖N i t ω x - N i (c i) ω x‖} ⊆ ⋃ i ∈ Finset.range k, E i := by
    rintro ω ⟨i, hi, ht⟩
    exact Set.mem_biUnion (Finset.mem_range.2 hi) ⟨Set.mem_univ ω, ht⟩
  have he0 : 0 ≤ e := by positivity
  calc _ ≤ P (⋃ i ∈ Finset.range k, E i) := measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range k, P (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range k, ENNReal.ofReal e :=
        Finset.sum_le_sum fun i hi => hEi i (Finset.mem_range.1 hi)
    _ = ENNReal.ofReal (4 * k * Fintype.card σ * Real.exp (-(u ^ 2) / (2 * K))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), he]
        congr 1
        ring

end QD.M8Tail
