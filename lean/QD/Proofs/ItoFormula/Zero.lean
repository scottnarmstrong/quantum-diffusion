module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A random variable that is eventually in sets of small (outer) measure vanishes

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

`QD.ItoFormula.ae_abs_le_of_eventually_mem`: if, for every `η > 0`, almost every `ω ∈ G` with `|Δ ω| > δ` eventually lies in sets
`E n` of measure at most `η`, then `|Δ| ≤ δ` almost everywhere on `G`. `Δ`, `G` and `E n` need not be measurable (the
measure of an increasing union of arbitrary sets is the supremum of their measures), so the lemma applies to the time integral of
a drift that is not assumed measurable. The Chebyshev and Markov bounds `QD.ItoFormula.measure_le_abs_le` and
`QD.ItoFormula.measure_le_le` provide the sets.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem ae_abs_le_of_eventually_mem {Δ : Ω → ℝ} {G : Set Ω} {δ : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ E : ℕ → Set Ω, (∀ᶠ n in atTop, P (E n) ≤ ENNReal.ofReal η) ∧
      ∀ᵐ ω ∂P, ω ∈ G → δ < |Δ ω| → ∀ᶠ n in atTop, ω ∈ E n) :
    ∀ᵐ ω ∂P, ω ∈ G → |Δ ω| ≤ δ := by
  have hle : ∀ η : ℝ, 0 < η → P {ω | ¬(ω ∈ G → |Δ ω| ≤ δ)} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨E, hE, hB⟩ := h η hη
    obtain ⟨N, hN⟩ := eventually_atTop.1 hE
    rw [ae_iff] at hB
    let T : ℕ → Set Ω := fun m => ⋂ n ∈ Ici m, E n
    have hT : Monotone T := fun m m' hmm' => biInter_subset_biInter_left fun n hn => le_trans hmm' hn
    have hsub : {ω | ¬(ω ∈ G → |Δ ω| ≤ δ)} ⊆
        {ω | ¬(ω ∈ G → δ < |Δ ω| → ∀ᶠ n in atTop, ω ∈ E n)} ∪ ⋃ m, T m := by
      intro ω hω
      simp only [mem_ofPred_eq, Classical.not_imp, not_le] at hω
      by_cases hev : ∀ᶠ n in atTop, ω ∈ E n
      · obtain ⟨m, hm⟩ := eventually_atTop.1 hev
        exact Or.inr (mem_iUnion.2 ⟨m, mem_iInter₂.2 fun n hn => hm n hn⟩)
      · exact Or.inl fun h' => hev (h' hω.1 hω.2)
    calc P {ω | ¬(ω ∈ G → |Δ ω| ≤ δ)}
        ≤ P {ω | ¬(ω ∈ G → δ < |Δ ω| → ∀ᶠ n in atTop, ω ∈ E n)} + P (⋃ m, T m) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 0 + ENNReal.ofReal η := by
          rw [hB, hT.measure_iUnion]
          refine add_le_add le_rfl (iSup_le fun m => ?_)
          exact (measure_mono (biInter_subset_of_mem (mem_Ici.2 (le_max_left m N)))).trans
            (hN _ (le_max_right m N))
      _ = ENNReal.ofReal η := zero_add _
  rw [ae_iff]
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm (ge_of_tendsto' htend fun n => hle _ (by positivity)) bot_le

/-- Chebyshev's inequality in the form used with second moments. -/
theorem measure_le_abs_le [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable (fun ω => f ω ^ 2) P) {c : ℝ}
    (hc : 0 < c) : P {ω | c ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) / c ^ 2) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg (f ω)) hf (c ^ 2)
  have hset : {ω | c ≤ |f ω|} = {ω | c ^ 2 ≤ f ω ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sq_abs (f ω)]
    exact (pow_le_pow_iff_left₀ hc.le (abs_nonneg _) two_ne_zero).symm
  rw [hset, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

end QD.ItoFormula
