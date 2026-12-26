module

public import QD.Statements.Exist.AugmentBrownian
public import QD.Lib.Augmented

/-!
# A Brownian family stays Brownian for the null-augmented filtration: the proof

Every set of `ℱ t ⊔ σ{P-null measurable sets}` is `P`-a.e. equal to a set of `ℱ t` (`QD.Lib.Augmented`). A family `W'` a.e.
equal to `W` (jointly in the index and the time) has the same laws (`IsPreBrownianReal.congr`), a.e. continuous paths, independent
coordinates (`iIndepFun.congr`), and its increments after `t` are a.e. equal to those of `W`; so the product formula for `Indep`
passes from `(W, ℱ t)` to `(W', ℱN t)` through `measure_congr`. Zeroing the paths on a null set `N ∈ ℱN 0` is such a family.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace QD.AugmentBrownian

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Clause (1): an adapted family a.e. equal to `W` is Brownian for the augmented filtration. -/
theorem isBrownianFamily_of_ae_eq {κ : Type} {ℱ ℱN : Filtration ℝ≥0 mΩ} {W W' : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W)
    (hN : ∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0})
    (hW'm : ∀ i t, Measurable[ℱN t] (W' i t)) (hae : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) :
    IsBrownianFamily P ℱN W' := by
  obtain ⟨hP, hBr, hInd, -, hIndep⟩ := hW
  refine ⟨hP, fun i => ?_, ?_, hW'm, fun t => ?_⟩
  · exact
      { toIsPreBrownianReal :=
          (hBr i).toIsPreBrownianReal.congr fun t => by
            filter_upwards [hae] with ω h using (h i t).symm
        cont := by
          filter_upwards [(hBr i).cont, hae] with ω hc h
          have e : (fun s => W' i s ω) = fun s => W i s ω := funext fun s => h i s
          rw [e]
          exact hc }
  · refine hInd.congr fun i => ?_
    filter_upwards [hae] with ω h
    exact funext fun s => (h i s).symm
  · rw [Indep_iff]
    intro A B hA hB
    obtain ⟨S, hS, rfl⟩ := hA
    rw [hN t] at hB
    obtain ⟨B₀, hB₀, hBB₀⟩ := QD.Lib.Augmented.exists_ae_eq_of_measurableSet_sup (ℱ t) hB
    have hAA₀ : (fun ω i u => W' i (t + u) ω - W' i t ω) ⁻¹' S =ᵐ[P]
        (fun ω i u => W i (t + u) ω - W i t ω) ⁻¹' S := by
      refine Eventually.set_eq ?_
      filter_upwards [hae] with ω h
      have e : (fun i u => W' i (t + u) ω - W' i t ω) = fun i u => W i (t + u) ω - W i t ω := by
        funext i u
        rw [h, h]
      simp only [Set.mem_preimage, e]
    rw [measure_congr (hAA₀.inter hBB₀), measure_congr hAA₀, measure_congr hBB₀]
    exact (Indep_iff _ _ P).1 (hIndep t) _ _ ⟨S, hS, rfl⟩ hB₀

/-- **Claim `AugmentBrownian`.** -/
theorem proof : QD.AugmentBrownian.Stmt := by
  intro Ω mΩ P ℱ ℱN κ W hW hN
  refine ⟨fun W' hW'm hae => isBrownianFamily_of_ae_eq hW hN hW'm hae, fun N hNm hPN => ?_⟩
  refine isBrownianFamily_of_ae_eq hW hN (fun i t => ?_) ?_
  · have hNt : MeasurableSet[ℱN t] Nᶜ := by
      rw [hN t]
      have hNg : MeasurableSet[MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0}] N :=
        MeasurableSpace.measurableSet_generateFrom ⟨hNm, hPN⟩
      exact ((le_sup_right : _ ≤ ℱ t ⊔ _) N hNg).compl
    have hWt : Measurable[ℱN t] (W i t) := by
      rw [hN t]
      exact (hW.2.2.2.1 i t).mono le_sup_left le_rfl
    exact hWt.indicator hNt
  · filter_upwards [compl_mem_ae_iff.2 hPN] with ω hω i t
    exact Set.indicator_of_mem hω _

end QD.AugmentBrownian
