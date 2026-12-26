module

public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Library: the time integral of a progressive process is adapted
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.TimeIntegral

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma stronglyAdapted_timeIntegral {g : ℝ≥0 → Ω → ℝ} (hg : IsStronglyProgressive ℱ g) :
    StronglyAdapted ℱ fun t ω => timeIntegral (fun s => g s ω) 0 t := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hF : StronglyMeasurable fun p : ℝ × Ω => g (min p.1.toNNReal t) p.2 :=
    (hg t).comp_measurable ((((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk.prodMk
      measurable_snd) : Measurable fun p : ℝ × Ω =>
        ((⟨min p.1.toNNReal t, min_le_right _ _⟩ : Set.Iic t), p.2))
  have h := hF.integral_prod_left' (μ := volume.restrict (Set.Ioc (0 : ℝ) t))
  have e : (fun ω => timeIntegral (fun s => g s ω) 0 t)
      = fun ω => ∫ s in Set.Ioc (0 : ℝ) t, g (min s.toNNReal t) ω := by
    funext ω
    rw [timeIntegral, NNReal.coe_zero, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  change StronglyMeasurable fun ω => timeIntegral (fun s => g s ω) 0 t
  rw [e]
  exact h

end QD.Lib.TimeIntegral
