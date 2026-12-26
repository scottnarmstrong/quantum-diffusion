module

public import QD.Lib.PairIncrement
public import QD.Defs.M3.Increments

/-!
# Library: entrywise measurability of the drift of the shifted resolvent
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.DriftMeas

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

section Meas

variable {α : Type*} [MeasurableSpace α]

lemma measM_sum {ι m n : Type*} (s : Finset ι) {A : ι → α → Matrix m n ℂ} (h : ∀ i ∈ s, MeasM (A i)) :
    MeasM fun a => ∑ i ∈ s, A i a := fun x y => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun i hi => h i hi x y

variable (S : Matrix Λ Λ ℝ) {s : α → ℝ} {G G₁ G₂ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma measurable_tau (hs : Measurable s) : Measurable fun a => (((1 - s a : ℝ)) : ℂ) :=
  Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs)

lemma measM_modDirection (hs : Measurable s) (hG : MeasM G) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    MeasM fun a => modDirection S (s a) (G a) V := by
  have hc : Measurable fun a => traceCoeff S (s a) (G a) V :=
    (measurable_mulVec (measM_traceSolve S hs hG) (measurable_siteTraces ((hG.mul (measM_const _)).mul hG))).neg
  exact (measM_const _).sub (MeasM.smul (measurable_tau hs) (measM_orbDiag (measurable_mulVec (measM_const _) hc)))

lemma measM_upsilonZeroOn (hs : Measurable s) (hG : MeasM G) (𝒮 : Finset (Root Λ)) :
    MeasM fun a => M3.upsilonZeroOn (M := M) S (s a) (G a) 𝒮 := by
  unfold M3.upsilonZeroOn upsilonZero
  exact measM_sum 𝒮 fun b _ => measM_sum _ fun ι _ =>
    (((measM_modDirection S hs hG _).mul hG).mul (measM_modDirection S hs hG _)).sub
      (((measM_const _).mul hG).mul (measM_const _))

lemma measM_resolventDriftOn (hs : Measurable s) (hG : MeasM G) (𝒮 : Finset (Root Λ)) :
    MeasM fun a => M3.resolventDriftOn S (s a) (G a) 𝒮 := by
  have hd : Measurable fun a => M3.traceDriftOn S (s a) (G a) 𝒮 :=
    measurable_mulVec (measM_traceSolve S hs hG)
      (measurable_siteTraces ((hG.mul (measM_upsilonZeroOn S hs hG 𝒮)).mul hG))
  have hu : MeasM fun a => M3.upsilonOn S (s a) (G a) 𝒮 :=
    (measM_upsilonZeroOn S hs hG 𝒮).add
      (MeasM.smul (measurable_tau hs) (measM_orbDiag (measurable_mulVec (measM_const _) hd)))
  exact (hG.mul hu).mul hG

lemma measM_pairDriftOn (hs : Measurable s) (h₁ : MeasM G₁) (h₂ : MeasM G₂) (𝒮 : Finset (Root Λ)) :
    MeasM fun a => M3.pairDriftOn S (s a) (G₁ a) (G₂ a) 𝒮 := by
  unfold M3.pairDriftOn
  exact ((measM_twoRes (measM_resolventDriftOn S hs h₁ 𝒮) h₂).add
    (measM_twoRes h₁ (measM_resolventDriftOn S hs h₂ 𝒮))).add (measM_sum 𝒮 fun b _ => measM_sum _ fun ι _ =>
      measM_twoRes (measM_resolventNoise S hs h₁ ι) (measM_resolventNoise S hs h₂ ι))

end Meas

end QD.Lib.DriftMeas
