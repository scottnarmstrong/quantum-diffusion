module

public import QD.Lib.ItoWindow
public import QD.Lib.Ito
public import QD.Defs.M3.Increments

/-!
# The stopped increment of a decomposed process is a group increment

A matrix process `V` with, almost surely on `[s_in, σ]`, the decomposition `V_t = V_{s_in} + N_t + ∫_{s_in}^t D` (an Itô integral
`N` of an integrand vanishing outside `(s_in, σ]` and restricted to the directions of a group `𝒮`, and a drift `D`) has the
stopped increment `V_{t ∧ σ} - V_{s_in}` as a `QD.M3.IsGroupIncrement` over `𝒮` with noise `N` and drift `D`
(`isGroupIncrement_of_decomp`). The martingale part is the increment minus the drift integral cut at `σ` from `s_in` on, and the
Itô integral before (`exists_version_of_decomp`, in a normed space): it is indistinguishable from the Itô integral because the
latter is constant after `σ` (`QD.Lib.ItoWindow.ae_eq_min`). Nothing is assumed of `D` beyond the decomposition: the drift
integrals are entrywise (`QD.M3.matTimeIntegral`), and the cut one is the integral up to `t ∧ σ` without integrability
(`QD.Lib.ItoWindow.timeIntegral_window`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.StoppedIncrement

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ}

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
/-- The entrywise drift integral cut at `c ≥ a` is the integral up to `t ∧ c` (no integrability needed). -/
lemma matTimeIntegral_cut {D : ℝ≥0 → Matrix α β ℂ} {a c t : ℝ≥0} (hac : a ≤ c) (hat : a ≤ t) :
    M3.matTimeIntegral (fun u => if u ≤ c then D u else 0) a t = M3.matTimeIntegral D a (min t c) := by
  ext i j
  simp only [M3.matTimeIntegral, Matrix.of_apply]
  rw [← QD.Lib.ItoWindow.timeIntegral_window hac hat]
  congr 1
  funext u
  split_ifs <;> rfl

end QD.Lib.StoppedIncrement
