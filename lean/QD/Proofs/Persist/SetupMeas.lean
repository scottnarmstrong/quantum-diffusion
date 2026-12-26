module

public import QD.Proofs.Persist.Setup
public import QD.Lib.BranchMeasurable
public import QD.Lib.BranchRegularity.Closed

/-!
# Persistence: the data known at `s_in`

Proposition 8.11, Definition 8.1 (the setting: `H₀` is known at `s_in` and `g₀` is the trace field of `H₀` on the
branch). The trace field `g₀` is `ℱ_{s_in}`-measurable (`QD.Lib.BranchMeasurable.measurable_branch`), hence so are the weights
`S Im g₀`, the initial resolvent `G₀` (`QD.Lib.BranchMeasurable.measurable_shiftedResolvent`) and `U(ψ)`: these are the
measurability hypotheses of `QD.Persist.Setup.fourth_good`, `column_good` and `schatten_max_window`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

lemma Setup.measurable_g₀ (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre) : Measurable[ℱ sIn] g₀ :=
  QD.Lib.BranchMeasurable.measurable_branch hS.hstab hS.hc0 hS.hc1 hS.hbox hS.hc hS.hdeg (by have := hS.hM; omega)
    hS.hs₀ hS.hH₀m hS.hH₀ hS.hg₀

lemma Setup.measurable_weightField (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd
      further T qmax P ℱ W H₀ g₀ H' Hpre g gpre) :
    Measurable[ℱ sIn] fun ω => M4.weightField (walkMatrix c Λ) (g₀ ω) := by
  have hc : Continuous fun v : Λ → ℂ => M4.weightField (walkMatrix c Λ) v := by
    unfold M4.weightField
    exact (Matrix.mulVecLin (walkMatrix c Λ)).continuous_of_finiteDimensional.comp
      (continuous_pi fun x => Complex.continuous_im.comp (continuous_apply x))
  exact hc.measurable.comp hS.measurable_g₀

lemma Setup.measurable_G₀ (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre) :
    Measurable[ℱ sIn] fun ω => shiftedResolvent (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω) :=
  QD.Lib.BranchMeasurable.measurable_shiftedResolvent hS.hH₀m hS.measurable_g₀

lemma Setup.measurable_testU (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) (x₀ : Λ) (ψ : Fin M → ℂ) :
    Measurable[ℱ sIn] fun ω => M4.testU (shiftedResolvent (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω)) x₀ ψ :=
  (QD.Lib.BranchRegularity.continuous_testU x₀ ψ).measurable.comp hS.measurable_G₀

end QD.Persist
