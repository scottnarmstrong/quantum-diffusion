module

public import QD.Lib.BlockRunTimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Library: integrals over the near interval (§10.5, proof of Lemma 10.9)

`M6NearClaim` bounds `∫_N (h/f + h^{3/2}/√f)` over the near times `N` of `[0, t]`. After the end `T_f ≥ farEnd` of the far
interval every time of `(T_f, t]` is near, so an interval integral over `[T_f, t]` of a function that is nonnegative on `N` is
at most the integral over `N`.
-/

public section

open MeasureTheory

namespace QD.Lib.BlockRun

/-- An interval integral over `[T_f, t]` is at most the integral over the near times. -/
lemma intervalIntegral_le_near {Tf t : ℝ} {g : ℝ → ℝ} {N : Set ℝ} (hTt : Tf ≤ t) (hsub : Set.Ioc Tf t ⊆ N)
    (hN : MeasurableSet N) (hg : IntegrableOn g N) (hg0 : ∀ s ∈ N, 0 ≤ g s) :
    ∫ s in Tf..t, g s ≤ ∫ s in N, g s := by
  rw [intervalIntegral.integral_of_le hTt]
  exact setIntegral_mono_set hg (ae_restrict_of_forall_mem hN hg0) (Filter.Eventually.of_forall hsub)

/-- Integrability on `[T_f, t]` from integrability on the near times. -/
lemma intervalIntegrable_of_near {Tf t : ℝ} {g : ℝ → ℝ} {N : Set ℝ} (hTt : Tf ≤ t) (hsub : Set.Ioc Tf t ⊆ N)
    (hg : IntegrableOn g N) : IntervalIntegrable g volume Tf t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hTt).2 (hg.mono_set hsub)

end QD.Lib.BlockRun
