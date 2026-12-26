module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.FContState.BStateProg
public import QD.Lib.FContState.CPath

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: integrands cut to the live times

§11.2. Lemma 6.1 and Lemma 6.2 give Itô integrals whose integrands are read on
progressive versions and on the closed live interval `[s_in, σ]`; `QD.M3.IsGroupIncrement` reads the coefficients themselves on
`(s_in, σ]`. The two integrands agree almost surely off the time `s_in`, so the integrals agree (`exists_cut`, from the
uniqueness clause of `ItoIntegralExists`), once the cut integrand is progressive (`progressive_cut`) and square
integrable: a function continuous on `[s_in, σ]` and cut there is integrable (`intervalIntegrable_cut_sq`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.Lib.FContState

variable {E : Type*} [NormedAddCommGroup E]

/-- The cut of a function of time is the indicator of `(s_in, T]` on the reals. -/
lemma cut_eq_indicator (sIn T : ℝ≥0) (f : ℝ≥0 → E) (s : ℝ) :
    (if sIn < s.toNNReal ∧ s.toNNReal ≤ T then f s.toNNReal else 0) =
      (Ioc (sIn : ℝ) T).indicator (fun r : ℝ => f r.toNNReal) s := by
  by_cases hs : s ∈ Ioc (sIn : ℝ) T
  · have h0 : 0 ≤ s := sIn.coe_nonneg.trans hs.1.le
    have h1 : sIn < s.toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s h0]; exact hs.1
    rw [indicator_of_mem hs]
    exact ite_eq_left_iff.2 fun h => absurd ⟨h1, Real.toNNReal_le_iff_le_coe.2 hs.2⟩ h
  · rw [indicator_of_notMem hs]
    refine ite_eq_right_iff.2 fun h => absurd ?_ hs
    obtain ⟨h1, h2⟩ := h
    have h0 : 0 < s.toNNReal := lt_of_le_of_lt zero_le h1
    have hs0 : 0 ≤ s := by
      by_contra h
      exact h0.ne' (Real.toNNReal_of_nonpos (le_of_lt (not_le.1 h)))
    refine ⟨?_, Real.toNNReal_le_iff_le_coe.1 h2⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0] at h1
    exact h1

/-- **A function continuous on `[s_in, T]`, cut to `(s_in, T]`, is square integrable** on every interval. -/
lemma intervalIntegrable_cut_sq {sIn T : ℝ≥0} {f : ℝ≥0 → E} (hf : ContinuousOn f (Icc sIn T)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ‖if sIn < s.toNNReal ∧ s.toNNReal ≤ T then f s.toNNReal else 0‖ ^ 2) volume a b := by
  have hc : ContinuousOn (fun r : ℝ => ‖f r.toNNReal‖ ^ 2) (Icc (sIn : ℝ) T) :=
    (hf.comp continuous_real_toNNReal.continuousOn mapsTo_toNNReal).norm.pow 2
  have hi : Integrable ((Ioc (sIn : ℝ) T).indicator fun r : ℝ => ‖f r.toNNReal‖ ^ 2) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  refine (hi.intervalIntegrable (a := a) (b := b)).congr fun s _ => ?_
  rw [cut_eq_indicator sIn T f s]
  by_cases hs : s ∈ Ioc (sIn : ℝ) T
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero]
    simp

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **Change of the integrand off one time.** An Itô integral of `B` agrees almost surely with one of every progressive,
square-integrable `B'` which almost surely equals `B` at all times other than `s_in`. -/
lemma exists_cut (hIE : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B B' : κ → ℝ≥0 → Ω → F} {I : ℝ≥0 → Ω → F} (sIn : ℝ≥0)
    (hI : IsItoIntegral P ℱ W B I) (hp : ∀ i, IsStronglyProgressive ℱ (B' i))
    (hsq : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B' i s.toNNReal ω‖ ^ 2) volume 0 t)
    (heq : ∀ᵐ ω ∂P, ∀ i (s : ℝ≥0), s ≠ sIn → B i s ω = B' i s ω) :
    ∃ I' : ℝ≥0 → Ω → F, IsItoIntegral P ℱ W B' I' ∧ ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω := by
  obtain ⟨I', hI'⟩ := (hIE Ω mΩ P ℱ κ W hW F).1 B' hp hsq
  refine ⟨I', hI', (hIE Ω mΩ P ℱ κ W hW F).2.2.1 B B' I I' ?_ hI hI'⟩
  filter_upwards [heq] with ω hω i
  have hnull : ∀ᵐ s : ℝ ∂volume, s ≠ (sIn : ℝ) := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hnull] with s hs hs0
  refine hω i _ fun h => hs ?_
  rw [← h, Real.coe_toNNReal s hs0]

end QD.Lib.FContState
