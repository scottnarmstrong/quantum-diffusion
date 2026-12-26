module

public import QD.Statements.Background.ItoIntegralExists
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Persistence: an Itô integral whose integrand vanishes before a time vanishes at that time

Proposition 8.11 (the integrated form of (6.23), Step 2 for the Schatten test). The integral
`N_F` of the integrated Schatten inequality of Lemma 6.7 (iii) has an integrand switched on at the start `a` of the piece; so
`N_F(a) = 0` almost surely, and the inequality reads with the increment `N_F(t) - N_F(a)`. Proof: the integral stopped at the
constant time `a` is the Itô integral of the integrand cut after `a` (the stopping clause of `ItoIntegralExists`), which
vanishes at almost every time; by the uniqueness clause it is the zero integral (the linear combination with coefficients `0`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace QD.Persist

/-- **An Itô integral whose integrand vanishes before `a` vanishes at `a`.** -/
theorem itoIntegral_eq_zero_at (hEx : QD.ItoIntegralExists.Stmt) {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {β : κ → ℝ≥0 → Ω → E}
    {N : ℝ≥0 → Ω → E} (hN : IsItoIntegral P ℱ W β N) {a : ℝ≥0} (hβ : ∀ i (s : ℝ≥0) ω, s < a → β i s ω = 0) :
    ∀ᵐ ω ∂P, N a ω = 0 := by
  obtain ⟨-, -, hcongr, hlin, hstop⟩ := hEx Ω mΩ P ℱ κ W hW E
  obtain ⟨J, hJ, hJeq⟩ := hstop β N (fun _ => (a : WithTop ℝ≥0)) (isStoppingTime_const ℱ _) hN
  have h0 := hlin β β N N 0 0 hN hN
  have hae : ∀ᵐ s : ℝ ∂volume, s ∉ ({(a : ℝ)} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  have hJ0 := hcongr _ _ _ _ (Filter.Eventually.of_forall fun ω i => ?_) hJ h0
  · filter_upwards [hJ0, hJeq] with ω h1 h2
    have e := h2 a
    rw [h1 a, stoppedProcess_eq_of_le (u := N) (τ := fun _ => (a : WithTop ℝ≥0)) (i := a) (ω := ω) le_rfl] at e
    rw [← e]
    simp
  · filter_upwards [hae] with s hs hs0
    have hne : s.toNNReal ≠ a := by
      intro h
      apply hs
      rw [mem_singleton_iff, ← h, Real.coe_toNNReal _ hs0]
    simp only [zero_smul, add_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (a : WithTop ℝ≥0)} from
        WithTop.coe_le_coe.2 h.le)]
      exact hβ i _ ω h
    · exact indicator_of_notMem (s := {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (a : WithTop ℝ≥0)})
        (fun hm => (not_le.2 h) (WithTop.coe_le_coe.1 hm)) _

end QD.Persist
