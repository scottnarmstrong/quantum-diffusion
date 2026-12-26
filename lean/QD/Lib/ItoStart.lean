module

public import QD.Statements.Background.ItoIntegralExists

/-!
# An Itô integral vanishes up to the time from which its integrand lives

If the integrand of an Itô integral `I` vanishes before a deterministic time `s_in`, then `I_{s_in} = 0` almost surely
(`ae_eq_zero_at_start`). From `ItoIntegralExists`: the integral stopped at `s_in` is an Itô integral of the integrand cut to
`[0, s_in]` (clause 5), which agrees with the zero integrand at almost every time; the zero process is an Itô integral of the zero
integrand (clause 4 with both coefficients zero), and Itô integrals of integrands equal at almost every time agree (clause 3).
This is what turns a decomposition `Y_t = Y_{s_in} + (N_t - N_{s_in}) + ∫_{s_in}^t D` (as in (6.9)) into one with the
Itô integral `N` itself.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.ItoStart

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Itô integral is zero at the start of its integrand.** -/
theorem ae_eq_zero_at_start (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (hI : IsItoIntegral P ℱ W B I) {sIn : ℝ≥0} (hB : ∀ i t ω, t < sIn → B i t ω = 0) :
    ∀ᵐ ω ∂P, I sIn ω = 0 := by
  obtain ⟨-, -, hcongr, hlin, hstop⟩ := hEx Ω mΩ P ℱ κ W hW E
  obtain ⟨J, hJ, hJeq⟩ := hstop B I (fun _ => (sIn : WithTop ℝ≥0)) (isStoppingTime_const ℱ _) hI
  have h0 := hlin B B I I 0 0 hI hI
  have hz := hcongr _ _ _ _ (ae_of_all _ fun ω i => by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (sIn : ℝ))] with s hs h0s
    have hne : s.toNNReal ≠ sIn := fun h => hs (by rw [← h, Real.coe_toNNReal s h0s]; rfl)
    by_cases hle : (s.toNNReal : WithTop ℝ≥0) ≤ (sIn : WithTop ℝ≥0)
    · rw [Set.indicator_of_mem (s := {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (sIn : WithTop ℝ≥0)}) hle,
        hB i _ ω (lt_of_le_of_ne (WithTop.coe_le_coe.1 hle) hne)]
      simp
    · rw [Set.indicator_of_notMem (s := {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (sIn : WithTop ℝ≥0)}) hle]
      simp) h0 hJ
  filter_upwards [hz, hJeq] with ω h1 h2
  have h := h2 sIn
  rw [← h1 sIn] at h
  simp only [zero_smul, add_zero] at h
  rw [stoppedProcess, min_self] at h
  exact h.symm

end QD.Lib.ItoStart
