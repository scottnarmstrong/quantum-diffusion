module

public import QD.Statements.M2.M2Maximal
public import QD.Statements.Background.ItoIntegralExists

/-!
# Lemma 7.13: the martingale part

"The matrix maximal inequality used in the proof of Proposition 7.1 now gives
(7.51)". The Itô integral of an integrand vanishing up to `s` vanishes at `s` almost surely (`ae_eq_zero_of_vanish`,
clauses (2), (4), (5) of `ItoIntegralExists`), and Lemma 6.6 with `u = √(2 w v₀)` gives the tail
`2|Λ| e^{-w} P(A)` (`maximal_tail`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M3Cutoff

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The Itô integral starts from zero**: if the integrand vanishes up to `s`, the integral vanishes at `s` almost surely. -/
theorem ae_eq_zero_of_vanish (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (hI : IsItoIntegral P ℱ W B I) {s : ℝ≥0} (hB : ∀ i (t : ℝ≥0) ω, t ≤ s → B i t ω = 0) : ∀ᵐ ω ∂P, I s ω = 0 := by
  obtain ⟨-, huniq, -, hlin, hstop⟩ := hEx Ω mΩ P ℱ κ W hW E
  obtain ⟨J, hJ, hJeq⟩ := hstop B I (fun _ => (s : WithTop ℝ≥0)) (isStoppingTime_const ℱ s) hI
  have e : (fun i (t : ℝ≥0) ω => {ω' : Ω | (t : WithTop ℝ≥0) ≤ s}.indicator (B i t) ω) = fun _ _ _ => 0 := by
    funext i t ω
    by_cases h : (t : WithTop ℝ≥0) ≤ s
    · rw [Set.indicator_of_mem (s := {ω' : Ω | (t : WithTop ℝ≥0) ≤ s}) h, hB i t ω (WithTop.coe_le_coe.1 h)]
    · exact Set.indicator_of_notMem (s := {ω' : Ω | (t : WithTop ℝ≥0) ≤ s}) h _
  rw [e] at hJ
  have h0 := hlin B B I I 0 0 hI hI
  simp only [zero_smul, add_zero] at h0
  filter_upwards [huniq _ J _ hJ h0, hJeq] with ω h1 h2
  have h3 := h2 s
  rw [h1 s, stoppedProcess, min_self] at h3
  exact h3.symm

/-- **The maximal inequality at the level `u = √(2 w v₀)`**: probability at most `2|Λ| e^{-w} P(A)`. -/
theorem maximal_tail (hmax : QD.M2Maximal.Stmt) (hW : IsBrownianFamily P ℱ W) {Λ : Finset (Fin 3 → ℤ)}
    {B : κ → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hI : IsItoIntegral P ℱ W B I) {s₀ s₁ : ℝ≥0}
    (hs : s₀ ≤ s₁) {b : ℝ≥0 → Ω → ℝ} {v₀ : Ω → ℝ} (hbm : ∀ s, Measurable[ℱ s₀] (b s)) (hvm : Measurable[ℱ s₀] v₀)
    (hv0 : ∀ ω, 0 < v₀ ω)
    (hcond : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => b s.toNNReal ω) volume s₀ s₁ ∧
      timeIntegral (fun s => b s ω) s₀ s₁ ≤ v₀ ω ∧
      ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => B i s ω) ≤ b s ω)
    {w : ℝ} (hw : 0 < w) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ENNReal.ofReal (√(2 * w * v₀ ω)) ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖I s ω - I s₀ ω‖ₑ}) ≤
      ENNReal.ofReal (2 * Λ.card * Real.exp (-w)) * P A := by
  have h := hmax Ω mΩ P ℱ κ W hW Λ Λ B I hI s₀ s₁ b v₀ hs hbm hvm hv0 hcond (fun ω => √(2 * w * v₀ ω))
    ((measurable_const.mul hvm).sqrt) (fun ω => Real.sqrt_pos.2 (by have := hv0 ω; positivity)) A hA
  refine h.trans (le_of_eq ?_)
  rw [← setLIntegral_const]
  refine lintegral_congr fun ω => ?_
  have hv := hv0 ω
  rw [Real.sq_sqrt (by positivity), Fintype.card_coe]
  congr 1
  field_simp
  ring

end QD.M3Cutoff
