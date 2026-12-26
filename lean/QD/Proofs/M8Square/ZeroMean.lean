module

public import QD.Lib.ItoWindow
public import QD.Statements.Background.ItoIsometry

/-!
# Lemma 13.10, Step 3: the stopped stochastic integrals have zero expectation

proof of Lemma 13.10 ("The stopped stochastic integrals have zero expectation, since the finite volume and positive
imaginary parts give bounded coefficients up to stopping"). For a real Itô integral `I` whose integrand is bounded almost surely
and vanishes after a stopping time `σ`, `I_{t ∧ σ}` is integrable with zero mean (`integral_stopped_eq_zero`), from
`ItoIsometry` and the stopping clause of `ItoIntegralExists` (`QD.Lib.ItoWindow.ae_eq_min`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- A bounded integrand is square integrable on `[0, T]`. -/
lemma lintegral_sq_lt_top [IsFiniteMeasure P] {B : κ → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : ∀ᵐ ω ∂P, ∀ i t, |B i t ω| ≤ K)
    (T : ℝ≥0) : ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (B i s.toNNReal ω ^ 2)) ∂P < ⊤ := by
  have hle : ∀ᵐ ω ∂P, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (B i s.toNNReal ω ^ 2)) ≤
      ((Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (K ^ 2)) * ENNReal.ofReal T := by
    filter_upwards [hK] with ω hω
    calc _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) T, ((Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (K ^ 2)) := by
          refine lintegral_mono fun s => ?_
          calc ∑ i, ENNReal.ofReal (B i s.toNNReal ω ^ 2) ≤ ∑ _i : κ, ENNReal.ofReal (K ^ 2) :=
                Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hω i _) 2)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top) (measure_lt_top P _)

/-- **Zero mean of a stopped Itô integral** with an integrand bounded almost surely and vanishing after the stop. -/
theorem integral_stopped_eq_zero [IsFiniteMeasure P] (hEx : QD.ItoIntegralExists.Stmt) (hIso : QD.ItoIsometry.Stmt)
    (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral P ℱ W B I)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)) (hB0 : ∀ i (t : ℝ≥0) ω, σ ω < t → B i t ω = 0)
    {K : ℝ} (hK : ∀ᵐ ω ∂P, ∀ i t, |B i t ω| ≤ K) (t : ℝ≥0) :
    Integrable (fun ω => I (min t (σ ω)) ω) P ∧ ∫ ω, I (min t (σ ω)) ω ∂P = 0 := by
  have hreal : IsItoIntegralReal P ℱ W B I := hI LinearMap.id
  obtain ⟨-, h0, h2, -⟩ := hIso Ω mΩ P ℱ κ W hW B I hreal t (lintegral_sq_lt_top hK t)
  have hmeas : AEStronglyMeasurable (I t) P := ((hreal.2.2.1 t).mono (ℱ.le t)).aestronglyMeasurable
  have hsq : Integrable (fun ω => I t ω ^ 2) P :=
    ⟨hmeas.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2
      (h2.trans_lt (lintegral_sq_lt_top hK t))⟩
  have hint : Integrable (I t) P := ((memLp_two_iff_integrable_sq hmeas).2 hsq).integrable one_le_two
  have heq : (fun ω => I (min t (σ ω)) ω) =ᵐ[P] I t := by
    filter_upwards [QD.Lib.ItoWindow.ae_eq_min hEx hW hI hσ hB0] with ω hω
    exact (hω t).symm
  exact ⟨hint.congr heq.symm, (integral_congr_ae heq).trans h0⟩

end QD.M8Square
