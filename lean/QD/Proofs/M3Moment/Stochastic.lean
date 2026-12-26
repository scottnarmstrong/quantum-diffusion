module

public import QD.Proofs.M3Moment.ProductRule
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.ItoTools
public import QD.Lib.MomentDuhamel

/-!
# The martingale part of `f Y^{[200eᵢ]}` is that of the damped moment

If `M_X = ∫ β_X dW` vanishes at `s_in` and `M_Y = ∫ β_Y dW` with `β_Y = f · β_X^{[200eᵢ]}` vanishing up to `s_in`, then Itô's
product rule (`QD.M3Moment.exists_itoIntegral_scale`), uniqueness of the Itô integral and its commutation with stopping
(`QD.ItoIntegralExists.Stmt`) give, almost surely, `M_Y(s_in) = 0` and
`f(t) M_X(t)^{[200eᵢ]} = M_Y(t) + ∫_{s_in}^t f' M_X^{[200eᵢ]}` for `t ≥ s_in` (proof of Lemma 7.12).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace QD.M3Moment

open QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The stochastic part of the proof of Lemma 7.12.** -/
lemma stochastic_part (hIto : QD.ItoFormula.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) (sIn : ℝ≥0) {βX βY : κ → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {MX MY : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hX : IsItoIntegral P ℱ W βX MX) (hY : IsItoIntegral P ℱ W βY MY)
    (hX0 : ∀ ω, MX sIn ω = 0) (hβ : ∀ j s ω, βY j s ω = f s • dsp i 200 (βX j s ω))
    (hβ0 : ∀ j s ω, s ≤ sIn → βY j s ω = 0) :
    ∀ᵐ ω ∂P, Continuous (fun t => MX t ω) ∧ Continuous (fun t => MY t ω) ∧ MY sIn ω = 0 ∧
      ∀ t : ℝ≥0, sIn ≤ t → ∀ p q, f t • (dw i p q * MX t ω p q) =
        MY t ω p q + ∫ s in (sIn : ℝ)..(t : ℝ), deriv f s • (dw i p q * MX s.toNNReal ω p q) := by
  let E := Λ → Λ → ℂ
  obtain ⟨-, huniq, -, -, hstop⟩ := hIE Ω mΩ P ℱ κ W hW E
  have hN := QD.Lib.Ito.isItoIntegral_linearMap hX (dspL i)
  obtain ⟨C, hC, hCae⟩ := exists_itoIntegral_scale (V := E) hIto hW hf
    (β := fun j t ω => (dspL i (βX j t ω) : E)) (N := fun t ω => (dspL i (MX t ω) : E)) hN
  have hC' : IsItoIntegral P ℱ W (fun j s ω => (βY j s ω : E)) C := by
    intro ℓ
    have h := hC ℓ
    simp only [hβ]
    exact h
  have hCY := huniq (fun j s ω => (βY j s ω : E)) C (fun t ω => (MY t ω : E)) hC' hY
  -- the damped martingale vanishes at `s_in`
  obtain ⟨V, hV⟩ := QD.Lib.ItoTools.exists_version hW
  have hZ : IsItoIntegral P ℱ W (fun _ _ _ => (0 : E)) (fun _ _ => (0 : E)) := by
    have := QD.Lib.ItoTools.isItoIntegral_const hW hV (fun _ => (0 : E))
    simpa using this
  obtain ⟨J, hJ, hJeq⟩ := hstop (fun j s ω => (βY j s ω : E)) (fun t ω => (MY t ω : E))
    (fun _ => ((sIn : ℝ≥0) : WithTop ℝ≥0)) (isStoppingTime_const ℱ sIn) hY
  have hJpt : ∀ j (t : ℝ≥0) ω, {ω' : Ω | (t : WithTop ℝ≥0) ≤ ((sIn : ℝ≥0) : WithTop ℝ≥0)}.indicator
      (fun ω => (βY j t ω : E)) ω = 0 := by
    intro j t ω
    by_cases ht : t ≤ sIn
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ite_true]
      exact hβ0 j t ω ht
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ite_false]
  have hJ' : IsItoIntegral P ℱ W (fun _ _ _ => (0 : E)) J := by
    intro ℓ
    have h := hJ ℓ
    convert h using 3 with j t ω
    funext ω
    exact congrArg ℓ (hJpt j t ω).symm
  have hJ0 := huniq _ J _ hJ' hZ
  have hcX := QD.Lib.Ito.ae_continuous_of_isItoIntegral (E := E) hX
  have hcY := QD.Lib.Ito.ae_continuous_of_isItoIntegral (E := E) hY
  filter_upwards [hCY, hJ0, hJeq, hcX, hcY, hCae] with ω hCYω hJ0ω hJeqω hcXω hcYω hCaeω
  have hY0 : MY sIn ω = 0 := by
    have h1 := hJeqω sIn
    rw [hJ0ω sIn] at h1
    simp only [stoppedProcess, min_self] at h1
    exact h1.symm
  refine ⟨hcXω, hcYω, hY0, fun t ht p q => ?_⟩
  obtain ⟨hNc, hNeq⟩ := hCaeω
  have hg : Continuous fun v : ℝ => deriv f (v.toNNReal : ℝ) • (dspL i (MX v.toNNReal ω) : E) :=
    ((hf.continuous_deriv one_le_two).comp (NNReal.continuous_coe.comp continuous_real_toNNReal)).smul
      (hNc.comp continuous_real_toNNReal)
  -- entries of the product rule at `t` and at `s_in`
  have hgpq : Continuous fun v : ℝ => deriv f (v.toNNReal : ℝ) • (dw i p q * MX v.toNNReal ω p q) :=
    ((continuous_apply q).comp ((continuous_apply p).comp hg))
  have hTI : ∀ a b : ℝ≥0, timeIntegral (E := E) (fun s => deriv f s • (dspL i (MX s ω) : E)) a b p q =
      ∫ v in (a : ℝ)..(b : ℝ), deriv f (v.toNNReal : ℝ) • (dw i p q * MX v.toNNReal ω p q) := fun a b =>
    pi_integral_apply (hg.intervalIntegrable _ _) p q
  have h1 := congrFun (congrFun (hNeq t) p) q
  have h2 := congrFun (congrFun (hNeq sIn) p) q
  change f t • (dw i p q * MX t ω p q) = f 0 • (dw i p q * MX 0 ω p q) + C t ω p q +
    timeIntegral (E := E) (fun s => deriv f s • (dspL i (MX s ω) : E)) 0 t p q at h1
  change f sIn • (dw i p q * MX sIn ω p q) = f 0 • (dw i p q * MX 0 ω p q) + C sIn ω p q +
    timeIntegral (E := E) (fun s => deriv f s • (dspL i (MX s ω) : E)) 0 sIn p q at h2
  rw [hTI] at h1 h2
  rw [hX0 ω, hCYω sIn, hY0] at h2
  rw [hCYω t] at h1
  have hsub := intervalIntegral.integral_interval_sub_left (hgpq.intervalIntegrable (μ := volume) ((0 : ℝ≥0) : ℝ) t)
    (hgpq.intervalIntegrable ((0 : ℝ≥0) : ℝ) sIn)
  have hcongr : (∫ v in (sIn : ℝ)..(t : ℝ), deriv f (v.toNNReal : ℝ) • (dw i p q * MX v.toNNReal ω p q)) =
      ∫ s in (sIn : ℝ)..(t : ℝ), deriv f s • (dw i p q * MX s.toNNReal ω p q) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv0 : 0 ≤ v := le_trans sIn.coe_nonneg (by rw [uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hv; exact hv.1)
    simp only [Real.coe_toNNReal _ hv0]
  rw [← hcongr, ← hsub, h1]
  simp only [Matrix.zero_apply, mul_zero, smul_zero, add_zero] at h2
  linear_combination -h2

end QD.M3Moment
