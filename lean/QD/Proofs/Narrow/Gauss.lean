module

public import QD.Defs.M17.Filters
public import QD.Statements.M17.M16Gaussian
public import QD.Lib.HeatFlowBasics

/-!
# Proposition 21.4, Step 2: the heat flow `u_f`

`u_f(s) = (N(0, 2s𝒟) * f)(u)` is bounded by `sup|f|`, equals `1` for `f ≡ 1`, and depends
Lipschitz on `𝒟` (Lemma 21.3), which replaces `𝒟_{M,J}` by `𝒟_M`; dropping `e^{-2r²η|·|}` costs `2r²η|·|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Narrow

open QD.Lib.HeatFlowBasics (abs_heatFlow_le heatFlow_one)

/-- **Lemma 21.3** for the heat flow: `|u_f^{S₁}(s) - u_f^{S₂}(s)| ≤ C‖S₁ - S₂‖`. -/
lemma abs_heatFlow_sub_le (hG : QD.M16Gaussian.Stmt) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ C : ℝ, ∀ S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ, S₁.IsSymm → IsLoewnerBetween lo hi S₁ → S₂.IsSymm →
      IsLoewnerBetween lo hi S₂ → ∀ f : R3 → ℝ, Measurable f → (∀ y, |f y| ≤ 1) → ∀ s : ℝ, 0 ≤ s → ∀ u : R3,
        |heatFlow S₁ f s u - heatFlow S₂ f s u| ≤ C * matOpNorm (S₁ - S₂) := by
  obtain ⟨C, hC⟩ := hG lo hi hlo hlh
  refine ⟨C, fun S₁ S₂ h₁ hl₁ h₂ hl₂ f hf hb s hs u => ?_⟩
  exact (hC S₁ S₂ h₁ hl₁ h₂ hl₂ s hs).1 (fun y => f (u - y)) (hf.comp (measurable_const.sub measurable_id))
    (fun y => hb _)

/-- A function times a continuous non-vanishing real factor: measurability passes to the function. -/
lemma aestronglyMeasurable_of_mul {e : ℝ → ℝ} {F : ℝ → ℂ} (he : Continuous e) (he0 : ∀ s, e s ≠ 0)
    (h : AEStronglyMeasurable (fun s => (e s : ℂ) * F s)) : AEStronglyMeasurable F := by
  have hc : Continuous fun s => ((e s)⁻¹ : ℂ) :=
    (Complex.continuous_ofReal.comp he).inv₀ fun s => Complex.ofReal_ne_zero.2 (he0 s)
  refine (hc.aestronglyMeasurable.mul h).congr (ae_of_all _ fun s => ?_)
  change ((e s : ℂ))⁻¹ * ((e s : ℂ) * F s) = F s
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (he0 s)), one_mul]

/-- `|1 - e^{-x}| ≤ x` for `x ≥ 0`. -/
lemma abs_one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : |1 - Real.exp (-x)| ≤ x := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have h2 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith only [this]
  rw [abs_of_nonneg (by linarith only [h1])]
  linarith only [h2]

end QD.Narrow
