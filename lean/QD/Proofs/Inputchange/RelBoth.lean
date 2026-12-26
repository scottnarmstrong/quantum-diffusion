module

public import QD.Proofs.Inputchange.Setup
public import QD.Statements.M1.FormsCompareClaim
public import QD.Lib.DistChain
public import QD.Lib.RealTransform

/-!
# Proposition 12.3: the relative error in both directions

"At a real parameter (11.4) gives a relative change of the reference form bounded by `C‖δT‖`. Comparing first to the
initial form shows that the new relative error stays small. Applying (5.48) in both orders bounds its absolute change."
Both are `FormsCompareClaim` (`rel_both`): with `‖T - 1‖, ‖T' - 1‖ ≤ 1/4`, `relError(T, X) ≤ ε ≤ 1`, `‖T - T'‖ ≤ d`,
`‖[𝒞]‖_τ ≤ r` and `C(2d + r) ≤ 1`, each relative error exceeds the other by at most `C(3d + r)`, and the new one is at most
`ε + C(2d + r)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `(1 + a)x ≤ x + a e` for `x ≤ e`, in `ℝ≥0∞`. -/
lemma one_add_mul_le {a e : ℝ} (ha : 0 ≤ a) {x : ENNReal} (hx : x ≤ ENNReal.ofReal e) :
    ENNReal.ofReal (1 + a) * x ≤ x + ENNReal.ofReal (a * e) := by
  rw [ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one, add_mul, one_mul]
  refine add_le_add le_rfl ((mul_le_mul_right hx _).trans ?_)
  rw [← ENNReal.ofReal_mul ha]

/-- One application of `FormsCompareClaim`, with the sizes made explicit. -/
lemma rel_one {C : ℝ} (hC : 0 < C) {r1 r2 R : ENNReal} {e' d' r' : ℝ} (hd0 : 0 ≤ d') (hr0 : 0 ≤ r') (he0 : 0 ≤ e')
    (h : r2 ≤ ENNReal.ofReal (1 + C * d') * r1 + ENNReal.ofReal C * R + ENNReal.ofReal (C * d'))
    (h1 : r1 ≤ ENNReal.ofReal e') (hR : R ≤ ENNReal.ofReal r') :
    r2 ≤ r1 + ENNReal.ofReal (C * d' * e' + C * r' + C * d') := by
  have hCd : 0 ≤ C * d' := by positivity
  refine h.trans ?_
  have k := one_add_mul_le hCd h1
  have k2 : ENNReal.ofReal C * R ≤ ENNReal.ofReal (C * r') := by
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hR _
  calc ENNReal.ofReal (1 + C * d') * r1 + ENNReal.ofReal C * R + ENNReal.ofReal (C * d') ≤
      r1 + ENNReal.ofReal (C * d' * e') + ENNReal.ofReal (C * r') + ENNReal.ofReal (C * d') := by gcongr
    _ ≤ r1 + ENNReal.ofReal (C * d' * e' + C * r' + C * d') := by
      rw [add_assoc r1, add_assoc r1]
      refine add_le_add le_rfl ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The relative error in both directions** (`FormsCompareClaim` twice). -/
theorem rel_both (hF : QD.FormsCompareClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ {τ : ℝ}, 0 < τ →
      ∀ {T T' X X' : Matrix Λ Λ ℂ}, (∀ x y, (T x y).im = 0) → (∀ x y, (T' x y).im = 0) →
      ‖T - 1‖ ≤ 1 / 4 → ‖T' - 1‖ ≤ 1 / 4 →
      IsUnit (1 + (τ : ℂ) • (X * (1 - cplx (walkMatrix c Λ)))) →
      IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx (walkMatrix c Λ)))) →
      ∀ {ε d r : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 ≤ d → 0 ≤ r → relError (walkMatrix c Λ) τ T X ≤ ENNReal.ofReal ε →
      ‖T - T'‖ ≤ d →
      relNorm (energyForm (walkMatrix c Λ) τ 0)
          (comparisonC T (transfer (walkMatrix c Λ) τ X) - comparisonC T' (transfer (walkMatrix c Λ) τ X')) ≤
        ENNReal.ofReal r → C * (2 * d + r) ≤ 1 →
      relError (walkMatrix c Λ) τ T' X' ≤ ENNReal.ofReal (ε + C * (2 * d + r)) ∧
      relError (walkMatrix c Λ) τ T' X' ≤ relError (walkMatrix c Λ) τ T X + ENNReal.ofReal (C * (3 * d + r)) ∧
      relError (walkMatrix c Λ) τ T X ≤ relError (walkMatrix c Λ) τ T' X' + ENNReal.ofReal (C * (3 * d + r)) := by
  obtain ⟨C, hC, h⟩ := hF cstar hc0 hc
  refine ⟨C, hC, fun Λ hΛ c hcs hdeg τ hτ T T' X X' hT hT' h1 h1' hu hu' ε d r hε hε1 hd hr hrel hTT hrr hsm => ?_⟩
  have hmo : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  obtain ⟨-, -, -, k⟩ := h Λ hΛ c hcs hdeg τ hτ T T' hT hT' h1 h1'
  obtain ⟨-, -, -, k'⟩ := h Λ hΛ c hcs hdeg τ hτ T' T hT' hT h1' h1
  have k1 := k X X' hu hu'
  have k2 := k' X' X hu' hu
  rw [hmo] at k1 k2
  rw [← hmo, QD.Lib.matOpNorm_sub_rev, hmo] at k2
  rw [QD.Lib.relNorm_sub_comm] at k2
  have hd0 : 0 ≤ ‖T - T'‖ := norm_nonneg _
  -- the new error is finite
  have f1 := rel_one hC hd0 hr hε k1 hrel hrr
  have hb : C * ‖T - T'‖ * ε + C * r + C * ‖T - T'‖ ≤ C * (2 * d + r) := by
    have a1 : C * ‖T - T'‖ * ε ≤ C * d * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hTT hC.le) hε1 hε (by positivity)
    have a2 : C * ‖T - T'‖ ≤ C * d := mul_le_mul_of_nonneg_left hTT hC.le
    nlinarith
  have new : relError (walkMatrix c Λ) τ T' X' ≤ ENNReal.ofReal (ε + C * (2 * d + r)) :=
    f1.trans ((add_le_add hrel (ENNReal.ofReal_le_ofReal hb)).trans (ENNReal.ofReal_add hε (by positivity)).symm.le)
  refine ⟨new, f1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)), ?_⟩
  · nlinarith
  · have f2 := rel_one hC hd0 hr (by positivity) k2 new hrr
    refine f2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hε' : ε + C * (2 * d + r) ≤ 2 := by linarith
    have a1 : C * ‖T - T'‖ * (ε + C * (2 * d + r)) ≤ C * d * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTT hC.le) hε' (by positivity) (by positivity)
    have a2 : C * ‖T - T'‖ ≤ C * d := mul_le_mul_of_nonneg_left hTT hC.le
    nlinarith

end QD.Inputchange
