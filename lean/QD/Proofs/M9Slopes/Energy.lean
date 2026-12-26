module

public import QD.Defs.M1.Transforms
public import QD.Lib.NeumannBands

/-!
# The energy of the minimizer (§14.10)

With `⟨f, 𝒰f⟩ = 1` and `w` the minimizer of (5.46): `‖f - w‖² ≤ 2` and `‖∇w‖² ≤ τ/c_*`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Slopes

open QD.Lib.AltSlopes

variable {Λ : Finset (Fin 3 → ℤ)}

lemma energy_bounds {c : Cond} {cstar τ : ℝ} (hcs : 0 < cstar) (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hτ : 0 < τ) {Pm : Matrix Λ Λ ℝ}
    (hPlow : (Pm - (1 / 2 : ℝ) • 1).PosSemidef) (f : Λ → ℝ)
    (hf : ((fun x => (f x : ℂ)) ⬝ᵥ
      (generalMinForm (walkMatrix c Λ) τ (cplx Pm) *ᵥ fun x => (f x : ℂ))).re = 1) :
    gradSq (generalMinimizer (walkMatrix c Λ) τ Pm f) ≤ τ / cstar ∧
      (f - generalMinimizer (walkMatrix c Λ) τ Pm f) ⬝ᵥ (f - generalMinimizer (walkMatrix c Λ) τ Pm f) ≤ 2 := by
  set S := walkMatrix c Λ with hS
  set w := generalMinimizer S τ Pm f with hw
  have hSt : Sᵀ = S := by
    ext x y
    exact Lib.Walk.walkMatrix_symm y x
  have hform : ∀ v : Λ → ℝ, cstar * gradSq v ≤ v ⬝ᵥ ((1 - S) *ᵥ v) := fun v => walk_form_ge hcs hc hdeg v
  have hform0 : ∀ v : Λ → ℝ, 0 ≤ v ⬝ᵥ ((1 - S) *ᵥ v) := fun v =>
    (mul_nonneg hcs.le (gradSq_nonneg v)).trans (hform v)
  have hlow : ∀ v : Λ → ℝ, (1 / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Pm *ᵥ v) := fun v => by
    have := hPlow.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at this
    linarith
  have hsq : ∀ v : Λ → ℝ, 0 ≤ v ⬝ᵥ v := fun v => Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)
  have hPd : Pm.PosDef := by
    have h1 : ((1 / 2 : ℝ) • (1 : Matrix Λ Λ ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have := Matrix.PosDef.posSemidef_add hPlow h1
    rwa [sub_add_cancel] at this
  have h1S : (1 - S).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_one, hSt]
    · rw [star_trivial]
      exact hform0 v
  set B := 1 - S + τ • Pm with hB
  have hBd : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.PosDef.posSemidef_add h1S (hPd.smul hτ)).isUnit
  have hwB : w = τ • (B⁻¹ *ᵥ (Pm *ᵥ f)) := rfl
  have hBw : B *ᵥ w = τ • (Pm *ᵥ f) := by
    rw [hwB, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mulVec]
  have hSw : (1 - S) *ᵥ w = τ • (Pm *ᵥ (f - w)) := by
    rw [Matrix.mulVec_sub, smul_sub, ← hBw, hB, Matrix.add_mulVec, Matrix.smul_mulVec, add_sub_cancel_right]
  have hU : generalMinForm S τ (cplx Pm) = cplx (Pm - τ • (Pm * B⁻¹ * Pm)) := by
    rw [generalMinForm, Lib.Cplx.cplx_sub, Lib.Cplx.cplx_smul, Lib.Cplx.cplx_mul, Lib.Cplx.cplx_mul,
      ← Lib.Cplx.cplx_inv, hB, Lib.Cplx.cplx_add, Lib.Cplx.cplx_sub, Lib.Cplx.cplx_one, Lib.Cplx.cplx_smul]
  have hUf : (Pm - τ • (Pm * B⁻¹ * Pm)) *ᵥ f = Pm *ᵥ (f - w) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hwB, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec f,
      Matrix.mulVec_mulVec f, Matrix.mul_assoc]
  rw [hU, Lib.Cplx.cplx_form, Complex.ofReal_re, hUf] at hf
  have hsplit : (f - w) ⬝ᵥ (Pm *ᵥ (f - w)) + τ⁻¹ * (w ⬝ᵥ ((1 - S) *ᵥ w)) = 1 := by
    rw [hSw, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hτ.ne', ← add_dotProduct, sub_add_cancel]
    exact hf
  have h0 : 0 ≤ (f - w) ⬝ᵥ (Pm *ᵥ (f - w)) :=
    (mul_nonneg (by norm_num) (hsq _)).trans (hlow _)
  have h2 : 0 ≤ τ⁻¹ * (w ⬝ᵥ ((1 - S) *ᵥ w)) := mul_nonneg (inv_nonneg.2 hτ.le) (hform0 w)
  constructor
  · have h3 : τ⁻¹ * (w ⬝ᵥ ((1 - S) *ᵥ w)) ≤ 1 := by linarith
    rw [inv_mul_le_iff₀ hτ, mul_one] at h3
    rw [le_div_iff₀' hcs]
    exact (hform w).trans h3
  · have := hlow (f - w)
    linarith

/-- The gradient, Laplacian and norm bounds of the two bands of `w`. -/
lemma band_facts {Λ : Finset (Fin 3 → ℤ)} {A q g : ℝ} (hA : 0 < A) (hq : 0 < q) (w : Λ → ℝ) (hG : gradSq w ≤ g) :
    gradSq (bandLow A q w) ≤ g ∧ gradSq (bandLow A q w + bandHigh A q w) ≤ 4 * g ∧
      (neumannLaplacian Λ *ᵥ bandLow A q w) ⬝ᵥ (neumannLaplacian Λ *ᵥ bandLow A q w) ≤ (A ^ 2 * q ^ 2)⁻¹ * g ∧
      ∑ x, bandHigh A q w x ^ 2 ≤ A ^ 2 / q ^ 2 * g := by
  have hG1 : gradSq (bandLow A q w) ≤ g := (gradSq_band_le w _).trans hG
  have hG2 : gradSq (bandHigh A q w) ≤ g := (gradSq_band_le w _).trans hG
  have hAq : 0 ≤ (A * q) ^ (-2 : ℝ) := Real.rpow_nonneg (mul_nonneg hA.le hq.le) _
  refine ⟨hG1, ?_, ?_, ?_⟩
  · have := gradSq_add_le (bandLow A q w) (bandHigh A q w)
    linarith
  · have e : (A * q) ^ (-2 : ℝ) = (A ^ 2 * q ^ 2)⁻¹ := by
      rw [Real.rpow_neg (mul_nonneg hA.le hq.le), Real.rpow_two, mul_pow]
    have h := lap_band_low_le w (c := (A * q) ^ (-2 : ℝ)) hAq
    refine (h.trans (mul_le_mul_of_nonneg_left hG hAq)).trans_eq ?_
    rw [e]
  · have h := (norm_band_high_le w ((q / A) ^ 2)).trans hG
    have e : ∑ x, bandHigh A q w x ^ 2 = bandHigh A q w ⬝ᵥ bandHigh A q w := Finset.sum_congr rfl fun x _ => sq _
    change (q / A) ^ 2 * (bandHigh A q w ⬝ᵥ bandHigh A q w) ≤ g at h
    rw [← e] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ A ^ 2 / q ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) h'
    field_simp

end QD.M9Slopes
