module

public import QD.Lib.ClauseSetOpen

/-!
# Proposition 10.3: the relative norm of a form with a kernel vector (for the continuity argument at `η = 0`)

At a real energy the forms of the distance and of the relative error are singular: they and the compared matrices
annihilate the constant vector on both sides. Adding the projection `e eᴴ` to the form does not change the relative norm,
and makes the form positive definite; so the relative norm is upper semicontinuous along continuous data with this
structure (`QD.Lib.ClauseSetOpen.upperSemicontinuous_relNorm`). With `e = 0` this is the positive definite case.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QD.Initial

variable {n : Type*} [Fintype n]

/-- The component of `f` orthogonal to `e`. -/
noncomputable def perpPart (e f : n → ℂ) : n → ℂ :=
  f - ((star e ⬝ᵥ f) / (star e ⬝ᵥ e)) • e

lemma dot_perpPart (e f : n → ℂ) : star e ⬝ᵥ perpPart e f = 0 := by
  unfold perpPart
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases he : star e ⬝ᵥ e = 0
  · rw [he, div_zero, zero_mul, sub_zero]
    have h0 : e = 0 := dotProduct_star_self_eq_zero.1 he
    rw [h0, star_zero, zero_dotProduct]
  · rw [div_mul_cancel₀ _ he, sub_self]

lemma form_perpPart {A : Matrix n n ℂ} {e : n → ℂ} (h1 : A *ᵥ e = 0) (h2 : star e ᵥ* A = 0) (f w : n → ℂ) :
    star (perpPart e f) ⬝ᵥ (A *ᵥ perpPart e w) = star f ⬝ᵥ (A *ᵥ w) := by
  unfold perpPart
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, sub_zero, star_sub, star_smul, sub_dotProduct,
    smul_dotProduct, Matrix.dotProduct_mulVec (star e), h2, zero_dotProduct, smul_zero, sub_zero]

lemma proj_mulVec (e f : n → ℂ) : Matrix.vecMulVec e (star e) *ᵥ f = (star e ⬝ᵥ f) • e := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma re_form_proj (e f : n → ℂ) :
    (star f ⬝ᵥ (Matrix.vecMulVec e (star e) *ᵥ f)).re = ‖star e ⬝ᵥ f‖ ^ 2 := by
  rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
  have h : star f ⬝ᵥ e = conj (star e ⬝ᵥ f) := by
    simp only [dotProduct, map_sum, Pi.star_apply, map_mul, Complex.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **Adding `e eᴴ` to the form does not change the relative norm** when the form and the matrix annihilate `e` on both
sides. -/
theorem relNorm_add_proj {Φ Y : Matrix n n ℂ} {e : n → ℂ} (hΦ1 : Φ *ᵥ e = 0) (hΦ2 : star e ᵥ* Φ = 0)
    (hY1 : Y *ᵥ e = 0) (hY2 : star e ᵥ* Y = 0) :
    relNorm (Φ + Matrix.vecMulVec e (star e)) Y = relNorm Φ Y := by
  set P := Matrix.vecMulVec e (star e) with hP
  have hle : ∀ f : n → ℂ, (star f ⬝ᵥ (Φ *ᵥ f)).re ≤ (star f ⬝ᵥ ((Φ + P) *ᵥ f)).re := fun f => by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hP, re_form_proj]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hperp : ∀ f : n → ℂ, (star (perpPart e f) ⬝ᵥ ((Φ + P) *ᵥ perpPart e f)).re =
      (star f ⬝ᵥ (Φ *ᵥ f)).re := fun f => by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hP, re_form_proj, dot_perpPart, norm_zero,
      form_perpPart hΦ1 hΦ2]
    ring
  refine le_antisymm (sInf_le_sInf fun C hC f w => ?_) (sInf_le_sInf fun C hC f w => ?_)
  · refine (hC f w).trans ?_
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hle f))))
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hle w)))
  · have h := hC (perpPart e f) (perpPart e w)
    rwa [form_perpPart hY1 hY2, hperp, hperp] at h

/-- **Upper semicontinuity of the relative norm with a kernel vector** along data continuous on `U`. -/
theorem upperSemicontinuousOn_relNorm [DecidableEq n] {X : Type*} [TopologicalSpace X] {U : Set X} {Φ Y : X → Matrix n n ℂ}
    (hΦ : ContinuousOn Φ U) (hY : ContinuousOn Y U) (e : n → ℂ)
    (hkill : ∀ x ∈ U, Φ x *ᵥ e = 0 ∧ star e ᵥ* Φ x = 0 ∧ Y x *ᵥ e = 0 ∧ star e ᵥ* Y x = 0)
    (hpos : ∀ x ∈ U, ∀ f : n → ℂ, f ≠ 0 →
      0 < (star f ⬝ᵥ ((Φ x + Matrix.vecMulVec e (star e)) *ᵥ f)).re) :
    UpperSemicontinuousOn (fun x => relNorm (Φ x) (Y x)) U := by
  rw [← upperSemicontinuousOn_iff_restrict]
  have hΦ' : Continuous fun x : U => Φ x + Matrix.vecMulVec e (star e) :=
    (continuousOn_iff_continuous_domRestrict.1 hΦ).add continuous_const
  have hY' : Continuous fun x : U => Y x := continuousOn_iff_continuous_domRestrict.1 hY
  have h := QD.Lib.ClauseSetOpen.upperSemicontinuous_relNorm hΦ' hY' fun x => hpos x.1 x.2
  have e' : (fun x : U => relNorm (Φ x + Matrix.vecMulVec e (star e)) (Y x)) = U.domRestrict fun x => relNorm (Φ x) (Y x) := by
    funext x
    obtain ⟨h1, h2, h3, h4⟩ := hkill x.1 x.2
    exact relNorm_add_proj h1 h2 h3 h4
  rwa [e'] at h

end QD.Initial
