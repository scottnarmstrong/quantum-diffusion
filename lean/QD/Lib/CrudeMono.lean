module

public import QD.Defs.Setting.Inputs
public import QD.Lib.BlockDecay
public import QD.Lib.Walk

/-!
# Library: the crude bounds are monotone in the constant; Loewner bounds and norms

§3.1 (the crude bounds with constant `R`). `posSemidef_of_norm_le` and `crude_mono` are moved
unchanged from `QD.Proofs.M9Selection.Relax`; Lemma 14.3 needs them as well.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

namespace QD.Lib.CrudeMono

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A Hermitian matrix of norm at most `c` lies between `-c` and `c`. -/
lemma posSemidef_of_norm_le {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) {c : ℝ} (hc : 0 < c) (h : ‖D‖ ≤ c) :
    ((c : ℂ) • 1 - D).PosSemidef ∧ ((c : ℂ) • 1 + D).PosSemidef := by
  have hci : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc.le
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set H : Matrix (Fin M) (Fin M) ℂ := ((c⁻¹ : ℝ) : ℂ) • D with hH
  have hHh : H.IsHermitian := IsSelfAdjoint.smul (Complex.conj_ofReal _) hD
  have hHn : ‖H‖ ≤ 1 := by
    rw [hH, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact h
  have e : (c : ℂ) • H = D := by
    rw [hH, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hcne, one_smul]
  obtain ⟨h1, h2⟩ := QD.Lib.Walk.posSemidef_one_add_sub hHh hHn
  refine ⟨?_, ?_⟩
  · have := h2.smul hci
    rwa [smul_sub, e] at this
  · have := h1.smul hci
    rwa [smul_add, e] at this

/-- The crude bounds are monotone in the constant. -/
lemma crude_mono {Cpr q J R R' : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G)
    (hp : ∀ x y : Λ, 0 ≤ profile Cpr q J x.1 y.1) (hR0 : 0 < R) (hR : R ≤ R') : CrudeBoundsCore Cpr q J R' H G := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨c1.trans hR, fun x => ?_, fun x y => (c3 x y).trans (mul_le_mul_of_nonneg_right hR (hp x y))⟩
  have s1 : ((R⁻¹ - R'⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 (inv_anti₀ hR0 hR))
  have s2 : ((R' - R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hR)
  refine ⟨?_, ?_⟩
  · have := (c2 x).1.add s1
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel
  · have := (c2 x).2.add s2
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel

/-- If `P ≥ c > 0` in the Loewner order, then `‖P⁻¹‖ ≤ c⁻¹`. -/
lemma norm_inv_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : (P - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) : ‖P⁻¹‖ ≤ c⁻¹ := by
  have hP : IsUnit P := by
    have h1 : (((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hc)
    have h2 := h1.add_posSemidef h
    rw [add_sub_cancel] at h2
    exact h2.isUnit
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hright : ((-Complex.I) • P) * (Complex.I • P⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  have hq : ∀ v : n → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ -(star v ⬝ᵥ (((-Complex.I) • P) *ᵥ v)).im := by
    intro v
    have hvv : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h1 := (Complex.le_def.1 (h.dotProduct_mulVec_nonneg v)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, hvv, Complex.zero_re] at h1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul, Complex.neg_im, neg_neg, Complex.I_mul_im]
    linarith
  have h3 := QD.Lib.BlockDecay.norm_inv_le_of_neg_im ((-Complex.I) • P) (IsUnit.of_mul_eq_one _ hright) hc hq
  rwa [Matrix.inv_eq_right_inv hright, norm_smul, Complex.norm_I, one_mul] at h3

end QD.Lib.CrudeMono
