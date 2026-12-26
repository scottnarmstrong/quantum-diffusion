module

public import QD.Lib.CrudeMono
public import QD.Lib.MatImPart

/-!
# Library: a lower bound of an imaginary part persists under a perturbation in norm
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.ImPartPerturb

variable {M : ℕ}

/-- A lower bound of the imaginary part persists under a perturbation in norm. -/
lemma posSemidef_imPart_perturb {A B : Matrix (Fin M) (Fin M) ℂ} {c c' e : ℝ} (he : 0 < e)
    (h : (matImPart A - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef) (hAB : ‖B - A‖ ≤ e)
    (hc : c' ≤ c - e) : (matImPart B - ((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hD : (matImPart (B - A)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_mul',
      star_sub, star_inv₀, Complex.star_def, Complex.conj_I, map_ofNat, Complex.conj_conj]
    ring
  have h2 := (QD.Lib.CrudeMono.posSemidef_of_norm_le hD he ((QD.Lib.MatImPart.norm_matImPart_le _).trans hAB)).2
  have h3 : ((((c - e) - c' : ℝ)) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hc)
  have hadd : matImPart B = matImPart A + matImPart (B - A) := by
    simp only [matImPart, Matrix.conjTranspose_sub, ← smul_add]
    congr 1
    abel
  have := (h.add h2).add h3
  convert this using 1
  rw [hadd]
  simp only [Complex.ofReal_sub, sub_smul]
  abel

end QD.Lib.ImPartPerturb
