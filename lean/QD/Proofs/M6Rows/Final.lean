module

public import QD.Proofs.M6Rows.OmegaRun
public import QD.Proofs.M6Rows.Transpose

/-!
# Lemma 10.11: a row and a column of `Z_s`

`omega_orient` for the path `X⁺` (a row) and for its transpose (a column, as `K_s` is symmetric).
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {k : Consts} {s ε₁ e ϱ ε : ℝ}
  {P : ℝ → Matrix Λ Λ ℂ} {gq : ℝ → Λ → ℂ} {f : ℝ → Λ → Λ → ℝ}

/-- **A row and a column of `Z_s`.** -/
lemma rows_final (C : Common S η m k s f) (OX : Orient S η m k ε₁ e s P gq f)
    (OT : Orient S η m k ε₁ e s (fun u => (P u)ᵀ) gq f) (hsym : (cplx S)ᵀ = cplx S) (hε₁ : 0 ≤ ε₁) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hϱ : 1 ≤ ϱ) (hb : k.bnd ε₁ e ϱ ≤ ε / 2) (x y : Λ) :
    √(∑ w, ‖(P s - walkKernel S s m (conj m)) x w‖ ^ 2) + √(∑ w, ‖(P s - walkKernel S s m (conj m)) w y‖ ^ 2) ≤
      ε * √(heightLength (1 - s) η) := by
  have hne : Nonempty Λ := ⟨x⟩
  have h1 := omega_orient C OX hε₁ he0 he1 hϱ x
  have h2 := omega_orient C OT hε₁ he0 he1 hϱ y
  have e2 : rowNorm ((P s)ᵀ - walkKernel S s m (conj m)) y =
      √(∑ w, ‖(P s - walkKernel S s m (conj m)) w y‖ ^ 2) := by
    unfold rowNorm
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, ← Matrix.transpose_apply (walkKernel S s m (conj m)) w y,
      transpose_walkKernel S hsym]
  rw [e2] at h2
  have hs := Real.sqrt_nonneg (heightLength (1 - s) η)
  unfold rowNorm at h1
  nlinarith [mul_le_mul_of_nonneg_right hb hs]

end QD.M6Rows
