module

public import QD.Proofs.M6Rows.Omega
public import QD.Proofs.M6Rows.Kernel
public import QD.Lib.MatrixBasics

/-!
# Lemma 10.11: the columns, through the transposed path

The facts `Orient` of the path `X⁺` give those of `(X⁺)ᵗ` (proof of Lemma 10.11, "the same holds for `Xᵗ`"), from the second
Ward identity,
the symmetry of `S`, of `K_t` and of the profile.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {k : Consts} {s ε₁ e : ℝ}
  {P : ℝ → Matrix Λ Λ ℂ} {gq : ℝ → Λ → ℂ} {f : ℝ → Λ → Λ → ℝ}

lemma transpose_mul_mul (A : Matrix Λ Λ ℂ) (hsym : (cplx S)ᵀ = cplx S) (p q : Λ) :
    (Aᵀ * cplx S * Aᵀ) p q = (A * cplx S * A) q p := by
  rw [← Matrix.transpose_apply (A * cplx S * A), Matrix.transpose_mul, Matrix.transpose_mul, hsym, Matrix.mul_assoc]

/-- **The transposed path.** -/
lemma Orient.transpose (O : Orient S η m k ε₁ e s P gq f) (hsym : (cplx S)ᵀ = cplx S)
    (hfs : ∀ u p q, f u p q = f u q p)
    (hward : ∀ u ∈ Icc 0 s, (P u)ᵀ *ᵥ (fun x => (η : ℂ) + (((1 - u : ℝ) : ℂ) • (cplx S *ᵥ fun y => ((gq u y).im : ℂ))) x) =
      fun y => ((gq u y).im : ℂ)) :
    Orient S η m k ε₁ e s (fun u => (P u)ᵀ) gq f := by
  refine ⟨fun u hu p q => ?_, hward, O.near, fun sa hsa u hu => ?_, fun u hu sa hsa p q => ?_, fun p q => O.contin q p,
    ?_⟩
  · rw [Matrix.transpose_apply, hfs]
    exact O.ent u hu q p
  · obtain ⟨h1, h2⟩ := O.cont sa hsa u hu
    obtain ⟨h3, h4⟩ := transpose_continuation S hsym (u - sa) (P sa) h1
    refine ⟨h3, ?_⟩
    rw [← h4, ← transpose_walkKernel S hsym u m (conj m), ← Matrix.transpose_sub]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans h2
  · have e1 : ((P u)ᵀ - (P sa)ᵀ) p q = (P u - P sa) q p := rfl
    have e2 : (∫ v in sa..u, ((P v)ᵀ * cplx S * (P v)ᵀ) p q) = ∫ v in sa..u, (P v * cplx S * P v) q p := by
      simp only [transpose_mul_mul _ hsym]
    rw [e1, e2, hfs]
    exact O.force u hu sa hsa q p
  · rw [O.zero, transpose_walkKernel S hsym]

end QD.M6Rows
