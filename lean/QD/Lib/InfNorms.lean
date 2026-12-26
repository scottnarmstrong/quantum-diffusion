module

public import QD.Lib.MomentKernel

/-!
# Library: the `∞→∞` and `1→1` norms are nonnegative
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.InfNorms

variable {Λ : Finset (Fin 3 → ℤ)}

lemma normInfInf_nonneg [Nonempty Λ] (Y : Matrix Λ Λ ℂ) : 0 ≤ normInfInf Y := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.le_sup' (fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ x))

lemma normOneOne_nonneg [Nonempty Λ] (Y : Matrix Λ Λ ℂ) : 0 ≤ normOneOne Y := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.le_sup' (fun j => ∑ i, ‖Y i j‖) (Finset.mem_univ x))

lemma norm_le_of_three [Nonempty Λ] {Y : Matrix Λ Λ ℂ} {r : ℝ} (h : matOpNorm Y + normInfInf Y + normOneOne Y ≤ r) :
    ‖Y‖ ≤ r := by
  rw [← QD.Lib.Moment.matOpNorm_eq_norm]
  linarith [normInfInf_nonneg Y, normOneOne_nonneg Y]

end QD.Lib.InfNorms
