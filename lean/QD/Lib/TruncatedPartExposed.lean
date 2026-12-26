module

public import QD.Defs.M8.Insertion
public import QD.Lib.M8Shared
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the coordinate embedding of a box, exposed (proof of Lemma 13.6)

The coordinate embedding `ι_Q` of the orbitals of the sites in `Q` (`boxIncl`), with its body exposed, the embedding of a box
matrix as `ι_Q B ι_Q^*` (`boxEmbed_eq`), `ι_Q^* ι_Q = 1` (`conjTranspose_boxIncl_mul`) and `‖ι_Q‖ ≤ 1` (`norm_boxIncl_le`).

`QD.Lib.TruncatedPart` is declared as `public section` without `@[expose]`, so the body of its `boxIncl` cannot be
unfolded outside it. `boxIncl` and `boxEmbed_eq` are restated here unchanged from
`QD.Lib.TruncatedPart` (lines `QD.Lib.TruncatedPart.boxIncl`, `QD.Lib.TruncatedPart.boxEmbed_eq` of `QD/Lib/SUCCESSORS`).
`conjTranspose_boxIncl_mul` and `norm_boxIncl_le` are moved unchanged from the proof of Lemma 13.6
(`QD.Proofs.M8Insert.Boxes`, namespace `QD.M8Insert` there), for Lemma 13.6 and Lemma 13.8.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.M8Shared

namespace QD.Lib.TruncatedPartExposed

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The coordinate embedding `ι_Q` of the orbitals of the sites in `Q`. -/
noncomputable def boxIncl (M : ℕ) (Λ Q : Finset (Fin 3 → ℤ)) : Matrix (Λ × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ :=
  (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).submatrix id fun q => (q.1.1, q.2)

lemma boxEmbed_eq (Q : Finset (Fin 3 → ℤ)) (B : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ) :
    M8.boxEmbed Q B = boxIncl M Λ Q * B * (boxIncl M Λ Q)ᴴ := by
  have h1 : ∀ (p : Λ × Fin M) (hp : p.1.1 ∈ Q) (r : M8.BoxSites Λ Q × Fin M),
      boxIncl M Λ Q p r = if r = (⟨p.1, hp⟩, p.2) then 1 else 0 := by
    intro p hp r
    rw [boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩ rfl rfl
    change p = (r.1.1, r.2) at h
    subst h
    rfl
  have h0 : ∀ (p : Λ × Fin M), p.1.1 ∉ Q → ∀ r : M8.BoxSites Λ Q × Fin M, boxIncl M Λ Q p r = 0 := by
    intro p hp r
    rw [boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
    refine ite_eq_right fun h => hp ?_
    change p = (r.1.1, r.2) at h
    rw [h]
    exact r.1.2
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, M8.boxEmbed]
  by_cases hq : q.1.1 ∈ Q
  · simp only [h1 q hq, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.mul_apply]
    by_cases hp : p.1.1 ∈ Q
    · simp only [hp, hq, dite_true, h1 p hp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hp, dite_false, h0 p hp, zero_mul, Finset.sum_const_zero]
  · simp only [h0 q hq, star_zero, mul_zero, Finset.sum_const_zero, hq, dite_false, dite_eq_ite, ite_self]

lemma conjTranspose_boxIncl_mul (Q : Finset (Fin 3 → ℤ)) :
    (boxIncl M Λ Q)ᴴ * boxIncl M Λ Q = 1 := by
  have hf : Function.Injective fun q : M8.BoxSites Λ Q × Fin M => (q.1.1, q.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  rw [boxIncl, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, Matrix.submatrix_one _ hf]

lemma norm_boxIncl_le (Q : Finset (Fin 3 → ℤ)) : ‖boxIncl M Λ Q‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact QD.Lib.M8Shared.norm_diagonal_le_of zero_le_one fun _ => norm_one.le
  rw [← conjTranspose_boxIncl_mul, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h1
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (h1.trans_eq (one_pow 2).symm)

end QD.Lib.TruncatedPartExposed
