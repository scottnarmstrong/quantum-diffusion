module

public import QD.Statements.Background.CauchyBinet

/-!
# Proof of the Cauchy–Binet formula

Expand `det(AB)` over all maps `p : κ → n`; the non-injective `p` contribute nothing. Precomposing the
injections with a permutation and averaging over the permutations produces the minors of `B`.
-/

@[expose] public section

namespace QD.CauchyBinet

open Matrix Equiv

variable {R κ n : Type} [CommRing R] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
  (A : Matrix κ n R) (B : Matrix n κ R)

omit [DecidableEq n] in
/-- The expansion of `det(AB)` over all maps from the row index into the middle index. -/
lemma det_mul_eq_sum_maps :
    (A * B).det = ∑ p : κ → n, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Finset.sum_mul, submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

omit [DecidableEq n] in
/-- Only the injective maps contribute. -/
lemma det_mul_eq_sum_embeddings :
    (A * B).det = ∑ f : κ ↪ n, (A.submatrix id f).det * ∏ i, B (f i) i := by
  rw [det_mul_eq_sum_maps]
  symm
  refine Finset.sum_of_injOn (fun f : κ ↪ n => (f : κ → n))
    DFunLike.coe_injective.injOn (fun _ _ => Finset.mem_univ _) (fun p _ hp => ?_) (fun _ _ => rfl)
  have hp' : ¬ Function.Injective p := fun h =>
    hp ⟨⟨p, h⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hp'
  rw [det_zero_of_column_eq hne (fun k => by simp [hij]), zero_mul]

omit [DecidableEq n] in
/-- The same expansion with the injections precomposed with a permutation of the row index. -/
lemma det_mul_eq_sum_embeddings_perm (τ : Perm κ) :
    (A * B).det = ∑ f : κ ↪ n, (A.submatrix id f).det * ((Perm.sign τ : ℤ) * ∏ i, B (f (τ i)) i) := by
  rw [det_mul_eq_sum_embeddings]
  refine (Fintype.sum_equiv (Equiv.embeddingCongr τ.symm (Equiv.refl n)) _ _ fun f => ?_).symm
  have h : (A.submatrix id (f.congr τ.symm (Equiv.refl n))).det
      = (Perm.sign τ : ℤ) * (A.submatrix id f).det :=
    det_permute' τ (A.submatrix id f)
  have h' : ∀ i, (f.congr τ.symm (Equiv.refl n)) i = f (τ i) := fun _ => rfl
  simp only [Equiv.embeddingCongr_apply, h, h']
  ring

/-- The Cauchy–Binet formula in its order-free form. -/
theorem proof : QD.CauchyBinet.Stmt := by
  intro R _ κ n _ _ _ _ A B
  have h : ∑ _τ : Perm κ, (A * B).det
      = ∑ f : κ ↪ n, (A.submatrix id f).det * (B.submatrix f id).det := by
    rw [Finset.sum_congr rfl fun τ _ => det_mul_eq_sum_embeddings_perm A B τ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, det_apply' (B.submatrix f id)]
    rfl
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end QD.CauchyBinet
