module

public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Lib.SingularEig
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 13.13, step 1: the minor of a perturbation of rank at most `p`

If `Z - Z'` has rank at most `p`, the `i`-th singular value of `Z'` is at least the `(i+p)`-th
of `Z` (the variational principle on the kernel of the difference), so the exterior power of order `N - p` of `Z'` has norm at
least `B^{-p} |det Z|`, `‖Z‖ ≤ B`, and some minor of `Z'` of order `N - p` is at least this large divided by `binom(N, p)`.
-/

public section

open scoped Matrix InnerProductSpace
open Module

namespace QD.M8Transport

section Interlacing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- `‖T v‖²` in the eigenbasis of `T† T`. -/
lemma norm_sq_eq_sum_eig (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n) (v : E) :
    ‖T v‖ ^ 2 = ∑ j, T.isSymmetric_adjoint_comp_self.eigenvalues hn j *
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr v j‖ ^ 2 := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn
  have h1 : ‖T v‖ ^ 2 = RCLike.re ⟪v, (LinearMap.adjoint T ∘ₗ T) v⟫_ℂ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS.eigenvectorBasis_apply_self_apply hn v j, RCLike.inner_apply, mul_assoc, RCLike.mul_conj,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- The span of the eigenvectors with indices in `J`. -/
noncomputable def eigSpan (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n) (J : Finset (Fin n)) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun j : J => T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn j)

lemma finrank_eigSpan (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n) (J : Finset (Fin n)) :
    finrank ℂ (eigSpan T hn J) = J.card := by
  have h := (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).orthonormal.linearIndependent.comp
    (Subtype.val : J → Fin n) Subtype.val_injective
  rw [eigSpan]
  exact (finrank_span_eq_card h).trans (Fintype.card_coe J)

lemma repr_eq_zero_of_mem_eigSpan (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n) {J : Finset (Fin n)} {v : E}
    (hv : v ∈ eigSpan T hn J) {k : Fin n} (hk : k ∉ J) :
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr v k = 0 := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  rw [b.repr_apply_apply]
  refine Submodule.span_induction (p := fun x _ => ⟪b k, x⟫_ℂ = 0) ?_ (inner_zero_right _) ?_ ?_ hv
  · rintro x ⟨j, rfl⟩
    exact b.orthonormal.2 fun h => hk (h ▸ j.2)
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

/-- A lower or upper bound for the eigenvalues on `J` gives one for `‖T v‖²` on their span. -/
lemma sum_eig_bounds (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n) {J : Finset (Fin n)} {v : E}
    (hv : v ∈ eigSpan T hn J) (c : ℝ) :
    ((∀ j ∈ J, c ≤ T.isSymmetric_adjoint_comp_self.eigenvalues hn j) → c * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2) ∧
      ((∀ j ∈ J, T.isSymmetric_adjoint_comp_self.eigenvalues hn j ≤ c) → ‖T v‖ ^ 2 ≤ c * ‖v‖ ^ 2) := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  have hv2 : ‖v‖ ^ 2 = ∑ j, ‖b.repr v j‖ ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  have h0 : ∀ j ∉ J, ‖b.repr v j‖ ^ 2 = 0 := fun j hj => by
    rw [repr_eq_zero_of_mem_eigSpan T hn hv hj, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_eq_sum_eig T hn v, hv2, Finset.mul_sum]
  constructor <;> intro h <;> refine Finset.sum_le_sum fun j _ => ?_ <;> by_cases hj : j ∈ J
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · rw [h0 j hj, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · rw [h0 j hj, mul_zero, mul_zero]

/-- Three subspaces whose dimensions add up to more than `2 n` share a nonzero vector. -/
lemma exists_ne_zero_mem_three (V W K : Submodule ℂ E)
    (h : 2 * finrank ℂ E < finrank ℂ V + finrank ℂ W + finrank ℂ K) : ∃ v ∈ V, v ∈ W ∧ v ∈ K ∧ v ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ W) K
  have h3 := Submodule.finrank_le (V ⊔ W)
  have h4 := Submodule.finrank_le ((V ⊓ W) ⊔ K)
  have h5 : V ⊓ W ⊓ K ≠ ⊥ := by
    intro h6
    rw [h6, finrank_bot] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h5
  exact ⟨v, hv.1.1, hv.1.2, hv.2, hv0⟩

/-- If `T = T'` on a subspace of codimension at most `p`, then `s_{i+p}(T) ≤ s_i(T')`. -/
lemma singularValues_add_le (T T' : E →ₗ[ℂ] F) (K : Submodule ℂ E) (p : ℕ) (hK : finrank ℂ E ≤ finrank ℂ K + p)
    (h : ∀ v ∈ K, T v = T' v) (i : ℕ) : T.singularValues (i + p) ≤ T'.singularValues i := by
  set n := finrank ℂ E with hn
  by_cases hi : n ≤ i + p
  · rw [T.singularValues_of_finrank_le hi]
    exact T'.singularValues_nonneg i
  push Not at hi
  by_contra hlt
  push Not at hlt
  have hin : i < n := by omega
  set V := eigSpan T hn.symm (Finset.Iic ⟨i + p, hi⟩) with hV
  set W := eigSpan T' hn.symm (Finset.Ici ⟨i, hin⟩) with hW
  have hdV : finrank ℂ V = i + p + 1 := by rw [hV, finrank_eigSpan, Fin.card_Iic]
  have hdW : finrank ℂ W = n - i := by rw [hW, finrank_eigSpan, Fin.card_Ici]
  obtain ⟨v, hvV, hvW, hvK, hv0⟩ := exists_ne_zero_mem_three V W K (by omega)
  have h1 : T.singularValues (i + p) ^ 2 * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
    refine (sum_eig_bounds T hn.symm hvV _).1 fun j hj => ?_
    rw [T.sq_singularValues_of_lt hn.symm hi]
    exact T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn.symm (Finset.mem_Iic.1 hj)
  have h2 : ‖T' v‖ ^ 2 ≤ T'.singularValues i ^ 2 * ‖v‖ ^ 2 := by
    refine (sum_eig_bounds T' hn.symm hvW _).2 fun j hj => ?_
    rw [T'.sq_singularValues_of_lt hn.symm hin]
    exact T'.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn.symm (Finset.mem_Ici.1 hj)
  have h3 : T'.singularValues i ^ 2 < T.singularValues (i + p) ^ 2 :=
    pow_lt_pow_left₀ hlt (T'.singularValues_nonneg i) two_ne_zero
  have h4 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
  rw [h v hvK] at h1
  exact absurd (h1.trans h2) (not_le.2 (mul_lt_mul_of_pos_right h3 h4))

/-- Every singular value is at most a bound of the map. -/
lemma singularValues_le_of_bound (T : E →ₗ[ℂ] F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, ‖T v‖ ≤ B * ‖v‖) (i : ℕ) :
    T.singularValues i ≤ B := by
  set n := finrank ℂ E with hn
  by_cases hi : n ≤ i
  · rwa [T.singularValues_of_finrank_le hi]
  push Not at hi
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn.symm
  have hb : b ⟨i, hi⟩ ∈ eigSpan T hn.symm {⟨i, hi⟩} :=
    Submodule.subset_span ⟨⟨_, Finset.mem_singleton_self _⟩, rfl⟩
  have h1 := (sum_eig_bounds T hn.symm hb (T.singularValues i ^ 2)).1 fun j hj => by
    rw [Finset.mem_singleton.1 hj, T.sq_singularValues_of_lt hn.symm hi]
  rw [b.orthonormal.1, one_pow, mul_one] at h1
  have h2 := h (b ⟨i, hi⟩)
  rw [b.orthonormal.1, mul_one] at h2
  exact (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1).trans h2

end Interlacing

section Minor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|det Z|` is the product of the singular values. -/
lemma norm_det_eq_prod_singularValues (Z : Matrix ι ι ℂ) :
    ‖Z.det‖ = ∏ j ∈ Finset.range (Fintype.card ι), (Matrix.toEuclideanLin Z).singularValues j := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self Z
  have h1 : (Zᴴ * Z).det = ((‖Z.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have h2 : ∏ i, hH.eigenvalues i = ‖Z.det‖ ^ 2 := by
    have h := hH.det_eq_prod_eigenvalues
    rw [h1] at h
    refine Complex.ofReal_injective ?_
    rw [h, Complex.ofReal_prod]
    rfl
  have h3 : ∏ i, hH.eigenvalues i = ∏ j : Fin (Fintype.card ι), hH.eigenvalues₀ j :=
    Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm hH.eigenvalues₀
  have h4 : ‖Z.det‖ ^ 2 =
      (∏ j ∈ Finset.range (Fintype.card ι), (Matrix.toEuclideanLin Z).singularValues j) ^ 2 := by
    rw [← h2, h3, ← Finset.prod_pow,
      ← Fin.prod_univ_eq_prod_range (fun j => (Matrix.toEuclideanLin Z).singularValues j ^ 2)]
    exact Finset.prod_congr rfl fun j _ => QD.Lib.SingularEig.eigenvalues₀_eq_sq Z j
  exact (pow_left_inj₀ (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => (Matrix.toEuclideanLin Z).singularValues_nonneg j) two_ne_zero).1 h4

/-- Some minor of order `k` is at least the product of the `k` leading singular values divided by `binom(N, k)`. -/
lemma exists_minor_ge_prod (hX : QD.ExteriorPowerFormula.Stmt) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Z : Matrix κ κ ℂ) {k : ℕ} (hk : k ≤ Fintype.card κ) :
    ∃ f g : Fin k ↪ κ, ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j ≤
      ((Fintype.card κ).choose k : ℝ) * ‖(Z.submatrix f g).det‖ := by
  have h := (hX κ κ κ).2.2.1 k Z
  have : Nonempty (Fin k ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  obtain ⟨⟨f, g⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ((Fin k ↪ κ) × (Fin k ↪ κ)))
    (fun q => ‖(Z.submatrix q.1 q.2).det‖) Finset.univ_nonempty
  refine ⟨f, g, ?_⟩
  set x := ‖(Z.submatrix f g).det‖ with hx
  set D := (Fintype.card κ).descFactorial k with hD
  have hcard : Fintype.card (Fin k ↪ κ) = D := by rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have h1 : ∑ f' : Fin k ↪ κ, ∑ g' : Fin k ↪ κ, ‖(Z.submatrix f' g').det‖ ^ 2 ≤ ((D : ℝ) * x) ^ 2 := by
    have h2 : ∀ f' : Fin k ↪ κ, ∑ g' : Fin k ↪ κ, ‖(Z.submatrix f' g').det‖ ^ 2 ≤ (D : ℝ) * x ^ 2 := by
      intro f'
      refine (Finset.sum_le_card_nsmul _ _ (x ^ 2) fun g' _ => ?_).trans_eq (by
        rw [Finset.card_univ, hcard, nsmul_eq_mul])
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax (f', g') (Finset.mem_univ _)) 2
    refine (Finset.sum_le_card_nsmul _ _ ((D : ℝ) * x ^ 2) fun f' _ => h2 f').trans_eq ?_
    rw [Finset.card_univ, hcard, nsmul_eq_mul]
    ring
  have h3 := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (h.trans h1)
  rw [hD, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] at h3
  exact le_of_mul_le_mul_left h3 (Nat.cast_pos.2 (Nat.factorial_pos k))

/-- `|det Z| ≤ B^p 2^N |det Z'_{fg}|` for some minor of order `N - p` of a perturbation `Z'` of `Z` of rank at most `p`. -/
lemma exists_minor_of_rank (hX : QD.ExteriorPowerFormula.Stmt) {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ}
    (Z Z' : Matrix κ κ ℂ) (U : Matrix κ (Fin p) ℂ) (V : Matrix (Fin p) κ ℂ) (hUV : Z - Z' = U * V)
    (hp : p ≤ Fintype.card κ) {B : ℝ} (hB : 0 ≤ B) (hZ : ∀ v, ‖Matrix.toEuclideanLin Z v‖ ≤ B * ‖v‖) :
    ∃ f g : Fin (Fintype.card κ - p) ↪ κ, ‖Z.det‖ ≤ B ^ p * 2 ^ Fintype.card κ * ‖(Z'.submatrix f g).det‖ := by
  set N := Fintype.card κ with hN
  obtain ⟨f, g, hfg⟩ := exists_minor_ge_prod hX Z' (k := N - p) (Nat.sub_le _ _)
  refine ⟨f, g, ?_⟩
  set T := Matrix.toEuclideanLin Z with hT
  set T' := Matrix.toEuclideanLin Z' with hT'
  set K := LinearMap.ker (Matrix.toEuclideanLin V) with hK
  have hdim : finrank ℂ (EuclideanSpace ℂ κ) ≤ finrank ℂ K + p := by
    have h1 := (Matrix.toEuclideanLin V).finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin V))
    rw [finrank_euclideanSpace_fin] at h2
    rw [← hK] at h1
    omega
  have heq : ∀ v ∈ K, T v = T' v := by
    intro v hv
    have h1 : V *ᵥ v.ofLp = 0 := by
      have := congrArg WithLp.ofLp (LinearMap.mem_ker.1 hv)
      simpa [Matrix.toLpLin_apply] using this
    have h2 : (Z - Z') *ᵥ v.ofLp = 0 := by
      rw [hUV, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, sub_eq_zero] at h2
    simp only [hT, hT', Matrix.toLpLin_apply, h2]
  have h1 : ∏ j ∈ Finset.range N, T.singularValues j ≤
      B ^ p * ∏ j ∈ Finset.range (N - p), T'.singularValues j := by
    conv_lhs => rw [show N = p + (N - p) by omega, Finset.prod_range_add]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun j _ => T.singularValues_nonneg _) (pow_nonneg hB p)
    · refine (Finset.prod_le_prod₀ (fun j _ => T.singularValues_nonneg j)
        fun j _ => singularValues_le_of_bound T hB hZ j).trans_eq ?_
      rw [Finset.prod_const, Finset.card_range]
    · refine Finset.prod_le_prod₀ (fun j _ => T.singularValues_nonneg _) fun j _ => ?_
      rw [add_comm]
      exact singularValues_add_le T T' K p hdim heq j
  have h2 : (N.choose (N - p) : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.choose_le_two_pow N (N - p)
  rw [norm_det_eq_prod_singularValues Z, ← hN, ← hT, mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left (hfg.trans ?_) (pow_nonneg hB p))
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end Minor

end QD.M8Transport
