module

public import QD.Defs.M2.Directions
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Library: norms, duality and order facts of finite matrices, and the support of the Brownian directions

Euclidean norm bounds for `A v` and for the operator norm, duality for a finite family of site vectors, the two-square
inequality in the Loewner order, and where the entries of the directions `V_ι` can be nonzero.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

namespace QD.Lib.MatrixNorms

/-- Squared Euclidean norm of `A v`. -/
lemma sum_norm_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  classical
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h'
  simpa using h'

/-- The squared operator norm is at most the sum of the squared moduli of the entries. -/
lemma norm_sq_le_sum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  set N := ∑ i, ∑ j, ‖A i j‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖A‖ ≤ √N := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hN0, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp i‖ ≤ ∑ j, ‖A i j‖ * ‖v.ofLp j‖ := by
      rw [Matrix.ofLp_toEuclideanCLM]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hN0)

/-- Duality: a bound for `u ↦ ∑ u_ι h_ι` gives the same bound for `w ↦ (∑ₓ wₓ h_ι x)_ι`. -/
lemma dual_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → κ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (H : ∀ u : ι → ℂ, ∑ x, ‖∑ i, u i * h i x‖ ^ 2 ≤ L * ∑ i, ‖u i‖ ^ 2) (w : κ → ℂ) :
    ∑ i, ‖∑ x, w x * h i x‖ ^ 2 ≤ L * ∑ x, ‖w x‖ ^ 2 := by
  set c : ι → ℂ := fun i => ∑ x, w x * h i x with hc
  set Q := ∑ i, ‖c i‖ ^ 2 with hQ
  set W := ∑ x, ‖w x‖ ^ 2 with hW
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change Q ≤ L * W
  set y : κ → ℂ := fun x => ∑ i, conj (c i) * h i x with hy
  have e : (Q : ℂ) = ∑ x, w x * y x := by
    have : ∀ i, ((‖c i‖ ^ 2 : ℝ) : ℂ) = ∑ x, w x * (conj (c i) * h i x) := by
      intro i
      push_cast
      rw [← Complex.conj_mul']
      conv_lhs => arg 2; rw [hc]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hQ, Complex.ofReal_sum]
    simp_rw [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have h1 : Q ≤ ∑ x, ‖w x‖ * ‖y x‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hQ0] at this
    rw [this]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have h2 : ∑ x, ‖y x‖ ^ 2 ≤ L * Q := by
    have := H (fun i => conj (c i))
    simpa only [RCLike.norm_conj] using this
  have h3 : Q ^ 2 ≤ W * (L * Q) :=
    (pow_le_pow_left₀ hQ0 h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left h2 hW0))
  rcases hQ0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hL hW0
  · refine le_of_mul_le_mul_right ?_ h0
    calc Q * Q = Q ^ 2 := (sq Q).symm
      _ ≤ W * (L * Q) := h3
      _ = L * W * Q := by ring

/-- The two-square inequality `(A - B) Z (A - B)^* ⪯ 2 A Z A^* + 2 B Z B^*` for `Z ⪰ 0`. -/
lemma two_square {n : Type*} [Fintype n] (A B Z : Matrix n n ℂ) (hZ : Z.PosSemidef) :
    (A - B) * Z * (A - B)ᴴ ≤ (2 : ℂ) • (A * Z * Aᴴ) + (2 : ℂ) • (B * Z * Bᴴ) := by
  rw [Matrix.le_iff]
  have e : (2 : ℂ) • (A * Z * Aᴴ) + (2 : ℂ) • (B * Z * Bᴴ) - (A - B) * Z * (A - B)ᴴ =
      (A + B) * Z * (A + B)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_add, two_smul]
    abel
  rw [e]
  exact hZ.mul_mul_conjTranspose_same _

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entries of `hermPair p q w` vanish except at `(p, q)` and `(q, p)`. -/
lemma hermPair_ne_zero {ι : Type*} [DecidableEq ι] {p q r t : ι} {w : ℂ} (h : hermPair p q w r t ≠ 0) :
    (r = p ∧ t = q) ∨ (r = q ∧ t = p) := by
  by_contra hc
  push Not at hc
  apply h
  unfold hermPair
  rw [ite_eq_right (fun h => hc.1 h.1 h.2), ite_eq_right (fun h => hc.2 h.1 h.2), add_zero]

/-- The sites of a nonzero entry of `V_ι`: the site of its root, or the two endpoints of its root bond. -/
lemma direction_support (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) (p q : Λ × Fin M)
    (h : direction S ι p q ≠ 0) :
    match ι.root with
    | .inl x => p.1 = x ∧ q.1 = x
    | .inr b => (p.1 = b.1.1 ∧ q.1 = b.upper) ∨ (p.1 = b.upper ∧ q.1 = b.1.1) := by
  rcases ι with ⟨x, a⟩ | ⟨s, im⟩ | ⟨b, a, a', im⟩
  · simp only [direction, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    exact ⟨by rw [h.1.1], by rw [h.1.2]⟩
  · rcases hermPair_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rw [h1], by rw [h2]⟩
  · rcases hermPair_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

end QD.Lib.MatrixNorms
