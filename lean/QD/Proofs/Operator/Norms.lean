module

public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Walk
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Matrix norm estimates for Lemma 8.15

The bound of an inverse from the Ward identity, the Schatten norm of a coordinate projection, Schur's test over a partition
of the indices.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `Im G = G^* diag(D) G` with `D ≥ δ > 0`, then `‖G‖ ≤ δ⁻¹` (proof of Lemma 8.15). -/
lemma norm_le_of_ward (G : Matrix n n ℂ) (D : n → ℝ) {δ : ℝ} (hδ : 0 < δ) (hD : ∀ i, δ ≤ D i)
    (h : matImPart G = Gᴴ * Matrix.diagonal (fun i => (D i : ℂ)) * G) : ‖G‖ ≤ δ⁻¹ := by
  have hIm : ‖matImPart G‖ ≤ ‖G‖ := by
    have h2 : ‖((2 : ℂ) * Complex.I)⁻¹‖ = 1 / 2 := by simp
    rw [matImPart, norm_smul, h2]
    have := norm_sub_le G Gᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at this
    linarith
  have key : ∀ v : EuclideanSpace ℂ n, δ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) G v‖ ^ 2 ≤ ‖G‖ * ‖v‖ ^ 2 := by
    intro v
    set w := G *ᵥ v.ofLp with hw
    have hq : star v.ofLp ⬝ᵥ (matImPart G *ᵥ v.ofLp) = ((∑ i, D i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← hw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.conj_mul', Complex.star_def]
      ring
    have hi : star v.ofLp ⬝ᵥ (matImPart G *ᵥ v.ofLp) =
        inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (matImPart G) v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
    have hle : ∑ i, D i * ‖w i‖ ^ 2 ≤ ‖G‖ * ‖v‖ ^ 2 := by
      have h1 : ‖star v.ofLp ⬝ᵥ (matImPart G *ᵥ v.ofLp)‖ ≤ ‖G‖ * ‖v‖ ^ 2 := by
        rw [hi]
        refine (norm_inner_le_norm _ _).trans ?_
        have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matImPart G) v‖ ≤ ‖G‖ * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hIm (norm_nonneg _))
        calc ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matImPart G) v‖ ≤ ‖v‖ * (‖G‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = ‖G‖ * ‖v‖ ^ 2 := by ring
      rw [hq, Complex.norm_real] at h1
      exact (Real.le_norm_self _).trans h1
    refine le_trans ?_ hle
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.ofLp_toEuclideanCLM, ← hw]
    exact mul_le_mul_of_nonneg_right (hD i) (sq_nonneg _)
  have hb : ‖G‖ ≤ √(‖G‖ / δ) := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) G‖ ≤ _
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hδ.le), div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact key v
  have hsq := pow_le_pow_left₀ (norm_nonneg G) hb 2
  rw [Real.sq_sqrt (div_nonneg (norm_nonneg _) hδ.le), le_div_iff₀ hδ] at hsq
  rcases (norm_nonneg G).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (inv_pos.2 hδ).le
  · rw [← one_div, le_div_iff₀ hδ]
    exact le_of_mul_le_mul_left (by linarith) h0

/-- The Schatten norm of a coordinate projection is its rank to the power `1/p`. -/
lemma schattenNorm_indicator (P : n → Prop) [DecidablePred P] {p : ℝ} (hp : 0 < p) :
    schattenNorm p (Matrix.diagonal fun i => if P i then (1 : ℂ) else 0) =
      ((Finset.univ.filter P).card : ℝ) ^ (1 / p) := by
  set A : Matrix n n ℂ := Matrix.diagonal fun i => if P i then (1 : ℂ) else 0 with hA
  have hAA : Aᴴ * A = A := by
    rw [hA, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : P i <;> simp [h]
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  have hidem : IsIdempotentElem (Aᴴ * A) := by
    rw [hAA, IsIdempotentElem, hA, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : P i <;> simp [h]
  have h01 : ∀ i, hH.eigenvalues i ^ (p / 2) = hH.eigenvalues i := by
    intro i
    have h := hidem.spectrum_subset ℝ (hH.eigenvalues_mem_spectrum_real i)
    rcases h with h | h
    · rw [h, Real.zero_rpow (by positivity)]
    · rw [Set.mem_singleton_iff.1 h, Real.one_rpow]
  have htr : ∑ i, hH.eigenvalues i = ((Finset.univ.filter P).card : ℝ) := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : (Aᴴ * A).trace = ((Finset.univ.filter P).card : ℂ) := by
      rw [hAA, hA, Matrix.trace_diagonal, Finset.sum_boole]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa [Complex.re_sum] using h3.symm
  rw [schattenNorm]
  congr 1
  rw [← htr]
  exact Finset.sum_congr rfl fun i _ => h01 i

/-- The diagonal indicator of a set of indices. -/
@[expose] def proj (P : n → Prop) [DecidablePred P] : Matrix n n ℂ :=
  Matrix.diagonal fun i => if P i then (1 : ℂ) else 0

lemma norm_proj_le (P : n → Prop) [DecidablePred P] : ‖proj P‖ ≤ 1 := by
  rw [proj, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases h : P i <;> simp [h]

/-- Schur's test over the pieces of a partition: each piece is joined to at most `N` pieces. -/
lemma schur_test {κ : Type*} [DecidableEq κ] (Z : Matrix n n ℂ) (f : n → κ) (nb : κ → Finset κ) {N : ℕ}
    (hN : ∀ a, (nb a).card ≤ N) (hsymm : ∀ a b, b ∈ nb a → a ∈ nb b) (hZ : ∀ i j, f j ∉ nb (f i) → Z i j = 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f,
      ‖proj (fun i => f i = a) * Z * proj (fun i => f i = b)‖ ≤ K) : ‖Z‖ ≤ N * K := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hK0) fun v => ?_
  set T := Finset.univ.image f with hT
  set V : κ → EuclideanSpace ℂ n := fun b => WithLp.toLp 2 fun i => if f i = b then v i else 0 with hV
  set Y : κ → κ → EuclideanSpace ℂ n := fun a b =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (proj (fun i => f i = a) * Z * proj (fun i => f i = b)) (V b) with hY
  have hfib : ∀ g : n → ℝ, ∑ b ∈ T, ∑ i, (if f i = b then g i else 0) = ∑ i, g i := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem f (Finset.mem_univ i))]
  have hVsum : ∑ b ∈ T, ‖V b‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← hfib fun i => ‖v i‖ ^ 2]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [hV]
    split_ifs <;> simp
  have hYle : ∀ a ∈ T, ∀ b ∈ T, ‖Y a b‖ ≤ K * ‖V b‖ := fun a ha b hb =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK a ha b hb) (norm_nonneg _))
  have hYe : ∀ a b i, Y a b i = if f i = a then ∑ j, (if f j = b then Z i j * v j else 0) else 0 := by
    intro a b i
    simp only [hY, hV, proj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases h : f i = a
    · simp only [h, ite_true, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp [h]
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) Z v with hw
  have hwi : ∀ i, w i = ∑ b ∈ T.filter (fun b => b ∈ nb (f i)), Y (f i) b i := by
    intro i
    have h1 : w i = ∑ j, Z i j * v j := by
      rw [hw, Matrix.ofLp_toEuclideanCLM]
      rfl
    have h2 : ∀ b, Y (f i) b i = ∑ j, (if f j = b then Z i j * v j else 0) := fun b => by
      rw [hYe, ite_eq_left rfl]
    simp only [h2]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have : f j ∉ nb (f i) := fun hn =>
        h (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), hn⟩)
      rw [hZ i j this, zero_mul]
  have hcard : ∀ a, (T.filter fun b => b ∈ nb a).card ≤ N := fun a =>
    (Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2).trans (hN a)
  have hwa : ∀ a ∈ T, ∑ i, (if f i = a then ‖w i‖ ^ 2 else 0) ≤
      N * ∑ b ∈ T.filter (fun b => b ∈ nb a), K ^ 2 * ‖V b‖ ^ 2 := by
    intro a ha
    have h1 : ∀ i, (if f i = a then ‖w i‖ ^ 2 else 0) ≤
        N * ∑ b ∈ T.filter (fun b => b ∈ nb a), ‖Y a b i‖ ^ 2 := by
      intro i
      split_ifs with h
      · have h2 : ‖w i‖ ≤ ∑ b ∈ T.filter (fun b => b ∈ nb a), ‖Y a b i‖ := by
          rw [hwi i, h]
          exact norm_sum_le _ _
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcard a)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) (Nat.cast_nonneg _)
    rw [← EuclideanSpace.norm_sq_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hYle a ha b (Finset.mem_filter.1 hb).1) 2
  have hswap : ∑ a ∈ T, ∑ b ∈ T.filter (fun b => b ∈ nb a), K ^ 2 * ‖V b‖ ^ 2 ≤ N * (K ^ 2 * ‖v‖ ^ 2) := by
    have h1 : ∑ a ∈ T, ∑ b ∈ T.filter (fun b => b ∈ nb a), K ^ 2 * ‖V b‖ ^ 2 =
        ∑ b ∈ T, ∑ _a ∈ T.filter (fun a => b ∈ nb a), K ^ 2 * ‖V b‖ ^ 2 := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1, ← hVsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    exact (Finset.card_le_card fun a ha => hsymm a b (Finset.mem_filter.1 ha).2).trans (hN b)
  have hfin : ‖w‖ ^ 2 ≤ (N * K * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hfib fun i => ‖w i‖ ^ 2]
    refine (Finset.sum_le_sum hwa).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hswap (Nat.cast_nonneg _)).trans_eq ?_
    ring
  exact le_of_sq_le_sq hfin (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0) (norm_nonneg _))

/-- A range-one matrix has range one in the `ℓ^∞` sense. -/
lemma not_isNNBond_of_one_lt_supDist {x y : Fin 3 → ℤ} (h : 1 < supDist x y) : x ≠ y ∧ ¬ IsNNBond x y := by
  obtain ⟨i, _, hi⟩ := Finset.lt_sup_iff.1 h
  refine ⟨?_, fun hb => ?_⟩
  · rintro rfl
    simp at hi
  · have := Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hb] at this
    omega

end QD.Operator
