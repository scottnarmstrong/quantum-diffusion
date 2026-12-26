module

public import QD.Defs.M8.Count
public import QD.Proofs.M8Jacobian.Rational
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemma 13.12: the interpolation row as a ratio of polynomials in the diagonal entries

proof of Lemma 13.12: "In these variables the entries of `Φ', w'` have polynomial numerators and a common
denominator of degrees at most `m`, by the adjugate formula. Writing `w_i` as a Schur determinant divided by the pivot
determinant shows that its numerator and denominator have degrees at most `(p+1)m`."
-/

public section

open MvPolynomial
open scoped Matrix

namespace QD.M8Jacobian

variable {N p : ℕ} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The determinant of a polynomial matrix whose column `q` has degrees at most `δ q`. -/
lemma totalDegree_det_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι (MvPolynomial (Fin N) ℂ))
    (δ : ι → ℕ) (h : ∀ r q, (P r q).totalDegree ≤ δ q) : P.det.totalDegree ≤ ∑ q, δ q := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  exact Finset.sum_le_sum fun q _ => h _ _

/-- The Schur determinant: a row that vanishes at the pivot columns after elimination. -/
lemma det_snoc_eq {κ : Type*} (B : Matrix (Fin (p + 1)) κ ℂ) (𝓔₀ : Fin p → κ) (i : κ) (c : Fin p → ℂ) (w : κ → ℂ)
    (hw : w = B (Fin.last p) - c ᵥ* B.submatrix Fin.castSucc id) (h0 : ∀ j, w (𝓔₀ j) = 0) :
    (B.submatrix id (Fin.snoc 𝓔₀ i : Fin (p + 1) → κ)).det = w i * (B.submatrix Fin.castSucc 𝓔₀).det := by
  set C := B.submatrix id (Fin.snoc 𝓔₀ i : Fin (p + 1) → κ) with hC
  set v : Fin (p + 1) → ℂ := Fin.snoc (-c) 1 with hv
  have h1 : (C.updateRow (Fin.last p) (∑ k, v k • C k)).det = C.det := by
    rw [Matrix.det_updateRow_sum, hv, Fin.snoc_last, one_smul]
  have h2 : ∀ j, (∑ k, v k • C k) j = w ((Fin.snoc 𝓔₀ i : Fin (p + 1) → κ) j) := by
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, hv, Fin.snoc_castSucc,
      Fin.snoc_last, hw, Pi.sub_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, one_mul, Matrix.vecMul,
      dotProduct, Matrix.submatrix_apply, id_eq, hC]
    ring
  rw [← h1, Matrix.det_succ_row _ (Fin.last p), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · have e : (C.updateRow (Fin.last p) (∑ k, v k • C k)).submatrix (Fin.last p).succAbove (Fin.last p).succAbove =
        B.submatrix Fin.castSucc 𝓔₀ := by
      ext a b
      simp only [Fin.succAbove_last, Matrix.submatrix_apply,
        Matrix.updateRow_ne (Fin.castSucc_lt_last a).ne, hC, id_eq, Fin.snoc_castSucc]
    rw [e, Matrix.updateRow_self, h2, Fin.snoc_last, Fin.val_last, Even.neg_one_pow ⟨p, rfl⟩, one_mul]
  · intro j _
    rw [Matrix.updateRow_self, h2, Fin.snoc_castSucc, h0, mul_zero, zero_mul]

/-! ### The polynomial matrices -/

/-- The matrix `K(t) = K₀ + ∑_k s_k t_k E_{e_k e_k}`. -/
@[expose] noncomputable def lineMat (K₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (e : Fin N → Λ × Fin M) (s t : Fin N → ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  K₀ + Matrix.diagonal fun q => ∑ k, if e k = q then ((s k * t k : ℝ) : ℂ) else 0

/-- `K(t)` as a polynomial matrix. -/
@[expose] noncomputable def polyMat (K₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (e : Fin N → Λ × Fin M) (s : Fin N → ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) (MvPolynomial (Fin N) ℂ) :=
  K₀.map C + Matrix.diagonal fun q => ∑ k, if e k = q then C (s k : ℂ) * X k else 0

/-- The polynomial numerators of `AΦ`. -/
@[expose] noncomputable def numMat (K₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (e : Fin N → Λ × Fin M) (s : Fin N → ℝ) (η : ℝ)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) : Matrix (Fin (p + 1)) (Λ × Fin M) (MvPolynomial (Fin N) ℂ) :=
  A.map C * ((C ((Real.sqrt η : ℝ) : ℂ) : MvPolynomial (Fin N) ℂ) • (polyMat K₀ e s).adjugate)

variable (K₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (e : Fin N → Λ × Fin M) (s : Fin N → ℝ) (η : ℝ)
  (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔₀ : Fin p → Λ × Fin M)

/-- The numerator of `w_i`. -/
@[expose] noncomputable def numer (i : Λ × Fin M) : MvPolynomial (Fin N) ℂ :=
  ((numMat K₀ e s η A).submatrix id (Fin.snoc 𝓔₀ i : Fin (p + 1) → Λ × Fin M)).det

/-- The pivot determinant of the numerators. -/
@[expose] noncomputable def pivotPoly : MvPolynomial (Fin N) ℂ :=
  ((numMat K₀ e s η A).submatrix Fin.castSucc 𝓔₀).det

/-- The common denominator of the `w_i`. -/
@[expose] noncomputable def denom : MvPolynomial (Fin N) ℂ :=
  (polyMat K₀ e s).det * pivotPoly K₀ e s η A 𝓔₀

lemma map_polyMat (t : Fin N → ℝ) :
    (eval fun k => (t k : ℂ)).mapMatrix (polyMat K₀ e s) = lineMat K₀ e s t := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · simp only [polyMat, lineMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      map_add, map_sum, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · simp [polyMat, lineMat, h]

/-- The entries of `AΦ(t)` are `det K(t)⁻¹` times the values of the numerators. -/
lemma mul_resolvent_apply (t : Fin N → ℝ) (r : Fin (p + 1)) (q : Λ × Fin M) :
    (A * (((Real.sqrt η : ℝ) : ℂ) • (lineMat K₀ e s t)⁻¹)) r q =
      (lineMat K₀ e s t).det⁻¹ * evalR (numMat K₀ e s η A r q) t := by
  have hadj : ∀ a b, eval (fun k => (t k : ℂ)) ((polyMat K₀ e s).adjugate a b) = (lineMat K₀ e s t).adjugate a b := by
    intro a b
    rw [← map_polyMat, ← RingHom.map_adjugate]
    rfl
  simp only [evalR, numMat, Matrix.mul_apply, map_sum, map_mul, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    eval_C, hadj, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma evalR_det_polyMat (t : Fin N → ℝ) : evalR (polyMat K₀ e s).det t = (lineMat K₀ e s t).det := by
  rw [evalR, RingHom.map_det, map_polyMat]

lemma det_pivot (t : Fin N → ℝ) :
    ((A * (((Real.sqrt η : ℝ) : ℂ) • (lineMat K₀ e s t)⁻¹)).submatrix Fin.castSucc 𝓔₀).det =
      (lineMat K₀ e s t).det⁻¹ ^ p * evalR (pivotPoly K₀ e s η A 𝓔₀) t := by
  have h : (A * (((Real.sqrt η : ℝ) : ℂ) • (lineMat K₀ e s t)⁻¹)).submatrix Fin.castSucc 𝓔₀ =
      (lineMat K₀ e s t).det⁻¹ •
        (eval fun k => (t k : ℂ)).mapMatrix ((numMat K₀ e s η A).submatrix Fin.castSucc 𝓔₀) := by
    ext a b
    exact mul_resolvent_apply K₀ e s η A t _ _
  rw [h, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
  rfl

/-- `w_i(t)` is the ratio of the two polynomials. -/
lemma interpRow_eq_ratio (t : Fin N → ℝ) (hK : (lineMat K₀ e s t).det ≠ 0)
    (hN : evalR (pivotPoly K₀ e s η A 𝓔₀) t ≠ 0)
    (h0 : ∀ j, M8.interpRow η (lineMat K₀ e s t)⁻¹ A 𝓔₀ (𝓔₀ j) = 0) (i : Λ × Fin M) :
    M8.interpRow η (lineMat K₀ e s t)⁻¹ A 𝓔₀ i =
      evalR (numer K₀ e s η A 𝓔₀ i) t / evalR (denom K₀ e s η A 𝓔₀) t := by
  set B := A * (((Real.sqrt η : ℝ) : ℂ) • (lineMat K₀ e s t)⁻¹) with hB
  have h1 := det_snoc_eq B 𝓔₀ i _ _ rfl h0
  have h2 : B.submatrix id (Fin.snoc 𝓔₀ i : Fin (p + 1) → Λ × Fin M) =
      (lineMat K₀ e s t).det⁻¹ • (eval fun k => (t k : ℂ)).mapMatrix
        ((numMat K₀ e s η A).submatrix id (Fin.snoc 𝓔₀ i : Fin (p + 1) → Λ × Fin M)) := by
    ext a b
    exact mul_resolvent_apply K₀ e s η A t _ _
  have h3 : B.submatrix Fin.castSucc 𝓔₀ = B.submatrix Fin.castSucc 𝓔₀ := rfl
  rw [h2, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, det_pivot] at h1
  have hd : evalR (denom K₀ e s η A 𝓔₀) t = (lineMat K₀ e s t).det * evalR (pivotPoly K₀ e s η A 𝓔₀) t := by
    rw [denom, evalR, map_mul, ← evalR, ← evalR, evalR_det_polyMat]
  have hd0 : evalR (denom K₀ e s η A 𝓔₀) t ≠ 0 := hd ▸ mul_ne_zero hK hN
  change (lineMat K₀ e s t).det⁻¹ ^ (p + 1) * evalR (numer K₀ e s η A 𝓔₀ i) t =
    M8.interpRow η (lineMat K₀ e s t)⁻¹ A 𝓔₀ i *
      ((lineMat K₀ e s t).det⁻¹ ^ p * evalR (pivotPoly K₀ e s η A 𝓔₀) t) at h1
  rw [eq_div_iff hd0, hd]
  rw [pow_succ] at h1
  have hc : (lineMat K₀ e s t).det⁻¹ ^ p ≠ 0 := pow_ne_zero _ (inv_ne_zero hK)
  refine mul_left_cancel₀ hc ?_
  have hcancel : (lineMat K₀ e s t).det⁻¹ * (lineMat K₀ e s t).det = 1 := inv_mul_cancel₀ hK
  linear_combination (-(lineMat K₀ e s t).det) * h1 +
    ((lineMat K₀ e s t).det⁻¹ ^ p * evalR (numer K₀ e s η A 𝓔₀ i) t) * hcancel

/-! ### Degrees -/

lemma totalDegree_polyMat_le (r q : Λ × Fin M) :
    (polyMat K₀ e s r q).totalDegree ≤ if q ∈ Finset.univ.image e then 1 else 0 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [Matrix.map_apply, totalDegree_C]
    exact Nat.zero_le _
  rcases eq_or_ne r q with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    refine totalDegree_finsetSum_le fun k _ => ?_
    split_ifs with hk hr hr
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    · exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩) hr
    · rw [totalDegree_zero]
      exact Nat.zero_le _
    · rw [totalDegree_zero]
  · rw [Matrix.diagonal_apply_ne _ h, totalDegree_zero]
    exact Nat.zero_le _

lemma sum_column_degrees_le : ∑ q : Λ × Fin M, (if q ∈ Finset.univ.image e then 1 else 0) ≤ N := by
  rw [Finset.sum_boole, Finset.filter_univ_mem]
  exact Finset.card_image_le.trans_eq (Finset.card_fin N)

lemma totalDegree_det_polyMat_le : (polyMat K₀ e s).det.totalDegree ≤ N :=
  (totalDegree_det_le_sum _ _ (totalDegree_polyMat_le K₀ e s)).trans (sum_column_degrees_le e)

lemma totalDegree_numMat_le (r : Fin (p + 1)) (q : Λ × Fin M) : (numMat K₀ e s η A r q).totalDegree ≤ N := by
  have hadj : ∀ a b, ((polyMat K₀ e s).adjugate a b).totalDegree ≤ N := by
    intro a b
    rw [Matrix.adjugate_apply]
    refine (totalDegree_det_le_sum _ _ fun r' q' => ?_).trans (sum_column_degrees_le e)
    rw [Matrix.updateRow_apply]
    split_ifs with h1 h2 h2
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (totalDegree_polyMat_le K₀ e s r' q').trans_eq (by simp only [h2, ite_true])
    · exact (totalDegree_polyMat_le K₀ e s r' q').trans_eq (by simp only [h2, ite_false])
  rw [numMat, Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply, totalDegree_C, zero_add, Matrix.smul_apply, smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact hadj _ _

lemma totalDegree_numer_le (i : Λ × Fin M) : (numer K₀ e s η A 𝓔₀ i).totalDegree ≤ (p + 1) * N := by
  refine (totalDegree_det_le_sum _ (fun _ => N) fun _ _ => totalDegree_numMat_le K₀ e s η A _ _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma totalDegree_denom_le : (denom K₀ e s η A 𝓔₀).totalDegree ≤ (p + 1) * N := by
  have h : (pivotPoly K₀ e s η A 𝓔₀).totalDegree ≤ p * N := by
    refine (totalDegree_det_le_sum _ (fun _ => N) fun _ _ => totalDegree_numMat_le K₀ e s η A _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_det_polyMat_le K₀ e s
  rw [add_mul, one_mul]
  omega

end QD.M8Jacobian
