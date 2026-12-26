module

public import QD.Proofs.RowsEvolution.DriftNorm

/-!
# Sums of squares over the directions (Step 2 of Lemma 18.5)

* `sum_nsq_le_of_psd`: from an operator bound `∑_ι B_ι Z B_ι^* ⪯ K diag(w)` (the first line of (6.18)) with `Z = A A^*`,
  `∑_ι ‖A^* B_ι^* u‖² ≤ K (sup Re w) ‖u‖²`.
* `re_siteTraces_le`: `Re ⟨A A^*⟩_y ≤ ‖A^* P_y‖²`, and `re_walk_mulVec_le` for the walk.
* `sum_nsq_diag_le`: the shifts `diag(d_ι)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The quadratic form of a difference with a positive semidefinite value. -/
lemma re_dot_le_of_posSemidef {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : (A - B).PosSemidef) (u : Λ × Fin M → ℂ) :
    (star u ⬝ᵥ (B *ᵥ u)).re ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
  have h0 := h.dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, dotProduct_sub] at h0
  have := (Complex.le_def.1 h0).1
  simp only [Complex.zero_re, Complex.sub_re] at this
  linarith

/-- `‖v‖² = Re ⟨v, v⟩`. -/
lemma nsq_eq_re_dot (v : Λ × Fin M → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `‖A u‖² = Re ⟨u, A^* A u⟩`. -/
lemma nsq_mulVec_eq (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (u : Λ × Fin M → ℂ) :
    nsq (A *ᵥ u) = (star u ⬝ᵥ ((Aᴴ * A) *ᵥ u)).re := by
  rw [nsq_eq_re_dot, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]

/-- The quadratic form of a site diagonal. -/
lemma re_dot_orbDiag_le (w : Λ → ℂ) {c : ℝ} (hw : ∀ x, (w x).re ≤ c) (u : Λ × Fin M → ℂ) :
    (star u ⬝ᵥ (orbDiag w *ᵥ u)).re ≤ c * nsq u := by
  simp only [orbDiag, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have e : star (u p) * (w p.1 * u p) = w p.1 * ((‖u p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    ring
  rw [e, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right (hw p.1) (sq_nonneg _)

/-- **Sums of squares from an operator bound** `∑_ι B_ι Z B_ι^* ⪯ K diag(w)`, `Z = A A^*`. -/
lemma sum_nsq_le_of_psd {ι : Type*} [Fintype ι] (B : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (w : Λ → ℂ) {K c : ℝ} (hK : 0 ≤ K) (hw : ∀ x, (w x).re ≤ c)
    (hpsd : (((K : ℝ) : ℂ) • orbDiag w - ∑ i, B i * (A * Aᴴ) * (B i)ᴴ).PosSemidef) (u : Λ × Fin M → ℂ) :
    ∑ i, nsq (Aᴴ *ᵥ ((B i)ᴴ *ᵥ u)) ≤ K * c * nsq u := by
  have e : ∀ i, nsq (Aᴴ *ᵥ ((B i)ᴴ *ᵥ u)) = (star u ⬝ᵥ ((B i * (A * Aᴴ) * (B i)ᴴ) *ᵥ u)).re := by
    intro i
    rw [nsq_mulVec_eq, Matrix.conjTranspose_conjTranspose, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [e]
  rw [← Complex.re_sum]
  simp only [← dotProduct_sum, ← Matrix.sum_mulVec]
  refine (re_dot_le_of_posSemidef hpsd u).trans ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (re_dot_orbDiag_le w hw u) hK

/-- `Re ⟨A A^*⟩_y ≤ ‖A^* P_y‖²`. -/
lemma re_siteTraces_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    (siteTraces (A * Aᴴ) y).re ≤ ‖Aᴴ * siteProj M y‖ ^ 2 := by
  have hrow : ∀ a : Fin M, ((A * Aᴴ) (y, a) (y, a)).re ≤ ‖Aᴴ * siteProj M y‖ ^ 2 := by
    intro a
    set e : Λ × Fin M → ℂ := Pi.single (y, a) 1 with he
    have h1 : (Aᴴ * siteProj M y) *ᵥ e = fun q => star (A (y, a) q) := by
      ext q
      rw [← Matrix.mulVec_mulVec]
      simp [he, siteProj, Matrix.mulVec_single, Matrix.conjTranspose_apply]
    have h2 : nsq e = 1 := by
      simp only [nsq, he]
      rw [Finset.sum_eq_single (y, a)]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    have h3 := nsq_mulVec_le (Aᴴ * siteProj M y) e
    rw [h1, h2, mul_one] at h3
    refine le_of_eq_of_le ?_ h3
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, nsq, norm_star]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [siteTraces, siteTrace]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  have hM : (M : ℝ)⁻¹ * ∑ _a : Fin M, ‖Aᴴ * siteProj M y‖ ^ 2 ≤ ‖Aᴴ * siteProj M y‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · rw [inv_mul_cancel₀ (by positivity), one_mul]
  refine le_trans ?_ hM
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hrow a) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- The walk average of a site function with real parts at most `c`. -/
lemma re_walk_mulVec_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (t : Λ → ℂ) {c : ℝ}
    (ht : ∀ y, (t y).re ≤ c) (x : Λ) : ((cplx S *ᵥ t) x).re ≤ c := by
  simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  calc ∑ y, S x y * (t y).re ≤ ∑ y, S x y * c := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ht y) (hS x y)
    _ = c := by rw [← Finset.sum_mul, hrow, one_mul]

/-- Sums of squares of site diagonals. -/
lemma sum_nsq_diag_le {ι : Type*} [Fintype ι] (d : ι → Λ → ℂ) {F : ℝ} (hF : ∀ x, ∑ i, ‖d i x‖ ^ 2 ≤ F)
    (w : Λ × Fin M → ℂ) : ∑ i, nsq (orbDiag (d i) *ᵥ w) ≤ F * nsq w := by
  simp only [nsq, orbDiag, Matrix.mulVec_diagonal, norm_mul, mul_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hF p.1) (sq_nonneg _)

/-- The adjoint of a site diagonal. -/
lemma orbDiag_conjTranspose (d : Λ → ℂ) :
    (orbDiag d : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbDiag (fun x => star (d x)) := by
  simp only [orbDiag, Matrix.diagonal_conjTranspose]
  rfl

end QD.RowsEvolution
