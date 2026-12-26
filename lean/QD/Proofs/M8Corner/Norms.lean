module

public import QD.Proofs.M8Corner.RowsProb
public import QD.Lib.ImaginaryTools

/-!
# Lemma 13.14, step 2: the sizes of the orthogonal part

`‖Φ‖ ≤ η^{-1/2}`, the projection `1 - P'` in the basis that completes `U`, and the good event of the auxiliary rows in the
original coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexConjugate ComplexOrder

namespace QD.M8Corner

variable {N R : Type*} [Fintype N] [Fintype R] [DecidableEq N] {p : ℕ}

/-- The squared norm of a column of `Φ = √η G` is at most `η⁻¹`. -/
lemma sum_normSq_resolvent_col {H : Matrix N N ℂ} (hH : H.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) (i : N) :
    ∑ q, ‖(((Real.sqrt η : ℝ) : ℂ) • matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) q i‖ ^ 2 ≤ η⁻¹ := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hzi : z.im = η := by simp [hz]
  set G := matResolvent H z with hG
  set s := ∑ q, ‖G q i‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (matImPart G i i).re = η * s := by
    have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH (z := z) (by rw [hzi]; exact hη)).1
    change matImPart G = (z.im : ℂ) • (Gᴴ * G) at h
    rw [h, hzi, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, hs, Matrix.mul_apply, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : (matImPart G i i).re = (G i i).im := by
    have e : matImPart G i i = ((G i i).im : ℂ) := by
      rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.sub_conj, smul_eq_mul]
      push_cast
      field_simp
    rw [e, Complex.ofReal_re]
  have h3 : η * s ≤ √s := by
    rw [← h1, h2]
    refine (Complex.im_le_norm _).trans ((Real.le_sqrt (norm_nonneg _) hs0).2 ?_)
    exact Finset.single_le_sum (f := fun q => ‖G q i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : η ^ 2 * s ≤ 1 := by
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    have h5 := pow_le_pow_left₀ (mul_nonneg hη.le hs0) h3 2
    rw [Real.sq_sqrt hs0] at h5
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith [h5]
  have e : ∑ q, ‖(((Real.sqrt η : ℝ) : ℂ) • G) q i‖ ^ 2 = η * s := by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hη.le]
  rw [e, inv_eq_one_div, le_div_iff₀ hη]
  calc η * s * η = η ^ 2 * s := by ring
    _ ≤ 1 := h4

lemma sum_normSq_orth (U : Matrix N (Fin p) ℂ) [DecidableEq R] (U2 : Matrix N R ℂ)
    (h1 : (Matrix.fromCols U U2)ᴴ * Matrix.fromCols U U2 = 1)
    (h2 : Matrix.fromCols U U2 * (Matrix.fromCols U U2)ᴴ = 1) (y : N → ℂ) :
    ∑ r, ‖(U2ᴴ *ᵥ y) r‖ ^ 2 = ∑ q, ‖((1 - U * Uᴴ) *ᵥ y) q‖ ^ 2 ∧
      ∑ q, ‖((1 - U * Uᴴ) *ᵥ y) q‖ ^ 2 ≤ ∑ q, ‖y q‖ ^ 2 := by
  have hU2 : U2ᴴ * U2 = 1 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
    exact h1.2.2.2
  have hP : U2 * U2ᴴ = 1 - U * Uᴴ := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows] at h2
    rw [← h2, add_sub_cancel_left]
  have e1 : ∑ r, ‖(U2ᴴ *ᵥ y) r‖ ^ 2 = ∑ q, ‖((1 - U * Uᴴ) *ᵥ y) q‖ ^ 2 := by
    rw [← sum_normSq_mulVec U2 hU2, Matrix.mulVec_mulVec, hP]
  have h3 := sum_normSq_mulVec (Matrix.fromCols U U2)ᴴ (by rw [Matrix.conjTranspose_conjTranspose, h2]) y
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mulVec, Fintype.sum_sum_type] at h3
  simp only [Sum.elim_inl, Sum.elim_inr] at h3
  refine ⟨e1, ?_⟩
  rw [← e1, ← h3]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A column of `(1 - U U^*) Φ` is at most the distance of the column of `Φ` to the pivot columns. -/
lemma sum_normSq_orth_col_le (U : Matrix N (Fin p) ℂ) [DecidableEq R] (U2 : Matrix N R ℂ)
    (h1 : (Matrix.fromCols U U2)ᴴ * Matrix.fromCols U U2 = 1)
    (h2 : Matrix.fromCols U U2 * (Matrix.fromCols U U2)ᴴ = 1) (Φ : Matrix N N ℂ) (E : Fin p → N)
    (R' : Matrix (Fin p) (Fin p) ℂ) (hΦ : Φ.submatrix id E = U * R') (i : N) (d : Fin p → ℂ) :
    ∑ q, ‖(((1 : Matrix N N ℂ) - U * Uᴴ) * Φ) q i‖ ^ 2 ≤ ∑ q, ‖Φ q i - ∑ j, Φ q (E j) * d j‖ ^ 2 := by
  have hU : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
    exact h1.1
  set y : N → ℂ := fun q => Φ q i - ∑ j, Φ q (E j) * d j with hy
  have hz : (1 - U * Uᴴ) * Φ.submatrix id E = 0 := by
    rw [hΦ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, sub_self]
  have e : (fun q => (((1 : Matrix N N ℂ) - U * Uᴴ) * Φ) q i) = (1 - U * Uᴴ) *ᵥ y := by
    have e1 : y = (fun q => Φ q i) - (Φ.submatrix id E) *ᵥ d := rfl
    rw [e1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec, sub_zero]
    rfl
  have h := (sum_normSq_orth U U2 h1 h2 y).2
  rw [← e] at h
  exact h

/-! ### The good event of the auxiliary rows -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The properties of the auxiliary rows `A` used in step 3. -/
def GoodRows (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E : Fin p → Λ × Fin M)
    (S₁ S₂ : Finset (Λ × Fin M)) (D : Finset Λ) (j : Λ → Λ × Fin M) (τ₁ τ₂ r : ℝ)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) : Prop :=
  IsUnit (((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id).submatrix id E) ∧
    ∑ i ∈ S₁, ‖M8.interpRow η G A E i‖ ^ 2 ≤ τ₁ ^ 2 ∧ ∑ i ∈ S₂, ‖M8.interpRow η G A E i‖ ^ 2 ≤ τ₂ ^ 2 ∧
    2 * (D.filter fun x => ‖M8.interpRow η G A E (j x)‖ < r).card ≤ D.card

lemma measure_not_goodRows {η : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {E : Fin p → Λ × Fin M}
    {U : Matrix (Λ × Fin M) (Fin p) ℂ} {R' : Matrix (Fin p) (Fin p) ℂ} (hR : IsUnit R') (hU : Uᴴ * U = 1)
    (hΦ : (((Real.sqrt η : ℝ) : ℂ) • G).submatrix id E = U * R') (S₁ S₂ : Finset (Λ × Fin M)) (D : Finset Λ)
    (j : Λ → Λ × Fin M) {T s τ₁ τ₂ r σ : ℝ} (hT : 0 < T) (hs : 0 < s) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hσ : 0 < σ)
    (hr : 0 < r)
    (hV : ∀ x ∈ D, σ ^ 2 ≤
      ∑ q, ‖(((1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - U * Uᴴ) * (((Real.sqrt η : ℝ) : ℂ) • G)) q (j x)‖ ^ 2) :
    stdGaussianVec ((Fin (p + 1) × (Λ × Fin M)) × Bool) {g | ¬ GoodRows η G E S₁ S₂ D j τ₁ τ₂ r (auxRows g)} ≤
      ENNReal.ofReal (p * (s + 2 / (T * s) ^ 2)) +
        ENNReal.ofReal (2 * (1 + p * T ^ 2) * (∑ i ∈ S₁,
          ∑ q, ‖(((1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - U * Uᴴ) * (((Real.sqrt η : ℝ) : ℂ) • G)) q i‖ ^ 2) /
          τ₁ ^ 2) +
        ENNReal.ofReal (2 * (1 + p * T ^ 2) * (∑ i ∈ S₂,
          ∑ q, ‖(((1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - U * Uᴴ) * (((Real.sqrt η : ℝ) : ℂ) • G)) q i‖ ^ 2) /
          τ₂ ^ 2) +
        ENNReal.ofReal (2 * r / σ) := by
  obtain ⟨U2, h1, h2⟩ := exists_unitary_extension U hU
  set Φ := ((Real.sqrt η : ℝ) : ℂ) • G with hΦd
  set V : Λ × Fin M → Fin (Fintype.card (Λ × Fin M) - p) → ℂ := fun i r => (U2ᴴ * Φ) r i with hVd
  have hVn : ∀ i, ∑ a, ‖V i a‖ ^ 2 =
      ∑ q, ‖(((1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - U * Uᴴ) * Φ) q i‖ ^ 2 :=
    fun i => (sum_normSq_orth U U2 h1 h2 fun q => Φ q i).1
  simp only [← hVn] at hV ⊢
  rw [measure_isometry_preimage (rotRows (Matrix.fromCols U U2) h1 h2) (sum_normSq_rotRows _ h1 h2)]
  refine le_trans (measure_mono fun g hg => ?_)
    (measure_not_rowsGood (p := p) V S₁ S₂ D j (T := T) (s := s) (τ₁ := τ₁) (τ₂ := τ₂) (r := r) (σ := σ)
      hT hs hτ₁ hτ₂ hσ hr hV)
  intro hgood
  refine hg ?_
  obtain ⟨hC, ha, hb, hc⟩ := hgood
  have h := interpRow_rot (η := η) (G := G) (E := E) hR U2 h1 hΦ g hC.1
  unfold GoodRows
  rw [auxRows_rotRows]
  refine ⟨h.1, ?_, ?_, ?_⟩ <;> rw [h.2]
  exacts [ha, hb, hc]

end QD.M8Corner
