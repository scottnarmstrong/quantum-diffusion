module

public import QD.Statements.M1.M1Ward

/-!
# Proof of Lemma 5.2

Multiply `-Im G_s⁻¹ = diag(η + τ S Im g)` on the left by `G_s` and on the right by `G_s^*`, or in
the opposite order; then take the normalized trace at `x` in the two products.
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace QD.M1Ward

section Inverse

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- `Im A⁻¹ = A⁻¹ (-Im A) (A⁻¹)^*` for an invertible matrix `A`. -/
theorem matImPart_inv_left (hA : IsUnit A) : matImPart A⁻¹ = A⁻¹ * -matImPart A * (A⁻¹)ᴴ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have h2 : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h3 : A⁻¹ * Aᴴ * (A⁻¹)ᴴ = A⁻¹ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have h4 : A⁻¹ * A * (A⁻¹)ᴴ = (A⁻¹)ᴴ := by rw [h1, Matrix.one_mul]
  simp only [matImPart, ← smul_neg, neg_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h3, h4]

/-- `Im A⁻¹ = (A⁻¹)^* (-Im A) A⁻¹` for an invertible matrix `A`. -/
theorem matImPart_inv_right (hA : IsUnit A) : matImPart A⁻¹ = (A⁻¹)ᴴ * -matImPart A * A⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have h2 : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h3 : (A⁻¹)ᴴ * Aᴴ * A⁻¹ = A⁻¹ := by rw [h2, Matrix.one_mul]
  have h4 : (A⁻¹)ᴴ * A * A⁻¹ = (A⁻¹)ᴴ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  simp only [matImPart, ← smul_neg, neg_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h3, h4]

end Inverse

section Shifted

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- `-Im (H' - z - τ diag(S g)) = diag(Im z + τ S Im g)` for Hermitian `H'` and any trial trace field `g`. -/
theorem neg_matImPart_shiftedArg {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H'.IsHermitian) (S : Matrix σ σ ℝ) (s : ℝ)
    (z : ℂ) (g : σ → ℂ) :
    -matImPart (shiftedArg H' S s z g) =
      orbDiag fun x => ((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ) := by
  have hz : z - conj z = 2 * Complex.I * (z.im : ℂ) := by
    rw [Complex.sub_conj]; push_cast; ring
  have hg : ∀ x, (cplx S *ᵥ g) x - conj ((cplx S *ᵥ g) x) =
      2 * Complex.I * (((S *ᵥ fun y => (g y).im) x : ℝ) : ℂ) := by
    intro x
    have him : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
      simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [Complex.sub_conj, him]; push_cast; ring
  ext p q
  have hpq : conj (H' q p) = H' p q := hH.apply p q
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rcases eq_or_ne p q with rfl | hne
  · simp only [matImPart, shiftedArg, orbDiag, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, star_sub, star_mul',
      Complex.star_def, Complex.conj_ofReal, hpq]
    rw [inv_mul_eq_div, ← neg_div, div_eq_iff h2]
    push_cast
    linear_combination hz + (1 - (s : ℂ)) * hg p.1
  · simp [matImPart, shiftedArg, orbDiag, hne, hpq]

variable (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (w : σ → ℂ) (x : σ)

omit [Fintype σ] [DecidableEq σ] in
/-- The normalized trace at `x` commutes with the imaginary part. -/
theorem siteTrace_matImPart : siteTrace (matImPart G) x = ((siteTrace G x).im : ℂ) := by
  rw [Complex.im_eq_sub_conj]
  simp only [siteTrace, matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_mul, map_inv₀, map_natCast, map_sum, Complex.star_def]
  ring

/-- `⟨G diag(w) G^*⟩ₓ = ∑_y 𝒳(G, G^*)ₓᵧ w_y`. -/
theorem siteTrace_mul_orbDiag_mul_conjTranspose :
    siteTrace (G * orbDiag w * Gᴴ) x = ∑ y, twoRes G Gᴴ x y * w y := by
  have h : ∀ a, (G * orbDiag w * Gᴴ : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x, a) (x, a) = ∑ y, (∑ b, G (x, a) (y, b) * Gᴴ (y, b) (x, a)) * w y := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orbDiag, Matrix.mul_diagonal, mul_right_comm]
  simp only [siteTrace, twoRes, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [← Finset.sum_mul, mul_assoc]

/-- `⟨G^* diag(w) G⟩ₓ = ∑_y 𝒳(G, G^*)ᵧₓ w_y`. -/
theorem siteTrace_conjTranspose_mul_orbDiag_mul :
    siteTrace (Gᴴ * orbDiag w * G) x = ∑ y, twoRes G Gᴴ y x * w y := by
  have h : ∀ a, (Gᴴ * orbDiag w * G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x, a) (x, a) = ∑ y, (∑ b, G (y, b) (x, a) * Gᴴ (x, a) (y, b)) * w y := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orbDiag, Matrix.mul_diagonal]
    ring
  simp only [siteTrace, twoRes, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, mul_assoc, Finset.sum_comm]

end Shifted

theorem proof : Stmt := by
  intro cstar _ _ Λ _ c _ _ M _ H' hH s _ _ z _ g hg S τ wr hwr w G
  have hA : IsUnit (shiftedArg H' S s z g) := hg.1
  have hw : -matImPart (shiftedArg H' S s z g) = orbDiag w := neg_matImPart_shiftedArg hH S s z g
  have hl : matImPart G = G * orbDiag w * Gᴴ := hw ▸ matImPart_inv_left hA
  have hr : matImPart G = Gᴴ * orbDiag w * G := hw ▸ matImPart_inv_right hA
  have htr : ∀ x, (((g x).im : ℝ) : ℂ) = siteTrace (matImPart G) x := fun x => by
    rw [siteTrace_matImPart, hg.2 x]
  refine ⟨hl, hr, ?_, fun x => ?_, fun x => ?_⟩
  · have hD : (orbDiag w : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).PosDef :=
      Matrix.PosDef.diagonal fun p => Complex.zero_lt_real.mpr (hwr p.1)
    have hG : IsUnit G := Matrix.isUnit_nonsing_inv_iff.mpr hA
    rw [hl]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hG).mpr hD
  · rw [htr x, hl, siteTrace_mul_orbDiag_mul_conjTranspose]
  · rw [htr x, hr, siteTrace_conjTranspose_mul_orbDiag_mul]

end QD.M1Ward
