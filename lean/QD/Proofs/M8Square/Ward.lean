module

public import QD.Defs.M8.Law
public import QD.Proofs.M8Square.HS
public import QD.Lib.Resolvent
public import QD.Lib.CornerShared
public import QD.Lib.OrbProfileTools

/-!
# Lemma 13.10, (13.27): the Ward identity on the observation cube

proof of Lemma 13.10. Here `δ` is the lower bound `R⁻²h⁻²` of `η_j + τ (S Im g)_x` and the hypotheses are the two
forms of (8.18). With `P = P_f`:
* `b = ‖P G P‖₂² / M` (`boxdataMass_eq_hs`);
* `‖P G Gᴴ P‖₂, ‖P Gᴴ G P‖₂ ≤ δ⁻¹ √(M b)` (`hs_compress_le`), which is (13.27);
* the column and row sums of `X⁺` are at most `δ⁻¹ Im g` (`sum_twoRes_col_le`, `sum_twoRes_row_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbProjSet_mul_mul_apply (Q : Finset (Fin 3 → ℤ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (p q : Λ × Fin M) :
    (orbProjSet M Q * A * orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q = if p.1.1 ∈ Q ∧ q.1.1 ∈ Q then A p q else 0 := by
  rw [orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : p.1.1 ∈ Q <;> by_cases hq : q.1.1 ∈ Q <;> simp [hp, hq]

/-- `b = fᵗX⁺f` as a sum of squares of the entries of `G`. -/
lemma boxdataMass_eq_sum (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.boxdataMass Q G = ∑ x : Λ, ∑ y : Λ, if x.1 ∈ Q ∧ y.1 ∈ Q then (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 else 0 := by
  unfold M8.boxdataMass M3.boxMass
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [QD.Lib.Resolvent.twoRes_conjTranspose]
  by_cases h : x.1 ∈ Q ∧ y.1 ∈ Q
  · rw [ite_eq_left h]
    simp only [QD.indicator, ite_eq_left h.1, ite_eq_left h.2, one_mul, mul_one, Complex.ofReal_re, Finset.mul_sum]
  · rw [ite_eq_right h]
    rcases not_and_or.1 h with h | h <;> simp [QD.indicator, h]

lemma boxdataMass_nonneg (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : 0 ≤ M8.boxdataMass Q G := by
  rw [boxdataMass_eq_sum]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- `M b = ‖P_f G P_f‖₂²`. -/
lemma boxdataMass_eq_hs (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (M : ℝ) * M8.boxdataMass Q G = hsNorm (orbProjSet M Q * G * orbProjSet M Q) ^ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [hsNorm]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [boxdataMass_eq_sum, QD.Lib.Approx.hsNorm_sq_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type, orbProjSet_mul_mul_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x.1 ∈ Q ∧ y.1 ∈ Q
  · simp only [ite_eq_left h]
    rw [mul_inv_cancel_left₀ hM']
  · simp [h]

lemma posSemidef_orbDiag_sub {D : Λ → ℝ} {δ : ℝ} (hD : ∀ x, δ ≤ D x) :
    ((orbDiag (fun x => (D x : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - (δ : ℂ) • 1).PosSemidef := by
  have e : (orbDiag (fun x => (D x : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - (δ : ℂ) • 1 =
      Matrix.diagonal fun p => ((D p.1 - δ : ℝ) : ℂ) := by
    rw [orbDiag, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    congr 1
    funext p
    push_cast
    rfl
  rw [e]
  refine Matrix.PosSemidef.diagonal fun p => ?_
  exact Complex.zero_le_real.2 (sub_nonneg.2 (hD p.1))

/-- `δ A Aᴴ ⪯ Im G` when `Im G = A D Aᴴ` and `D ≥ δ`. -/
lemma posSemidef_imPart_sub {D : Λ → ℝ} {δ : ℝ} (hD : ∀ x, δ ≤ D x) {G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw : matImPart G = A * orbDiag (fun x => (D x : ℂ)) * Aᴴ) : (matImPart G - (δ : ℂ) • (A * Aᴴ)).PosSemidef := by
  have e : matImPart G - (δ : ℂ) • (A * Aᴴ) = A * (orbDiag (fun x => (D x : ℂ)) - (δ : ℂ) • 1) * Aᴴ := by
    rw [hw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [e]
  exact (posSemidef_orbDiag_sub hD).mul_mul_conjTranspose_same A

lemma hs_imPart_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : hsNorm (matImPart A) ≤ hsNorm A := by
  have h2 : ‖(2 * Complex.I)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
  have hsub : hsNorm (A - Aᴴ) ≤ hsNorm A + hsNorm Aᴴ := by
    have h := map_sub_le_add (QD.Lib.Approx.hsS (m := Λ × Fin M) (n := Λ × Fin M)) A Aᴴ
    simpa only [QD.Lib.Approx.hsS_apply] using h
  rw [matImPart, hs_smul, h2]
  rw [hs_conjTranspose] at hsub
  linarith

/-- One orientation of (13.27): `‖P A Aᴴ P‖₂ ≤ δ⁻¹ ‖P G P‖₂`. -/
lemma hs_compress_le_of {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw : matImPart G = A * orbDiag (fun x => (D x : ℂ)) * Aᴴ) (Q : Finset (Fin 3 → ℤ)) :
    hsNorm (orbProjSet M Q * (A * Aᴴ) * orbProjSet M Q) ≤ δ⁻¹ * hsNorm (orbProjSet M Q * G * orbProjSet M Q) := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M Q with hP
  have hPH : Pᴴ = P := QD.Lib.orbProjSet_conjTranspose Q
  have hX : (P * (A * Aᴴ) * P).PosSemidef := by
    have h := (Matrix.posSemidef_self_mul_conjTranspose A).mul_mul_conjTranspose_same P
    rwa [hPH] at h
  have hδ' : (0 : ℂ) ≤ ((δ⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_nonneg.2 hδ.le)
  have hXY : (((δ⁻¹ : ℝ) : ℂ) • (P * matImPart G * P) - P * (A * Aᴴ) * P).PosSemidef := by
    have h := ((posSemidef_imPart_sub hD hw).mul_mul_conjTranspose_same P).smul hδ'
    rw [hPH] at h
    have hc : ((δ⁻¹ : ℝ) : ℂ) * (δ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne', Complex.ofReal_one]
    rwa [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul] at h
  refine (hs_le_of_posSemidef_sub hX hXY).trans ?_
  have hIm : P * matImPart G * P = matImPart (P * G * P) := by
    rw [matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, ← Matrix.mul_assoc P Gᴴ P]
  rw [hs_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), hIm]
  exact mul_le_mul_of_nonneg_left (hs_imPart_le _) (inv_nonneg.2 hδ.le)

/-- **(13.27)** (proof of Lemma 13.10). -/
lemma hs_compress_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (Q : Finset (Fin 3 → ℤ)) :
    hsNorm (orbProjSet M Q * (G * Gᴴ) * orbProjSet M Q) ≤ δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G) ∧
      hsNorm (orbProjSet M Q * (Gᴴ * G) * orbProjSet M Q) ≤ δ⁻¹ * √((M : ℝ) * M8.boxdataMass Q G) := by
  have h : √((M : ℝ) * M8.boxdataMass Q G) = hsNorm (orbProjSet M Q * G * orbProjSet M Q) := by
    rw [boxdataMass_eq_hs]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [h]
  refine ⟨hs_compress_le_of hδ hD hw₂ Q, ?_⟩
  have hw : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * Gᴴᴴ := by rwa [Matrix.conjTranspose_conjTranspose]
  have h' := hs_compress_le_of hδ hD hw Q
  rwa [Matrix.conjTranspose_conjTranspose] at h'

lemma sum_norm_sq_row_le_im {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw : matImPart G = A * orbDiag (fun x => (D x : ℂ)) * Aᴴ) (p : Λ × Fin M) :
    ∑ q, ‖A p q‖ ^ 2 ≤ δ⁻¹ * (G p p).im := by
  have h := (posSemidef_imPart_sub hD hw).diag_nonneg (i := p)
  have e1 : matImPart G p p = ((G p p).im : ℂ) := by
    rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.sub_conj,
      smul_eq_mul]
    push_cast
    field_simp
  have e2 : (A * Aᴴ) p p = ((∑ q, ‖A p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun q _ => by rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real, sub_nonneg] at h
  rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
  exact h

lemma im_siteTrace (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
  rw [siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]

/-- The row sums of `X⁺` are at most `δ⁻¹ Im g_x`. -/
lemma sum_twoRes_row_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (x : Λ) :
    ∑ y, (twoRes G Gᴴ x y).re ≤ δ⁻¹ * (siteTrace G x).im := by
  simp only [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  rw [← Finset.mul_sum, im_siteTrace, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := sum_norm_sq_row_le_im hδ hD hw₂ (x, a)
  rwa [Fintype.sum_prod_type] at h

/-- The column sums of `X⁺` are at most `δ⁻¹ Im g_y`. -/
lemma sum_twoRes_col_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G) (y : Λ) :
    ∑ x, (twoRes G Gᴴ x y).re ≤ δ⁻¹ * (siteTrace G y).im := by
  have hw : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * Gᴴᴴ := by rwa [Matrix.conjTranspose_conjTranspose]
  simp only [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
  rw [← Finset.mul_sum, im_siteTrace, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  have e : ∑ x, ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 = ∑ b, ∑ q : Λ × Fin M, ‖Gᴴ (y, b) q‖ ^ 2 := by
    simp only [Matrix.conjTranspose_apply, norm_star, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset Λ))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => sum_norm_sq_row_le_im hδ hD hw (y, b)

end QD.M8Square
