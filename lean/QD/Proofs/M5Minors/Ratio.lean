module

public import QD.Proofs.M5Minors.Linear
public import QD.Lib.MinorTools
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The deterministic steps of (9.3): Jacobi's identity, the two frame bounds and the polynomial
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Minors

open QD.Lib.VarsigmaCont QD.Lib.MinorTools

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The upper bound of the numerator: `det (Bᴴ W B) ≤ ς(K)² ∏ λ_j(W)` for columns `B` of an invertible `K`. -/
lemma frame_upper (hSum : QD.M5SumClaim.Stmt) {K W : Matrix α α ℂ} (hK : IsUnit K.det) (hW : W.PosDef) {q : ℕ}
    (hq : q ≤ Fintype.card α) (c : Fin q → α) (hc : Function.Injective c) :
    ((K.submatrix id c)ᴴ * W * K.submatrix id c).det.re ≤
      varsigma K ^ 2 * ∏ j : Fin q, eigDesc W (j.1 + 1) := by
  set B := K.submatrix id c with hB
  set Pm : Matrix α (Fin q) ℂ := (1 : Matrix α α ℂ).submatrix id c with hPm
  have hBP : B = K * Pm := by
    rw [hPm, hB]
    conv_lhs => rw [← Matrix.mul_one K]
    rfl
  have hPP : Pmᴴ * Pm = 1 := by
    have e : Pmᴴ = (1 : Matrix α α ℂ).submatrix c id := by
      rw [hPm, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    rw [e, hPm, ← Matrix.submatrix_mul _ _ c id c Function.bijective_id, Matrix.mul_one,
      Matrix.submatrix_one c hc]
  have hvP : varsigma Pm = 1 := by
    have h1 : varsigma Pm = varsigma (1 : Matrix (Fin q) (Fin q) ℂ) := by
      rw [vs_eq_roots, vs_eq_roots, hPP, Matrix.conjTranspose_one, Matrix.one_mul]
    have h2 := vs_scalar (n := Fin q) 1
    rw [one_smul, norm_one, max_self, one_pow] at h2
    rw [h1, h2]
  have hBinj : Function.Injective B.mulVec := by
    intro x y h
    rw [hBP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have h1 := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det K).2 hK) h
    have h2 := congrArg (Pmᴴ.mulVec) h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  have hG : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hBinj
  obtain ⟨V, hV1, hV2, hspec⟩ : ∃ V : Matrix (Fin q) (Fin q) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Bᴴ * B = V * Matrix.diagonal (fun i => ((hG.1.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    refine ⟨hG.1.eigenvectorUnitary, ?_, ?_, ?_⟩
    · exact Unitary.coe_star_mul_self _
    · exact Unitary.coe_mul_star_self _
    · exact hG.1.spectral_theorem
  set d : Fin q → ℝ := hG.1.eigenvalues with hd
  have hd0 : ∀ i, 0 < d i := hG.eigenvalues_pos
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (fun i => (((√(d i))⁻¹ : ℝ) : ℂ)) with hD
  set S := V * D with hS
  set Q := B * S with hQ
  have hDH : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hSGS : Sᴴ * (Bᴴ * B) * S = 1 := by
    have e1 : Sᴴ * (Bᴴ * B) * S =
        D * (Vᴴ * V) * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * (Vᴴ * V) * D := by
      rw [hspec, hS, Matrix.conjTranspose_mul, hDH]
      simp only [Matrix.mul_assoc]
    rw [e1, hV1, Matrix.mul_one, Matrix.mul_one, hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 : (√(d i))⁻¹ * d i * (√(d i))⁻¹ = 1 := by
      have h2 := Real.mul_self_sqrt (hd0 i).le
      have h3 := (Real.sqrt_pos.2 (hd0 i)).ne'
      field_simp
      linear_combination -h2
    exact_mod_cast h1
  have hQQ : Qᴴ * Q = 1 := by
    rw [hQ, Matrix.conjTranspose_mul, ← hSGS]
    simp only [Matrix.mul_assoc]
  have h1 := det_compression_le hSum hW Q hQQ (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h1
  have hQW : (Qᴴ * W * Q).det = (starRingEnd ℂ) S.det * S.det * (Bᴴ * W * B).det := by
    have e1 : Qᴴ * W * Q = Sᴴ * (Bᴴ * W * B) * S := by
      rw [hQ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, starRingEnd_apply]
    ring
  have hSdet : (starRingEnd ℂ) S.det * S.det * (Bᴴ * B).det = 1 := by
    have h2 := congrArg Matrix.det hSGS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h2
    rw [starRingEnd_apply, ← h2]
    ring
  set g : ℝ := ∏ i, d i with hg
  have hg0 : 0 < g := Finset.prod_pos fun i _ => hd0 i
  have hGdet : (Bᴴ * B).det = (g : ℂ) := by
    rw [hG.1.det_eq_prod_eigenvalues, hg, Complex.ofReal_prod]
    rfl
  have hQW2 : (Qᴴ * W * Q).det.re = (Bᴴ * W * B).det.re / g := by
    have h2 : (starRingEnd ℂ) S.det * S.det = ((g⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, ← hGdet]
      exact eq_inv_of_mul_eq_one_left hSdet
    rw [hQW, h2, Complex.re_ofReal_mul, div_eq_inv_mul]
  have hgv : g ≤ varsigma K ^ 2 := by
    have h2 : g ≤ varsigma B ^ 2 := by
      have h3 : (1 + Bᴴ * B - Bᴴ * B).PosSemidef := by
        rw [add_sub_cancel_right]
        exact Matrix.PosSemidef.one
      have h4 : g = ∏ i, sq B i := rfl
      rw [h4, vs_sq]
      exact Finset.prod_le_prod₀ (fun i _ => sq_nonneg' B i) fun i _ => le_max_right _ _
    have h5 : varsigma B ≤ varsigma K := by
      rw [hBP]
      refine (hSum.1 α α (Fin q) K Pm).trans_eq ?_
      rw [hvP, mul_one]
    exact h2.trans (pow_le_pow_left₀ (vs_nonneg _) h5 2)
  have hΛ : 0 ≤ (Bᴴ * W * B).det.re / g := by
    rw [← hQW2]
    exact (Complex.nonneg_iff.1 (hW.posSemidef.conjTranspose_mul_mul_same Q).det_nonneg).1
  rw [hQW2, div_le_iff₀ hg0, mul_comm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right hgv ?_)
  rw [hQW2] at *
  exact Finset.prod_nonneg fun j _ => by
    unfold eigDesc
    split_ifs with h
    · have h2 := hW.eigenvalues_pos
      obtain ⟨i, hi⟩ : ∃ i, h.1.eigenvalues i = h.1.eigenvalues₀ ⟨j.1 + 1 - 1, by omega⟩ := by
        refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j.1 + 1 - 1, by omega⟩, ?_⟩
        simp [Matrix.IsHermitian.eigenvalues]
      rw [← hi]
      exact (h2 i).le
    · exact le_rfl

lemma eigDesc_pos {W : Matrix α α ℂ} (hW : W.PosDef) {j : ℕ} (hj : j < Fintype.card α) : 0 < eigDesc W (j + 1) := by
  have h : W.IsHermitian ∧ 1 ≤ j + 1 ∧ j + 1 ≤ Fintype.card α := ⟨hW.1, by omega, by omega⟩
  unfold eigDesc
  rw [dite_eq_left h]
  obtain ⟨i, hi⟩ : ∃ i, h.1.eigenvalues i = h.1.eigenvalues₀ ⟨j + 1 - 1, by omega⟩ := by
    refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j + 1 - 1, by omega⟩, ?_⟩
    simp [Matrix.IsHermitian.eigenvalues]
  rw [← hi]
  exact hW.eigenvalues_pos i

/-- The lower bound of the denominator, from a leading eigenframe. -/
lemma frame_lower {W : Matrix α α ℂ} (hW : W.PosDef) {q : ℕ} (hq : q ≤ Fintype.card α) (U : Matrix α (Fin q) ℂ)
    (hU : IsLeadingEigenframe W U) (B : Matrix α (Fin q) ℂ) :
    (∏ j : Fin q, eigDesc W (j.1 + 1)) * ‖(Uᴴ * B).det‖ ^ 2 ≤ (Bᴴ * W * B).det.re := by
  set d : Fin q → ℝ := fun j => eigDesc W (j.1 + 1) with hd
  have hd0 : ∀ j, 0 ≤ d j := fun j => (eigDesc_pos hW (lt_of_lt_of_le j.2 hq)).le
  have h1 := posSemidef_sub_frame hW.posSemidef U d hU.1 hU.2
  have h2 := h1.conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub, Matrix.sub_mul] at h2
  set Z := Uᴴ * B with hZ
  have e : Bᴴ * (U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ) * B =
      Zᴴ * Matrix.diagonal (fun j => (d j : ℂ)) * Z := by
    rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e] at h2
  have hD : (Matrix.diagonal fun j => (d j : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.2 (hd0 j)
  have h3 := det_mono (hD.conjTranspose_mul_mul_same Z) h2
  refine le_of_eq_of_le ?_ h3
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal, ← Complex.ofReal_prod]
  have h4 : star Z.det * ((∏ j, d j : ℝ) : ℂ) * Z.det = (((∏ j, d j) * ‖Z.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [h4, Complex.ofReal_re]

omit [DecidableEq α] in
/-- Cauchy–Binet expansion of `det (Uᴴ X)` along the rows. -/
lemma det_mul_expand {R : Type*} [CommRing R] {q : ℕ} (V : Matrix (Fin q) α R) (Z : Matrix α (Fin q) R) :
    (V * Z).det = ∑ f : Fin q ↪ α, (∏ i, V i (f i)) * (Z.submatrix f id).det := by
  have h1 : (V * Z).det = ∑ f : Fin q → α, (∏ i, V i (f i)) * (Z.submatrix f id).det := by
    have e : (V * Z) = fun i => ∑ a, V i a • Z a := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_apply]
    have h2 := (Matrix.detRowAlternating (R := R) (n := Fin q)).toMultilinearMap.map_sum
      (fun i a => V i a • Z a)
    change Matrix.detRowAlternating (V * Z) = _
    rw [e]
    refine h2.trans (Finset.sum_congr rfl fun f _ => ?_)
    exact Matrix.det_mul_column (fun i => V i (f i)) (Z.submatrix f id)
  rw [h1]
  refine (Fintype.sum_of_injective (fun f : Fin q ↪ α => (f : Fin q → α)) DFunLike.coe_injective _ _
    (fun f hf => ?_) fun _ => rfl).symm
  have hni : ¬ Function.Injective f := fun h => hf ⟨⟨f, h⟩, rfl⟩
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hni
  rw [Matrix.det_zero_of_row_eq hne, mul_zero]
  funext j
  simp [hab]

/-- The polynomial `p = det (Uᴴ X_{·,c})`, in the form required by Lemma 9.7. -/
lemma poly_exists {q : ℕ} (U : Matrix α (Fin q) ℂ) (c : Fin q ↪ α) :
    ∃ (N : ℕ) (r c' : Fin N → (Fin q ↪ α)) (w : Fin N → ℂ),
      let P : MvPolynomial (α × α) ℂ := ∑ t, MvPolynomial.C (w t) *
        ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix (r t) (c' t)).det
      (∀ X : Matrix α α ℂ, MvPolynomial.eval (fun ab => X ab.1 ab.2) P = (Uᴴ * X.submatrix id c).det) ∧
      ∀ g0 : Fin q → α, Function.Injective g0 →
        ‖P.coeff (∑ i, Finsupp.single (g0 i, c i) 1)‖ = ‖(U.submatrix g0 id).det‖ := by
  set e := Fintype.equivFin (Fin q ↪ α) with he
  set w : (Fin q ↪ α) → ℂ := fun f => ∏ i, Uᴴ i (f i) with hw
  refine ⟨_, fun t => e.symm t, fun _ => c, fun t => w (e.symm t), ?_⟩
  intro P
  have hP : P = ∑ f : Fin q ↪ α, MvPolynomial.C (w f) *
      ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix f c).det :=
    Equiv.sum_comp e.symm fun f => MvPolynomial.C (w f) *
      ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix f c).det
  refine ⟨fun X => ?_, fun g0 hg0 => ?_⟩
  · rw [hP, map_sum, det_mul_expand]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, MvPolynomial.eval_C, RingHom.map_det]
    congr 2
    ext i j
    simp
  · have h1 : P.coeff (∑ i, Finsupp.single (g0 i, c i) 1) = (Uᴴ.submatrix id g0).det := by
      rw [hP, MvPolynomial.coeff_sum, Matrix.det_apply']
      simp only [MvPolynomial.coeff_C_mul]
      simp only [coeff_generic, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hinj : Function.Injective fun i => g0 (π.symm i) := hg0.comp π.symm.injective
      set f0 : Fin q ↪ α := ⟨_, hinj⟩ with hf0
      have h2 : ∀ f : Fin q ↪ α, (fun i => f (π i)) = g0 ↔ f = f0 := by
        intro f
        constructor
        · intro h
          ext i
          have := congrFun h (π.symm i)
          rwa [Equiv.apply_symm_apply] at this
        · rintro rfl
          funext i
          exact congrArg g0 (π.symm_apply_apply i)
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h3 : w f0 = ∏ i, Uᴴ (π i) (g0 i) := by
        rw [hw]
        refine (Fintype.prod_equiv π _ _ fun i => ?_).symm
        exact congrArg (fun a => Uᴴ (π i) a) (congrArg g0 (π.symm_apply_apply i)).symm
      rw [h3, mul_comm]
      rfl
    have h4 : Uᴴ.submatrix id g0 = (U.submatrix g0 id)ᴴ := rfl
    rw [h1, h4, Matrix.det_conjTranspose, norm_star]

end QD.M5Minors
