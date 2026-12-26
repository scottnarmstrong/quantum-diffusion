module

public import QD.Proofs.M8Corner.Gauss
public import QD.Statements.M8.M8MaxminorClaim
public import QD.Lib.EigFrame
public import QD.Lib.M8Shared

/-!
# Lemma 13.14, step 1: the pivot list

If no isometry with `m = p + 1` columns in the coordinates `I` has `Vᴴ Φᴴ Φ V ≥ t`, then there are `p` pivot coordinates of `I`
whose columns of `Φ` approximate every column of `I` up to `(1 + p) √t` ((13.38)).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace QD.M8Corner

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A vector annihilating the top `p` eigenvectors has a small image. -/
lemma sum_normSq_mulVec_le_of_frame {n k p : Type*} [Fintype n] [Fintype k] [Fintype p] [DecidableEq n] [DecidableEq k]
    (Ψ : Matrix p n ℂ) (W : Matrix n k ℂ) (lam : k → ℝ) (hW : W * Wᴴ = 1)
    (hB : Ψᴴ * Ψ = W * Matrix.diagonal (fun i => (lam i : ℂ)) * Wᴴ) {t : ℝ} (v : n → ℂ)
    (h : ∀ i, (Wᴴ *ᵥ v) i = 0 ∨ lam i ≤ t) :
    ∑ r, ‖(Ψ *ᵥ v) r‖ ^ 2 ≤ t * ∑ a, ‖v a‖ ^ 2 := by
  have hiso : ∑ i, ‖(Wᴴ *ᵥ v) i‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
    sum_normSq_mulVec Wᴴ (by rw [Matrix.conjTranspose_conjTranspose, hW]) v
  have h1 : ((∑ r, ‖(Ψ *ᵥ v) r‖ ^ 2 : ℝ) : ℂ) = ((∑ i, lam i * ‖(Wᴴ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    set u := Wᴴ *ᵥ v with hu
    have h2 : star (Ψ *ᵥ v) ⬝ᵥ (Ψ *ᵥ v) = star u ⬝ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ u) := by
      have h3 : star u = star v ᵥ* W := by
        rw [hu, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hB, h3, hu,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        Matrix.mul_assoc]
    rw [star_dotProduct_self] at h2
    rw [h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Matrix.mulVec_diagonal, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul' (u i)]
    ring
  rw [Complex.ofReal_inj.1 h1, ← hiso, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases h i with h0 | h0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)

/-- If no `p + 1` column isometry works, the eigenvalues of `Ψᴴ Ψ` beyond the first `p` are below `t`. -/
lemma exists_frame_tail {n p : ℕ} {P : Type*} [Fintype P] (Ψ : Matrix P (Fin n) ℂ) (hp : p + 1 ≤ n) (t : ℝ)
    (h : ¬ ∃ V : Matrix (Fin n) (Fin (p + 1)) ℂ, Vᴴ * V = 1 ∧
      (Vᴴ * (Ψᴴ * Ψ) * V - (t : ℂ) • 1).PosSemidef) :
    ∃ (W : Matrix (Fin n) (Fin (Fintype.card (Fin n))) ℂ) (lam : Fin (Fintype.card (Fin n)) → ℝ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ Ψᴴ * Ψ = W * Matrix.diagonal (fun i => (lam i : ℂ)) * Wᴴ ∧
      ∀ i : Fin (Fintype.card (Fin n)), p ≤ i.val → lam i ≤ t := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self Ψ
  obtain ⟨W, hW1, hW2, hW3⟩ := QD.Lib.EigFrame.exists_sorted_frame hA
  refine ⟨W, hA.eigenvalues₀, hW1, hW2, hW3, fun i hi => ?_⟩
  by_contra hc
  push Not at hc
  have hk : p + 1 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  set f : Fin (p + 1) → Fin (Fintype.card (Fin n)) := Fin.castLE hk with hf
  have hfi : Function.Injective f := Fin.castLE_injective hk
  refine h ⟨W.submatrix id f, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hW1,
      Matrix.submatrix_one _ hfi]
  have e : (W.submatrix id f)ᴴ * (Ψᴴ * Ψ) * W.submatrix id f =
      Matrix.diagonal fun j => (hA.eigenvalues₀ (f j) : ℂ) := by
    have e1 : Wᴴ * (Ψᴴ * Ψ) * W = Matrix.diagonal fun i => (hA.eigenvalues₀ i : ℂ) := by
      conv_lhs => rw [hW3]
      simp only [Matrix.mul_assoc, hW1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hW1, Matrix.one_mul]
    have e2 : (W.submatrix id f)ᴴ * (Ψᴴ * Ψ) * W.submatrix id f = (Wᴴ * (Ψᴴ * Ψ) * W).submatrix f f := by
      rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
        Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.conjTranspose_submatrix]
    rw [e2, e1, Matrix.submatrix_diagonal _ _ hfi]
    rfl
  rw [e, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro j
  have h1 : hA.eigenvalues₀ i ≤ hA.eigenvalues₀ (f j) := by
    refine hA.eigenvalues₀_antitone (Fin.le_def.2 ?_)
    rw [hf, Fin.val_castLE]
    omega
  rw [← Complex.ofReal_sub, Complex.zero_le_real]
  linarith

/-- The pivot list in `Fin n` coordinates, from a maximal minor. -/
lemma exists_pivot_fin (maxmin : QD.M8MaxminorClaim.Stmt) {n p : ℕ} {P : Type*} [Fintype P]
    (Ψ : Matrix P (Fin n) ℂ) (hp : p + 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (h : ¬ ∃ V : Matrix (Fin n) (Fin (p + 1)) ℂ, Vᴴ * V = 1 ∧
      (Vᴴ * (Ψᴴ * Ψ) * V - (t : ℂ) • 1).PosSemidef) :
    ∃ s : Fin p → Fin n, Function.Injective s ∧ ∀ a, ∃ d : Fin p → ℂ,
      ∑ r, ‖(Ψ *ᵥ (Pi.single a 1 - ∑ j, d j • Pi.single (s j) 1)) r‖ ^ 2 ≤ (1 + p) ^ 2 * t := by
  obtain ⟨W, lam, hW1, hW2, hW3, hlam⟩ := exists_frame_tail Ψ hp t h
  have hk : p ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  set f : Fin p → Fin (Fintype.card (Fin n)) := Fin.castLE hk with hf
  set Vp : Matrix (Fin n) (Fin p) ℂ := W.submatrix id f with hVp
  have hV : Vpᴴ * Vp = 1 := by
    rw [hVp, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hW1,
      Matrix.submatrix_one _ (Fin.castLE_injective hk)]
  obtain ⟨⟨s, hs, hmax⟩, hall⟩ := maxmin n p Vp hV
  obtain ⟨hu, hent, -⟩ := hall s hs hmax
  set C := Vp * (Vp.submatrix s id)⁻¹ with hC
  have hVC : Vp = C * Vp.submatrix s id := by
    rw [hC, Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  refine ⟨s, hs, fun a => ⟨fun j => conj (C a j), ?_⟩⟩
  set v : Fin n → ℂ := Pi.single a 1 - ∑ j, conj (C a j) • Pi.single (s j) 1 with hv
  have hort : ∀ i, (Wᴴ *ᵥ v) i = 0 ∨ lam i ≤ t := by
    intro i
    by_cases hi : p ≤ i.val
    · exact Or.inr (hlam i hi)
    left
    set i' : Fin p := ⟨i.val, by omega⟩ with hi'
    have hfi : f i' = i := Fin.ext rfl
    have h1 : Vp a i' = ∑ j, C a j * Vp (s j) i' := by
      conv_lhs => rw [hVC]
      rfl
    have h2 : (Wᴴ *ᵥ v) i = conj (W a i) - ∑ j, conj (C a j) * conj (W (s j) i) := by
      rw [hv, Matrix.mulVec_sub, Matrix.mulVec_sum, Pi.sub_apply, Finset.sum_apply]
      congr 1
      · rw [Matrix.mulVec_single_one]
        rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul]
        rfl
    have h3 : W a i = ∑ j, C a j * W (s j) i := by
      simpa only [hVp, Matrix.submatrix_apply, id_eq, hfi] using h1
    rw [h2, h3, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  have hnorm : ∑ b, ‖v b‖ ^ 2 ≤ (1 + p) ^ 2 := by
    have h1 : ‖WithLp.toLp 2 v‖ ≤ 1 + p := by
      have e : WithLp.toLp 2 v = EuclideanSpace.single a (1 : ℂ) -
          ∑ j, conj (C a j) • EuclideanSpace.single (s j) (1 : ℂ) := by
        rw [hv, WithLp.toLp_sub, WithLp.toLp_sum]
        rfl
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (by simp) ((norm_sum_le _ _).trans ?_))
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => ?_).trans (by simp)
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, RCLike.norm_conj]
      exact hent a j
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [EuclideanSpace.norm_sq_eq] at h2
  refine (sum_normSq_mulVec_le_of_frame Ψ W lam hW2 hW3 v hort).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm ht

/-- **Step 1, (13.38)**: the pivot list in the coordinates `I`. -/
lemma exists_pivot_list (maxmin : QD.M8MaxminorClaim.Stmt) (Φ : Matrix N N ℂ) (I : Finset N) (p : ℕ)
    (hp : p + 1 ≤ I.card) {t : ℝ} (ht : 0 ≤ t)
    (h : ¬ ∃ V : Matrix N (Fin (p + 1)) ℂ, (∀ r j, r ∉ I → V r j = 0) ∧ Vᴴ * V = 1 ∧
      (Vᴴ * (Φᴴ * Φ) * V - (t : ℂ) • 1).PosSemidef) :
    ∃ E : Fin p → N, Function.Injective E ∧ (∀ j, E j ∈ I) ∧ ∀ i ∈ I, ∃ d : Fin p → ℂ,
      ∑ r, ‖Φ r i - ∑ j, Φ r (E j) * d j‖ ^ 2 ≤ (1 + p) ^ 2 * t := by
  set e : Fin I.card ≃ I := I.equivFin.symm with he
  set ι : Fin I.card → N := fun a => (e a).1 with hι
  have hιi : Function.Injective ι := Subtype.val_injective.comp e.injective
  set Sm : Matrix N (Fin I.card) ℂ := (1 : Matrix N N ℂ).submatrix id ι with hSm
  have hΨ : Φ * Sm = Φ.submatrix id ι := by
    rw [hSm]
    ext r a
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hSS : Smᴴ * Sm = 1 := by
    rw [hSm, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.submatrix_one _ hιi]
  have hΨi : ¬ ∃ V : Matrix (Fin I.card) (Fin (p + 1)) ℂ, Vᴴ * V = 1 ∧
      (Vᴴ * ((Φ.submatrix id ι)ᴴ * Φ.submatrix id ι) * V - (t : ℂ) • 1).PosSemidef := by
    rintro ⟨V, hV1, hV2⟩
    refine h ⟨Sm * V, fun r j hr => ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : r ≠ ι a := fun hc => hr (hc ▸ (e a).2)
      simp [hSm, this]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Smᴴ, hSS, Matrix.one_mul, hV1]
    · rw [← hΨ] at hV2
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hV2
  obtain ⟨s, hs, hres⟩ := exists_pivot_fin maxmin (Φ.submatrix id ι) hp ht hΨi
  refine ⟨ι ∘ s, hιi.comp hs, fun j => (e (s j)).2, fun i hi => ?_⟩
  obtain ⟨d, hd⟩ := hres (e.symm ⟨i, hi⟩)
  refine ⟨d, le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) hd⟩
  have h1 : ι (e.symm ⟨i, hi⟩) = i := by simp [hι]
  congr 2
  rw [Matrix.mulVec_sub, Matrix.mulVec_sum, Pi.sub_apply, Finset.sum_apply, Matrix.mulVec_single_one]
  congr 1
  · rw [Matrix.col_apply, Matrix.submatrix_apply, h1, id_eq]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, mul_comm]
    rfl

/-- The `p` independent columns `Φ_{·E}` as an isometry times an invertible matrix, the range of `P'`. -/
lemma exists_isometry_factor {p : ℕ} (Φ : Matrix N N ℂ) (hΦ : IsUnit Φ) (E : Fin p → N) (hE : Function.Injective E) :
    ∃ (U : Matrix N (Fin p) ℂ) (R : Matrix (Fin p) (Fin p) ℂ), Uᴴ * U = 1 ∧ IsUnit R ∧
      Φ.submatrix id E = U * R := by
  set B := Φ.submatrix id E with hB
  have hBe : B = Φ * (1 : Matrix N N ℂ).submatrix id E := by
    ext r a
    simp [hB, Matrix.mul_apply, Matrix.one_apply]
  have hinj : Function.Injective B.mulVec := by
    have h2 : Function.LeftInverse ((1 : Matrix N N ℂ).submatrix E id).mulVec
        ((1 : Matrix N N ℂ).submatrix id E).mulVec := by
      intro x
      rw [Matrix.mulVec_mulVec, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
        Matrix.submatrix_one _ hE, Matrix.one_mulVec]
    intro x y hxy
    refine h2.injective (Matrix.mulVec_injective_iff_isUnit.2 hΦ ?_)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hBe]
  have hW : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hinj
  obtain ⟨hP, -, -, hQP, hPQ, hPWP⟩ := QD.Lib.M8Shared.cfc_sqrt_facts hW
  set P := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Bᴴ * B) with hPdef
  set Q := cfc Real.sqrt (Bᴴ * B) with hQdef
  refine ⟨B * P, Q, ?_, IsUnit.of_mul_eq_one P hQP, ?_⟩
  · rw [Matrix.conjTranspose_mul, hP]
    simpa only [Matrix.mul_assoc] using hPWP
  · rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]

end QD.M8Corner
