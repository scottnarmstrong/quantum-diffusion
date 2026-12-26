module

public import QD.Statements.M8.M8MaxminorClaim
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# `M8MaxminorClaim`: rows of an isometry through a maximal minor

proof of Lemma 13.11, proof of Lemma 13.14. An isometry has full column rank, so some `r` rows are independent; for a choice of
rows with
a minor of largest modulus, Cramer's rule bounds every coefficient by one.
-/

public section

open scoped Matrix

namespace QD.M8MaxminorClaim

variable {N r : ℕ} {V : Matrix (Fin N) (Fin r) ℂ}

/-- An isometry has a nonzero minor of full size. -/
lemma exists_det_ne_zero (hV : Vᴴ * V = 1) :
    ∃ s : Fin r → Fin N, Function.Injective s ∧ (V.submatrix s id).det ≠ 0 := by
  have hrank : V.rank = r := by
    refine le_antisymm V.rank_le_width ?_
    have h := Matrix.rank_mul_le_right Vᴴ V
    rwa [hV, Matrix.rank_one, Fintype.card_fin] at h
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range V.row)) = r := by
    rw [← Matrix.rank_eq_finrank_span_row, hrank]
  obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range V.row)
  choose g hg using hf
  set s : Fin r → Fin N := fun i => g (Fin.cast hfin.symm i) with hs
  have hrow : (V.submatrix s id).row = f ∘ Fin.cast hfin.symm := by
    funext i
    exact hg (Fin.cast hfin.symm i)
  have hli' : LinearIndependent ℂ (V.submatrix s id).row := by
    rw [hrow]
    exact hli.comp _ (Fin.cast_injective _)
  refine ⟨s, fun a b hab => hli'.injective ?_, ?_⟩
  · funext j
    simp [Matrix.row, hab]
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hli')).ne_zero

/-- Cramer's rule: with a maximal minor, every coefficient of a row in the selected rows has modulus at most one. -/
lemma norm_coeff_le {s : Fin r → Fin N} (hdet : (V.submatrix s id).det ≠ 0)
    (hmax : ∀ t : Fin r → Fin N, Function.Injective t → ‖(V.submatrix t id).det‖ ≤ ‖(V.submatrix s id).det‖)
    (i : Fin N) (j : Fin r) : ‖(V * (V.submatrix s id)⁻¹) i j‖ ≤ 1 := by
  set S := V.submatrix s id with hS
  set W := V * S⁻¹ with hW
  have hWS : W * S = V := by
    rw [hW, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
  have hrow : V i = ∑ k, W i k • S k := by
    funext l
    conv_lhs => rw [← hWS]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hupd : S.updateRow j (V i) = V.submatrix (Function.update s j i) id := by
    ext a l
    rcases eq_or_ne a j with rfl | h
    · simp
    · simp [h, hS]
  have hc : (V.submatrix (Function.update s j i) id).det = W i j * S.det := by
    rw [← hupd, hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  have hle : ‖(V.submatrix (Function.update s j i) id).det‖ ≤ ‖S.det‖ := by
    by_cases hinj : Function.Injective (Function.update s j i)
    · exact hmax _ hinj
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hinj
      have h0 : (V.submatrix (Function.update s j i) id).det = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun l => by simp [hab])
      rw [h0, norm_zero]
      exact norm_nonneg _
  rw [hc, norm_mul] at hle
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hdet)

/-- `M8MaxminorClaim`, proof of Lemma 13.11, proof of Lemma 13.14. -/
theorem proof : QD.M8MaxminorClaim.Stmt := by
  intro N r V hV
  obtain ⟨s₀, hs₀, hd₀⟩ := exists_det_ne_zero hV
  constructor
  · classical
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun t : Fin r → Fin N => Function.Injective t)
      (fun t => ‖(V.submatrix t id).det‖) ⟨s₀, by simpa using hs₀⟩
    exact ⟨s, (Finset.mem_filter.1 hs).2, fun t ht => hmax t (by simpa using ht)⟩
  · intro s hs hmax
    have hdet : (V.submatrix s id).det ≠ 0 :=
      norm_pos_iff.1 ((norm_pos_iff.2 hd₀).trans_le (hmax s₀ hs₀))
    have hu : IsUnit (V.submatrix s id) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    refine ⟨hu, norm_coeff_le hdet hmax, ?_⟩
    set W := V * (V.submatrix s id)⁻¹ with hW
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    set y : Fin r → ℂ := (V.submatrix s id)⁻¹ *ᵥ x.ofLp with hy
    have hiso : ∑ j, ‖y j‖ ^ 2 = ∑ i, ‖(W *ᵥ x.ofLp) i‖ ^ 2 := by
      have h1 : W *ᵥ x.ofLp = V *ᵥ y := by rw [hy, hW, Matrix.mulVec_mulVec]
      have h2 : star (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = star y ⬝ᵥ y := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      have h3 : ∀ {n : ℕ} (v : Fin n → ℂ), star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        intro n v
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      rw [h3, h3] at h2
      rw [h1]
      exact_mod_cast h2.symm
    have hrow : ∀ i, ‖(W *ᵥ x.ofLp) i‖ ^ 2 ≤ (r : ℝ) * ∑ j, ‖x.ofLp j‖ ^ 2 := by
      intro i
      have h1 : ‖(W *ᵥ x.ofLp) i‖ ≤ ∑ j, ‖x.ofLp j‖ := by
        change ‖∑ j, W i j * x.ofLp j‖ ≤ _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le hdet hmax i j)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖x.ofLp j‖)
      rwa [Finset.card_univ, Fintype.card_fin] at h2
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V.submatrix s id)⁻¹ x‖ ^ 2 ≤ (Real.sqrt ((N : ℝ) * r) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have e : ∀ j, (Matrix.toEuclideanCLM (𝕜 := ℂ) (V.submatrix s id)⁻¹ x).ofLp j = y j := by
        intro j
        rw [Matrix.ofLp_toEuclideanCLM]
      simp only [e]
      rw [hiso]
      refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

end QD.M8MaxminorClaim
