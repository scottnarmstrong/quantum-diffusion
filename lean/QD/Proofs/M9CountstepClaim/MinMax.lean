module

public import QD.Defs.M5.Linear
public import QD.Lib.SchattenNorm
public import QD.Lib.EigFrame
public import QD.Lib.DiagonalCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# `M9CountstepClaim`: eigenvalue counts and orthonormal frames

The two directions of the min-max principle used in the count (proof of Proposition 14.1): an isometry `V` with `q` columns
on which the
form of a Hermitian `A` is at least `t` (`V^* A V ⪰ t`) gives at least `q` eigenvalues `≥ t` (a dimension count against the
eigenvectors with eigenvalues `< t`), and conversely `q` eigenvalues `≥ t` give such an isometry (the leading eigenvectors).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M9CountstepClaim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of `W^* D W - t` for a diagonal `D` and an isometry `W`. -/
lemma form_diag_sub {q : ℕ} (W : Matrix ι (Fin q) ℂ) (hW : Wᴴ * W = 1) (d : ι → ℝ) (t : ℝ) (y : Fin q → ℂ) :
    star y ⬝ᵥ ((Wᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * W - (t : ℂ) • 1) *ᵥ y) =
      ∑ i, ((d i - t : ℝ) : ℂ) * (star ((W *ᵥ y) i) * (W *ᵥ y) i) := by
  set c := W *ᵥ y with hc
  have hyy : star y ⬝ᵥ y = star c ⬝ᵥ c := by
    rw [hc, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hD : star y ⬝ᵥ ((Wᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * W) *ᵥ y) =
      star c ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ c) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hc]
  rw [Matrix.sub_mulVec, dotProduct_sub, hD, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hyy, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **A frame on which the form is `≥ t` gives as many eigenvalues `≥ t`** (min-max, one direction). -/
lemma count_of_isometry {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {q : ℕ} (V : Matrix ι (Fin q) ℂ) (hV : Vᴴ * V = 1)
    {t : ℝ} (hform : (Vᴴ * A * V - (t : ℂ) • 1).PosSemidef) : q ≤ eigCountAtLeast A t := by
  classical
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set W : Matrix ι (Fin q) ℂ := Uᴴ * V with hWdef
  set S : Finset ι := Finset.univ.filter fun i => t ≤ hA.eigenvalues i with hS
  have hW : Wᴴ * W = 1 := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hU, QD.Lib.SchattenNorm.eigenvectorUnitary_mul_star_self, Matrix.one_mul, hV]
  have hVAV : Vᴴ * A * V = Wᴴ * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * W := by
    conv_lhs => rw [QD.Lib.SchattenNorm.eq_eigenvectorUnitary_mul hA]
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, hU]
  refine le_trans ?_ (QD.Lib.DiagonalCount.card_filter_le_eigCountAtLeast hA t)
  by_contra hlt
  push Not at hlt
  set f : (Fin q → ℂ) →ₗ[ℂ] (S → ℂ) := Matrix.mulVecLin (W.submatrix (Subtype.val : S → ι) id) with hf
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_coe]
    exact hlt)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hker
  set c := W *ᵥ y with hc
  have hcS : ∀ i ∈ S, c i = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.1 hy) ⟨i, hi⟩
    rw [hf, Matrix.mulVecLin_apply] at this
    simpa [Matrix.mulVec, dotProduct, hc] using this
  have hterm : ∀ i, ((hA.eigenvalues i - t) * ‖c i‖ ^ 2 : ℝ) ≤ 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [hcS i hi, norm_zero]
      simp
    · have : hA.eigenvalues i < t := by simpa [hS] using hi
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hre := hform.re_dotProduct_nonneg y
  rw [hVAV, form_diag_sub W hW _ t y, ← hc] at hre
  change 0 ≤ (∑ i, ((hA.eigenvalues i - t : ℝ) : ℂ) * (star (c i) * c i)).re at hre
  rw [Complex.re_sum] at hre
  have hsum : ∀ i, (((hA.eigenvalues i - t : ℝ) : ℂ) * (star (c i) * c i)).re = (hA.eigenvalues i - t) * ‖c i‖ ^ 2 := by
    intro i
    rw [Complex.re_ofReal_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [hsum] at hre
  have hzero : ∀ i, (hA.eigenvalues i - t) * ‖c i‖ ^ 2 = 0 := by
    intro i
    have h0 := Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hterm j) |>.1
      (le_antisymm (Finset.sum_nonpos fun j _ => hterm j) hre)
    exact h0 i (Finset.mem_univ _)
  have hc0 : c = 0 := by
    funext i
    by_cases hi : i ∈ S
    · exact hcS i hi
    · have hlt' : hA.eigenvalues i - t ≠ 0 := by
        have : hA.eigenvalues i < t := by simpa [hS] using hi
        linarith
      have := (mul_eq_zero.1 (hzero i)).resolve_left hlt'
      simpa using this
  refine hy0 ?_
  have : Wᴴ *ᵥ c = y := by rw [hc, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  rw [← this, hc0, Matrix.mulVec_zero]

/-- **`q` eigenvalues `≥ t` give a frame of `q` orthonormal vectors on which the form is `≥ t`** (min-max, other direction). -/
lemma isometry_of_count {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {q : ℕ} (hq1 : 1 ≤ q) {t : ℝ}
    (hq : q ≤ eigCountAtLeast A t) :
    ∃ V : Matrix ι (Fin q) ℂ, Vᴴ * V = 1 ∧ (Vᴴ * A * V - (t : ℂ) • 1).PosSemidef := by
  classical
  obtain ⟨hqn, htq⟩ := QD.Lib.DiagonalCount.le_eigDesc_of_count hA hq1 hq
  obtain ⟨F, hF, -, hAF⟩ := QD.Lib.EigFrame.exists_sorted_frame hA
  set E : Matrix (Fin (Fintype.card ι)) (Fin q) ℂ := (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).submatrix id
    (Fin.castLE hqn) with hE
  have hEE : Eᴴ * E = 1 := by
    rw [hE, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, Matrix.submatrix_one _ (Fin.castLE_injective hqn)]
  have hev : ∀ k : Fin q, t ≤ hA.eigenvalues₀ (Fin.castLE hqn k) := by
    intro k
    have hlast : eigDesc A q = hA.eigenvalues₀ ⟨q - 1, by omega⟩ := by
      rw [eigDesc, dite_eq_left ⟨hA, hq1, hqn⟩]
    have hle : (Fin.castLE hqn k : Fin (Fintype.card ι)) ≤ ⟨q - 1, by omega⟩ := by
      simp only [Fin.le_def, Fin.val_castLE]
      have := k.2
      omega
    rw [hlast] at htq
    exact htq.trans (hA.eigenvalues₀_antitone hle)
  refine ⟨F * E, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul, hEE]
  · have h : (F * E)ᴴ * A * (F * E) = Matrix.diagonal fun k : Fin q => (hA.eigenvalues₀ (Fin.castLE hqn k) : ℂ) := by
      have e0 : (F * E)ᴴ * A * (F * E) =
          (F * E)ᴴ * (F * Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) * Fᴴ) * (F * E) := by
        rw [← hAF]
      rw [e0, Matrix.conjTranspose_mul]
      have e1 : Eᴴ * Fᴴ * (F * Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) * Fᴴ) * (F * E) =
          Eᴴ * (Fᴴ * F) * Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) * (Fᴴ * F) * E := by
        simp only [Matrix.mul_assoc]
      rw [e1, hF, Matrix.mul_one, Matrix.mul_one, hE]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, Matrix.diagonal_apply,
        id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        (Fin.castLE_injective hqn).eq_iff]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    rw [h, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun k => ?_
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hev k))

end QD.M9CountstepClaim
