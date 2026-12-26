module

public import QD.Defs.M5.Linear
public import QD.Lib.SchattenNorm
public import QD.Lib.EigFrame
public import QD.Lib.DiagonalCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Library: counting eigenvalues through orthonormal frames

The min-max principle in the two directions: an isometry `V` with `q` columns on which the form of a Hermitian `A` is at
least `t` gives at least `q` eigenvalues `≥ t` (`count_of_isometry`, with `form_diag_sub`, moved unchanged from the proof of
`M9CountstepClaim`, `Proofs/M9CountstepClaim/MinMax.lean`), and at least `q` eigenvalues `≥ t` give `q` orthonormal
eigenvectors
with eigenvalues `≥ t` (`exists_frame_of_count`, with `eigDesc_succ_eq` and `eigCountAtLeast_le_card`, moved unchanged from the
proof of Proposition 9.2, `Proofs/M5Directions/Eig.lean`). Moved for Lemma 19.6 (the originals stay).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.CountFrames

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

section Frames

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma eigDesc_succ_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : ℕ) (hj : j < Fintype.card n) :
    eigDesc A (j + 1) = hA.eigenvalues₀ ⟨j, hj⟩ := by
  rw [eigDesc, dite_eq_left ⟨hA, by omega, by omega⟩]
  rfl

lemma eigCountAtLeast_le_card (A : Matrix n n ℂ) (t : ℝ) : eigCountAtLeast A t ≤ Fintype.card n := by
  classical
  unfold eigCountAtLeast
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- At least `q` eigenvalues `≥ t` of a Hermitian matrix: `q` orthonormal eigenvectors with eigenvalues `≥ t`. -/
lemma exists_frame_of_count {A : Matrix n n ℂ} (hA : A.IsHermitian) {t : ℝ} {q : ℕ} (hq : q ≤ eigCountAtLeast A t) :
    ∃ V : Matrix n (Fin q) ℂ, Vᴴ * V = 1 ∧ ∃ d : Fin q → ℝ, (∀ i, t ≤ d i) ∧
      A * V = V * Matrix.diagonal (fun i => (d i : ℂ)) := by
  classical
  have hqn : q ≤ Fintype.card n := hq.trans (eigCountAtLeast_le_card A t)
  obtain ⟨W, hW1, -, hWA⟩ := QD.Lib.EigFrame.exists_sorted_frame hA
  -- the indices below `q` all carry eigenvalues `≥ t`
  have hlow : ∀ k : Fin (Fintype.card n), k.1 < q → t ≤ hA.eigenvalues₀ k := by
    intro k hk
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.range (Fintype.card n)).filter (fun j => t ≤ eigDesc A (j + 1)) ⊆ Finset.range k.1 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      by_contra hjk
      push Not at hjk
      have h1 := hj.2
      rw [eigDesc_succ_eq hA j hj.1] at h1
      have h2 := hA.eigenvalues₀_antitone (show k ≤ ⟨j, hj.1⟩ from Fin.mk_le_mk.2 hjk)
      linarith
    have := (Finset.card_le_card hsub).trans (Finset.card_range _).le
    unfold eigCountAtLeast at hq
    omega
  refine ⟨W.submatrix id (Fin.castLE hqn), ?_, fun i => hA.eigenvalues₀ (Fin.castLE hqn i), fun i => hlow _ i.2, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hW1,
      Matrix.submatrix_one _ (Fin.castLE_injective hqn)]
  · have hAW : A * W = W * Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) := by
      conv_lhs => rw [hWA]
      simp only [Matrix.mul_assoc, hW1, Matrix.mul_one]
    ext a i
    have h := congrFun (congrFun hAW a) (Fin.castLE hqn i)
    rw [Matrix.mul_diagonal] at h
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply] using h

end Frames

end QD.Lib.CountFrames
