module

public import QD.Defs.M8.Insertion
public import QD.Lib.M8Shared
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Library: the truncated parts of the inserted correction (proof of Lemma 13.6)

A truncated part `ι_Q Ψ_Q^{-1/2} T_θ(Ψ_Q^{1/2} Y_Q Ψ_Q^{1/2}) Ψ_Q^{-1/2} ι_Q^*` of a box is Hermitian and supported on the
orbitals of the box (`truncatedPart_facts`), with its closure: the coordinate embedding `boxIncl` of a box (`boxEmbed_eq`,
`orbProjSet_mul_boxIncl`) and the facts of the spectral truncation (`spectralTruncate_facts`,
`sum_norm_sq_eq_sum_eigenvalues_sq`); and `mem_layerEnlarge_bounds` (a point of a box enlarged by one layer is within one of the
box in every coordinate).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
open QD.Lib.M8Shared

namespace QD.Lib.TruncatedPart

section Boxes

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The coordinate embedding `ι_Q` of the orbitals of the sites in `Q`. -/
noncomputable def boxIncl (M : ℕ) (Λ Q : Finset (Fin 3 → ℤ)) : Matrix (Λ × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ :=
  (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).submatrix id fun q => (q.1.1, q.2)

lemma boxEmbed_eq (Q : Finset (Fin 3 → ℤ)) (B : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ) :
    M8.boxEmbed Q B = boxIncl M Λ Q * B * (boxIncl M Λ Q)ᴴ := by
  have h1 : ∀ (p : Λ × Fin M) (hp : p.1.1 ∈ Q) (r : M8.BoxSites Λ Q × Fin M),
      boxIncl M Λ Q p r = if r = (⟨p.1, hp⟩, p.2) then 1 else 0 := by
    intro p hp r
    rw [boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩ rfl rfl
    change p = (r.1.1, r.2) at h
    subst h
    rfl
  have h0 : ∀ (p : Λ × Fin M), p.1.1 ∉ Q → ∀ r : M8.BoxSites Λ Q × Fin M, boxIncl M Λ Q p r = 0 := by
    intro p hp r
    rw [boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
    refine ite_eq_right fun h => hp ?_
    change p = (r.1.1, r.2) at h
    rw [h]
    exact r.1.2
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, M8.boxEmbed]
  by_cases hq : q.1.1 ∈ Q
  · simp only [h1 q hq, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.mul_apply]
    by_cases hp : p.1.1 ∈ Q
    · simp only [hp, hq, dite_true, h1 p hp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hp, dite_false, h0 p hp, zero_mul, Finset.sum_const_zero]
  · simp only [h0 q hq, star_zero, mul_zero, Finset.sum_const_zero, hq, dite_false, dite_eq_ite, ite_self]

lemma orbProjSet_mul_boxIncl (Q : Finset (Fin 3 → ℤ)) : orbProjSet M Q * boxIncl M Λ Q = boxIncl M Λ Q := by
  ext p r
  rw [orbProjSet, Matrix.diagonal_mul, boxIncl, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : p = (r.1.1, r.2)
  · have hp : p.1.1 ∈ Q := by
      rw [h]
      exact r.1.2
    rw [ite_eq_left hp, one_mul]
  · rw [ite_eq_right (show ¬id p = (r.1.1, r.2) from h), mul_zero]

/-- A point of the box enlarged by one layer is within one of the box in every coordinate. -/
lemma mem_layerEnlarge_bounds {lo hi x : Fin 3 → ℤ} (hx : x ∈ M8.layerEnlarge Λ (box lo hi)) (c : Fin 3) :
    lo c - 1 ≤ x c ∧ x c ≤ hi c + 1 := by
  rw [M8.layerEnlarge, Finset.mem_filter] at hx
  obtain ⟨-, y, hy, hxy⟩ := hx
  rw [box, Finset.mem_Icc] at hy
  have h1 : (x c - y c).natAbs ≤ 1 := (Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ c)).trans hxy
  have h2 : lo c ≤ y c := hy.1 c
  have h3 : y c ≤ hi c := hy.2 c
  omega

end Boxes

section Truncate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the squares of the entries of a Hermitian matrix is the sum of the squares of its eigenvalues. -/
lemma sum_norm_sq_eq_sum_eigenvalues_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ∑ i, hA.eigenvalues i ^ 2 := by
  have h1 : (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Complex.conj_mul' _
  have h2 : (Aᴴ * A).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary with hφ
    set d : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hd
    have hsp : A = φ d := hA.spectral_theorem
    have htr : ∀ X : Matrix n n ℂ, (φ X).trace = X.trace := fun X => by
      rw [hφ, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    have e : Aᴴ * A = φ (d * d) := by rw [hA.eq, map_mul, ← hsp]
    rw [e, htr, hd, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  exact_mod_cast h1.symm.trans h2

/-- The truncation at level `θ` has norm at most `θ`, is Hermitian, and the discarded part of a Hermitian matrix has rank at most
`θ^{-2}` times the sum of the squares of its entries. -/
lemma spectralTruncate_facts {A : Matrix n n ℂ} (hA : A.IsHermitian) {θ : ℝ} (hθ : 0 ≤ θ) :
    (M8.spectralTruncate θ A)ᴴ = M8.spectralTruncate θ A ∧ ‖M8.spectralTruncate θ A‖ ≤ θ ∧
      θ ^ 2 * ((A - M8.spectralTruncate θ A).rank : ℝ) ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  set f : ℝ → ℝ := fun t => if |t| ≤ θ then t else 0 with hf
  have hT : M8.spectralTruncate θ A = cfc f A := rfl
  rw [hT]
  refine ⟨cfc_predicate f A, norm_cfc_le hθ fun x _ => ?_, ?_⟩
  · rw [hf, Real.norm_eq_abs]
    dsimp only
    split_ifs with h
    · exact h
    · rwa [abs_zero]
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary with hφ
  set w : n → ℂ := fun i => ((hA.eigenvalues i - f (hA.eigenvalues i) : ℝ) : ℂ) with hw
  have h1 : A - cfc f A = φ (Matrix.diagonal w) := by
    have h2 : cfc f A = φ (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)) := by
      rw [hA.cfc_eq]
      rfl
    have h3 : A = φ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
    have h4 : A - cfc f A = φ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) -
        Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)) := by
      rw [map_sub, ← h3, ← h2]
    rw [h4, Matrix.diagonal_sub]
    congr 2
    funext i
    simp [hw]
  have h2 : (A - cfc f A).rank ≤ Fintype.card {i // w i ≠ 0} := by
    rw [h1, hφ, Unitary.conjStarAlgAut_apply, ← Matrix.rank_diagonal w]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h3 : ∀ i, w i ≠ 0 → θ ^ 2 ≤ hA.eigenvalues i ^ 2 := by
    intro i hi
    have h4 : ¬ |hA.eigenvalues i| ≤ θ := fun h => hi (by
      rw [hw]
      simp only [hf, ite_eq_left h, sub_self, Complex.ofReal_zero])
    rw [← sq_abs (hA.eigenvalues i)]
    exact pow_le_pow_left₀ hθ (le_of_lt (not_le.1 h4)) 2
  rw [sum_norm_sq_eq_sum_eigenvalues_sq hA]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) (sq_nonneg θ)) ?_
  rw [Fintype.card_subtype]
  have h5 : θ ^ 2 * ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) =
      ∑ _i ∈ Finset.univ.filter (fun i => w i ≠ 0), θ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h5]
  refine (Finset.sum_le_sum fun i hi => h3 i (Finset.mem_filter.1 hi).2).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _


end Truncate

section Parts

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A truncated part of a box is Hermitian and supported on the orbitals of the box. -/
lemma truncatedPart_facts (Q : Finset (Fin 3 → ℤ)) {W Y : Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ}
    (hW : W.PosDef) (hY : Y.IsHermitian) {θ : ℝ} (hθ : 0 ≤ θ) :
    (M8.boxEmbed Q (M8.truncatedBoxPart θ W Y)).IsHermitian ∧
      orbProjSet M Q * M8.boxEmbed Q (M8.truncatedBoxPart θ W Y) * orbProjSet M Q =
        M8.boxEmbed Q (M8.truncatedBoxPart θ W Y) := by
  obtain ⟨hPH, hRH, -, -, -, -⟩ := cfc_sqrt_facts hW
  have hA : (cfc Real.sqrt W * Y * cfc Real.sqrt W).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose (cfc Real.sqrt W) hY
    rwa [hRH] at h
  have hC : (M8.truncatedBoxPart θ W Y).IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) W)
      (show (M8.spectralTruncate θ (cfc Real.sqrt W * Y * cfc Real.sqrt W)).IsHermitian from
        (spectralTruncate_facts hA hθ).1)
    rwa [hPH] at h
  have h1 := orbProjSet_mul_boxIncl (M := M) (Λ := Λ) Q
  have h2 : (boxIncl M Λ Q)ᴴ * orbProjSet M Q = (boxIncl M Λ Q)ᴴ := by
    have h3 : (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbProjSet M Q := by
      rw [orbProjSet, Matrix.diagonal_conjTranspose]
      congr 1
      funext p
      rw [Pi.star_apply]
      split_ifs <;> simp
    have h := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, h3] at h
  rw [boxEmbed_eq]
  refine ⟨Matrix.isHermitian_mul_mul_conjTranspose _ hC, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (boxIncl M Λ Q)ᴴ, h2]

end Parts

end QD.Lib.TruncatedPart
