module

public import QD.Defs.M5.Linear
public import QD.Lib.SchattenNorm
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The ordered eigenvalues of a positive semidefinite matrix and `ς`

§9.2: the eigenvalues are nonnegative and decreasing, and the product of the first ones is at most
`ς`. Used by `M5PositiveClaim` and Lemma 9.10.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.PosProducts

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The ordered eigenvalues of `AᴴA` are the squares of those of a positive semidefinite `A`. -/
lemma eigenvalues₀_conjTranspose_mul_self_of_posSemidef (hA : A.PosSemidef) :
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ = fun x => hA.1.eigenvalues₀ x ^ 2 := by
  have h0 : ∀ x, 0 ≤ hA.1.eigenvalues₀ x := fun x => by
    have h := hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) x)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h
  have hanti : Antitone fun x => hA.1.eigenvalues₀ x ^ 2 := fun x y hxy =>
    pow_le_pow_left₀ (h0 y) (hA.1.eigenvalues₀_antitone hxy) 2
  have hsq := QD.Lib.SchattenNorm.mul_self_of_diagonalization (H := A) hA.1.eigenvalues
    (QD.Lib.SchattenNorm.eigenvectorUnitary_star_mul_self hA.1) (QD.Lib.SchattenNorm.eq_eigenvectorUnitary_mul hA.1)
  have hroots : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun x => ((hA.1.eigenvalues₀ x ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hA.1.eq, hsq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, QD.Lib.SchattenNorm.eigenvectorUnitary_star_mul_self hA.1,
      Matrix.one_mul, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    conv_rhs => rw [← Multiset.map_univ_val_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm,
      Multiset.map_map]
    rfl
  rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map,
    Fin.univ_val_map, Multiset.coe_sort]
  refine List.mergeSort_of_pairwise ?_
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

/-- The eigenvalues `λ_j`, `1 ≤ j ≤ card n`, of a positive semidefinite matrix are nonnegative and decreasing. -/
lemma eigDesc_nonneg_antitone (hA : A.PosSemidef) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ Fintype.card n) :
    0 ≤ eigDesc A j ∧ eigDesc A j ≤ eigDesc A i := by
  have hci : A.IsHermitian ∧ 1 ≤ i ∧ i ≤ Fintype.card n := ⟨hA.1, hi, hij.trans hj⟩
  have hcj : A.IsHermitian ∧ 1 ≤ j ∧ j ≤ Fintype.card n := ⟨hA.1, hi.trans hij, hj⟩
  unfold eigDesc
  rw [dite_eq_left hci, dite_eq_left hcj]
  refine ⟨?_, hA.1.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))⟩
  have h := hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨j - 1, by omega⟩)
  rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h

/-- The product of the first `m` eigenvalues of a positive semidefinite matrix is at most `ς`. -/
lemma prod_eigDesc_le_varsigma (hA : A.PosSemidef) {m : ℕ} (hm : m ≤ Fintype.card n) :
    ∏ j ∈ Finset.Icc 1 m, eigDesc A j ≤ varsigma A := by
  set f : ℕ → ℝ := fun j => max 1 (eigDesc A (j + 1)) with hf
  have hval : ∀ x : Fin (Fintype.card n), eigDesc A (x.1 + 1) = hA.1.eigenvalues₀ x := fun x => by
    have h : A.IsHermitian ∧ 1 ≤ x.1 + 1 ∧ x.1 + 1 ≤ Fintype.card n := ⟨hA.1, by omega, by omega⟩
    unfold eigDesc
    rw [dite_eq_left h]
    rfl
  have hς : varsigma A = ∏ j ∈ Finset.range (Fintype.card n), f j := by
    rw [← Fin.prod_univ_eq_prod_range]
    unfold varsigma
    rw [← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h0 : 0 ≤ hA.1.eigenvalues₀ x := hval x ▸ (eigDesc_nonneg_antitone hA (by omega) le_rfl (by omega)).1
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, eigenvalues₀_conjTranspose_mul_self_of_posSemidef hA,
      Real.sqrt_sq h0, hf]
    simp only [hval]
  rw [hς, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  calc ∏ j ∈ Finset.range m, eigDesc A (1 + j) ≤ ∏ j ∈ Finset.range m, f j := by
        refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j _ => ?_
        · have := Finset.mem_range.1 hj
          exact (eigDesc_nonneg_antitone hA (i := 1 + j) (by omega) le_rfl (by omega)).1
        · rw [add_comm]
          exact le_max_right _ _
    _ ≤ ∏ j ∈ Finset.range (Fintype.card n), f j := by
        rw [← Finset.prod_range_mul_prod_Ico f hm]
        exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => zero_le_one.trans (le_max_left _ _))
          (Finset.one_le_prod₀ fun j _ => le_max_left _ _)

end QD.Lib.PosProducts
