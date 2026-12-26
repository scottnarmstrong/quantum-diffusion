module

public import QD.Defs.M4.Setting
public import QD.Lib.MatrixNorms

/-!
# Persistence: the input of the continuation keeps range one

Proposition 8.11, Definition 8.2 ((i): no inserted corrections and `(H'_{s_in})_{xy} = 0` for
`|x - y|₁ > 1`) and the proof of Lemma 8.15 ("`H'_s` then has range one"). Every direction `V_ι` lives on a site or on a
nearest-neighbour bond,
so adding Brownian increments to an input of range one keeps range one.
-/

public section

open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The endpoints of an oriented bond `{x, x + eᵢ}` are nearest neighbours, in both orders. -/
lemma isNNBond_add_coordVec (x : Fin 3 → ℤ) (i : Fin 3) :
    IsNNBond x (x + coordVec i) ∧ IsNNBond (x + coordVec i) x := by
  constructor <;>
  · unfold IsNNBond
    simp [coordVec, Pi.single_apply, apply_ite Int.natAbs]

/-- A block of a direction off the diagonal and off the nearest-neighbour bonds vanishes. -/
lemma block_direction_eq_zero (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) {x y : Λ} (hxy : x ≠ y)
    (hnn : ¬ IsNNBond x.1 y.1) : block (direction S ι) x y = 0 := by
  ext i j
  by_contra hne
  have hs := QD.Lib.MatrixNorms.direction_support S ι (x, i) (y, j) hne
  revert hs
  cases ι.root with
  | inl w => exact fun h => hxy (h.1.trans h.2.symm)
  | inr β =>
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · apply hnn
      rw [show x = β.1.1 from h1, show y = β.upper from h2]
      exact (isNNBond_add_coordVec β.1.1.1 β.1.2).1
    · apply hnn
      rw [show x = β.upper from h1, show y = β.1.1 from h2]
      exact (isNNBond_add_coordVec β.1.1.1 β.1.2).2

/-- **Range one is kept** by adding a combination of the directions. -/
lemma isRangeOne_add_sum {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsRangeOne H) (S : Matrix Λ Λ ℝ)
    (w : CubeDirection Λ M → ℂ) : IsRangeOne (H + ∑ ι, w ι • direction S ι) := by
  intro x y hxy hnn
  have h0 := hH x y hxy hnn
  ext i j
  have hb : ∀ ι, direction S ι (x, i) (y, j) = 0 := fun ι => by
    have := congrFun (congrFun (block_direction_eq_zero S ι hxy hnn) i) j
    simpa [block] using this
  have hHij : H (x, i) (y, j) = 0 := by simpa [block] using congrFun (congrFun h0 i) j
  simp [block, Matrix.add_apply, Matrix.sum_apply, hb, hHij]

/-- **The input path of the continuation has range one** at every time of `[s_in, s_fin]`. -/
lemma isRangeOne_input_path {Ω : Type*} {S : Matrix Λ Λ ℝ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sIn sFin t : ℝ≥0}
    (hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ (∅ : Finset ℝ≥0), ¬ (s < u ∧ u ≤ t)) → ∀ ω,
      H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω)
    (ht : sIn ≤ t) (ht' : t ≤ sFin) (ω : Ω) (hin : IsRangeOne (H' sIn ω)) : IsRangeOne (H' t ω) := by
  have e := hrel sIn t le_rfl ht ht' (fun u hu => absurd hu (Finset.notMem_empty u)) ω
  have e' : H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      (((W ι.toLattice t ω : ℝ) : ℂ) - ((W ι.toLattice sIn ω : ℝ) : ℂ)) • direction S ι := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    unfold hermitianBM at e
    rw [← sub_eq_iff_eq_add']
    exact sub_eq_sub_iff_sub_eq_sub.1 e
  rw [e']
  exact isRangeOne_add_sum hin S _

end QD.Persist
