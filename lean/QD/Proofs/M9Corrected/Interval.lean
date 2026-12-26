module

public import QD.Defs.M9.Replacement
public import QD.Lib.LongRun
public import QD.Lib.M8TailShared
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.RangeOne

/-!
# The corrected matrix as a Brownian interval

proof of Lemma 14.16: "Choose `V` by Lemma 14.6 … Conditionally on the input, use Proposition 11.1 for the corrected matrix on
the same increments up to `s_J`." The correction is a measurable function of
`H^Λ_{s_{J_-}}`; to make the corrected matrix Hermitian and of range one for every `ω`, the selected matrix is replaced by its
Hermitian range-one part `herm1`, which agrees with it wherever it is a correction.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Hermitian part of a matrix, restricted to the blocks of range one. -/
noncomputable def herm1 (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun u v => if u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1 then (V u v + conj (V v u)) / 2 else 0

lemma isNNBond_symm {x y : Fin 3 → ℤ} (h : IsNNBond x y) : IsNNBond y x := by
  unfold IsNNBond at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma isHermitian_herm1 (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : (herm1 V).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, herm1, herm1]
  have hc : (v.1 = u.1 ∨ IsNNBond v.1.1 u.1.1) ↔ (u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1) :=
    ⟨fun h => h.imp Eq.symm isNNBond_symm, fun h => h.imp Eq.symm isNNBond_symm⟩
  by_cases h : u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, star_div₀, star_add]
    change (conj (V v u) + conj (conj (V u v))) / conj 2 = _
    rw [Complex.conj_conj, map_ofNat, add_comm]
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h, star_zero]

lemma isRangeOne_herm1 (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : IsRangeOne (herm1 V) := by
  intro x y hxy hnn
  ext i j
  change herm1 V (x, i) (y, j) = 0
  rw [herm1, ite_eq_right (by rintro (h | h) <;> contradiction)]

lemma herm1_eq {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : V.IsHermitian) (hR : IsRangeOne V) : herm1 V = V := by
  ext u v
  rw [herm1]
  by_cases h : u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1
  · rw [ite_eq_left h]
    have := hH.apply u v
    change conj (V v u) = V u v at this
    rw [this]
    ring
  · rw [ite_eq_right h]
    push Not at h
    have := congrFun (congrFun (hR u.1 v.1 h.1 h.2) u.2) v.2
    exact this.symm

lemma measurable_herm1 : Measurable (herm1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → _) := by
  refine Measurable.of_eval_matrix _ fun u v => ?_
  change Measurable fun V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
    if u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1 then (V u v + conj (V v u)) / 2 else 0
  by_cases h : u.1 = v.1 ∨ IsNNBond u.1.1 v.1.1
  · simp only [h, ite_true]
    have h1 : Measurable fun V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => V u v := Matrix.measurable_apply
    have h2 : Measurable fun V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => V v u := Matrix.measurable_apply
    exact (h1.add (Complex.continuous_conj.measurable.comp h2)).div_const _
  · simp only [h, ite_false]
    exact measurable_const

lemma isRangeOne_sub {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : IsRangeOne A) (hB : IsRangeOne B) :
    IsRangeOne (A - B) := by
  intro x y hxy hnn
  have h1 := hA x y hxy hnn
  have h2 := hB x y hxy hnn
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  change A (x, i) (y, j) = 0 at e1
  change B (x, i) (y, j) = 0 at e2
  change A (x, i) (y, j) - B (x, i) (y, j) = 0
  rw [e1, e2, sub_zero]

/-- **The corrected matrix is a Brownian interval** started at `s_{J_-}`, of range one there. -/
lemma corrected_interval {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : Measurable V) (sJ sF : ℝ≥0) :
    IsBrownianInterval ℱ S W (fun s ω => hermitianBM S W s ω - V (hermitianBM S W sJ ω)) sJ sF ∨
      ¬ ∀ H, (V H).IsHermitian := by
  by_cases hH : ∀ H, (V H).IsHermitian
  · left
    refine ⟨?_, fun ω => ?_, fun s _ _ ω => ?_⟩
    · let : MeasurableSpace Ω := ℱ sJ
      have h1 := QD.Lib.LongRun.measurable_hermitianBM hW S sJ
      have h2 := hV.comp h1
      refine Measurable.of_eval_matrix _ fun u v => ?_
      change Measurable fun ω => hermitianBM S W sJ ω u v - V (hermitianBM S W sJ ω) u v
      exact h1.eval_matrix.sub h2.eval_matrix
    · exact (QD.Lib.M8Stretch.isHermitian_hermitianBM S W sJ ω).sub (hH _)
    · dsimp only
      rw [← QD.Lib.M8TailShared.hermitianBM_sub]
      abel
  · exact Or.inr hH

/-- The corrected matrix with the Hermitian range-one part of a measurable selection. -/
lemma herm1_interval {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hV : Measurable V) (sJ sF : ℝ≥0) :
    IsBrownianInterval ℱ S W (fun s ω => hermitianBM S W s ω - herm1 (V (hermitianBM S W sJ ω))) sJ sF ∧
      ∀ ω, IsRangeOne (hermitianBM S W sJ ω - herm1 (V (hermitianBM S W sJ ω))) := by
  refine ⟨?_, fun ω => isRangeOne_sub (QD.Lib.RangeOne.isRangeOne_sum_direction _ _) (isRangeOne_herm1 _)⟩
  rcases corrected_interval hW S (measurable_herm1.comp hV) sJ sF with h | h
  · exact h
  · exact absurd (fun H => isHermitian_herm1 _) h

/-- **The selected matrix is a correction as in (14.7).** -/
lemma isSmallCorrection_of {Bs Jm : ℝ} {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : V.IsHermitian)
    (hR : IsRangeOne V) (A : Finset (Fin 3 → ℤ)) (hA : ∀ x y : Λ × Fin M, V x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A)
    (hcard : (A.card : ℝ) ≤ Jm ^ Bs) (hn : matOpNorm V ≤ 2 * Jm) : IsSmallCorrection Bs Jm V := by
  have hmem : ∀ u v : Λ × Fin M, V u v ≠ 0 → u.1.1 ∈ blockSupport V ∧ v.1.1 ∈ blockSupport V := by
    intro u v huv
    have hb : block V u.1 v.1 ≠ 0 := fun h0 => huv (congrFun (congrFun h0 u.2) v.2)
    constructor
    · exact Finset.mem_image.2 ⟨u.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.1, Or.inl hb⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.1, Or.inr hb⟩, rfl⟩
  have hsub : blockSupport V ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨-, z, hz⟩ := Finset.mem_filter.1 hy
    rcases hz with hz | hz
    · obtain ⟨i, j, hij⟩ : ∃ i j, block V y z i j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hz (funext fun i => funext fun j => h0 i j)
      exact (hA (y, i) (z, j) hij).1
    · obtain ⟨i, j, hij⟩ : ∃ i j, block V z y i j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hz (funext fun i => funext fun j => h0 i j)
      exact (hA (z, i) (y, j) hij).2
  refine ⟨hH, hR, ?_, ?_, hn⟩
  · ext u v
    simp only [orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases huv : V u v = 0
    · rw [huv, mul_zero, zero_mul]
    · obtain ⟨h1, h2⟩ := hmem u v huv
      rw [ite_eq_left h1, ite_eq_left h2, one_mul, mul_one]
  · exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hcard

end QD.M9Corrected
