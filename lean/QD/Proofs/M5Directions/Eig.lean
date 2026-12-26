module

public import QD.Defs.M5.Linear
public import QD.Statements.Background.CauchyInterlacing
public import QD.Lib.EigFrame
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import QD.Lib.ItoTools

/-!
# Counting eigenvalues through orthonormal frames

The min-max principle in the two directions used for Proposition 9.2: at least `q`
eigenvalues `≥ t` give `q` orthonormal eigenvectors with eigenvalues `≥ t`; conversely `q` orthonormal directions on which the form
is `≥ t` give at least `q` eigenvalues `≥ t` (Cauchy interlacing).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.M5Directions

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

/-- A form `≥ t` on all vectors bounds every ordered eigenvalue from below. -/
lemma le_eigenvalues₀_of_form {B : Matrix n n ℂ} (hB : B.IsHermitian) {t : ℝ}
    (hform : ∀ c : n → ℂ, t * (star c ⬝ᵥ c).re ≤ (star c ⬝ᵥ (B *ᵥ c)).re) (k : Fin (Fintype.card n)) :
    t ≤ hB.eigenvalues₀ k := by
  set i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k with hi
  have hk : hB.eigenvalues₀ k = hB.eigenvalues i := by
    rw [Matrix.IsHermitian.eigenvalues, hi, Equiv.symm_apply_apply]
  set v : n → ℂ := ⇑(hB.eigenvectorBasis i) with hv
  have h1 : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, hv, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hB.eigenvectorBasis.orthonormal.1 i]
    norm_num
  have h2 := hform v
  rw [h1, Complex.one_re, mul_one] at h2
  rw [hk, hB.eigenvalues_eq i]
  exact h2

/-- `q` orthonormal directions on which the form of `A` is `≥ t` give at least `q` eigenvalues `≥ t`. -/
lemma count_of_frame (hI : QD.CauchyInterlacing.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {q : ℕ} (V : Matrix ι (Fin q) ℂ) (hV : Vᴴ * V = 1) {t : ℝ}
    (hform : ∀ c : Fin q → ℂ, t * (star c ⬝ᵥ c).re ≤ (star (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c))).re) :
    q ≤ eigCountAtLeast A t := by
  classical
  rcases Nat.eq_zero_or_pos q with h0 | hq0
  · omega
  have hqn : q ≤ Fintype.card ι := by
    have h1 := Matrix.rank_mul_le_right Vᴴ V
    rw [hV, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans V.rank_le_card_height
  set B := Vᴴ * A * V with hBdef
  have hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hA
  have hBform : ∀ c : Fin q → ℂ, t * (star c ⬝ᵥ c).re ≤ (star c ⬝ᵥ (B *ᵥ c)).re := by
    intro c
    have : star c ⬝ᵥ (B *ᵥ c) = star (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c)) := by
      rw [hBdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec]
    rw [this]
    exact hform c
  have hBq : t ≤ eigDesc B q := by
    have := eigDesc_succ_eq hB (q - 1) (by rw [Fintype.card_fin]; omega)
    rw [show q - 1 + 1 = q by omega] at this
    rw [this]
    exact le_eigenvalues₀_of_form hB hBform _
  have hint := ((hI ι (Fin q) A hA).1 V hV q hq0 (Fintype.card_fin q).ge).2
  have hAq : t ≤ eigDesc A q := hBq.trans hint
  unfold eigCountAtLeast
  refine (Finset.card_range q).symm.le.trans (Finset.card_le_card fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hAq.trans ?_⟩
  rw [eigDesc_succ_eq hA j (by omega)]
  have := eigDesc_succ_eq hA (q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at this
  rw [this]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))

/-! ### Measurability -/

section Meas

variable {X : Type*} [MeasurableSpace X]

/-- The ordered eigenvalues of a measurable family of Hermitian matrices are measurable. -/
lemma measurable_eigDesc {A : X → Matrix n n ℂ} (hm : Measurable A) (hA : ∀ x, (A x).IsHermitian) (j : ℕ) :
    Measurable fun x => eigDesc (A x) j := by
  by_cases hj : 1 ≤ j ∧ j ≤ Fintype.card n
  · have h : (fun x => eigDesc (A x) j) = fun x => (hA x).eigenvalues₀ ⟨j - 1, by omega⟩ := by
      funext x
      rw [eigDesc, dite_eq_left ⟨hA x, hj⟩]
    rw [h]
    exact (measurable_pi_apply _).comp (QD.Lib.EigFrame.measurable_eigenvalues₀ hm hA)
  · have h : (fun x => eigDesc (A x) j) = fun _ => 0 := by
      funext x
      rw [eigDesc, dite_eq_right fun h => hj ⟨h.2.1, h.2.2⟩]
    rw [h]
    exact measurable_const

/-- The number of eigenvalues `≥ t` of a measurable family of Hermitian matrices is measurable. -/
lemma measurable_eigCountAtLeast {A : X → Matrix n n ℂ} (hm : Measurable A) (hA : ∀ x, (A x).IsHermitian) (t : ℝ) :
    Measurable fun x => eigCountAtLeast (A x) t := by
  classical
  have h : (fun x => eigCountAtLeast (A x) t) =
      fun x => ∑ j ∈ Finset.range (Fintype.card n), if t ≤ eigDesc (A x) (j + 1) then 1 else 0 := by
    funext x
    rw [eigCountAtLeast, Finset.card_filter]
  rw [h]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const (measurable_eigDesc hm hA (j + 1))

end Meas

end QD.M5Directions
