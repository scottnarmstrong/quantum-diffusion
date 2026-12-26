module

public import QD.Defs.M5.Linear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Library: sorted eigenframes and measurability of the ordered eigenvalues

A Hermitian matrix is diagonalized by an orthonormal frame with its eigenvalues in decreasing order, a decreasing diagonal form
lists the ordered eigenvalues, and the ordered eigenvalues of a measurable family of Hermitian matrices are measurable (the set
where they lie in a closed set is the projection of a closed set along the compact set of orthonormal frames).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.Lib.EigFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

/-! ### The ordered eigenvalues -/

/-- A Hermitian matrix is diagonalized by an orthonormal frame, with its eigenvalues in decreasing order. -/
lemma exists_sorted_frame {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ V : Matrix ι (Fin (Fintype.card ι)) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      A = V * Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) * Vᴴ := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  set W : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have h1 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
  have h2 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  have hspec : A = W * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Wᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have hd : Matrix.diagonal (fun k => (hA.eigenvalues₀ k : ℂ)) =
      (Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)).submatrix e e := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext k
    change _ = (hA.eigenvalues₀ (e.symm (e k)) : ℂ)
    rw [e.symm_apply_apply]
  refine ⟨W.submatrix id e, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_id_id]
  · rw [hd, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
    exact hspec

/-- A decreasing diagonal form of a Hermitian matrix lists its ordered eigenvalues. -/
lemma eq_eigenvalues₀_of_frame {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {V : Matrix ι (Fin (Fintype.card ι)) ℂ}
    (hV : Vᴴ * V = 1) {d : Fin (Fintype.card ι) → ℝ} (hd : Antitone d)
    (h : A = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) : d = hA.eigenvalues₀ := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  set W : Matrix ι ι ℂ := V.submatrix id e.symm with hW
  have h1 : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV,
      Matrix.submatrix_one_equiv]
  have hAW : A = W * Matrix.diagonal (fun i => (d (e.symm i) : ℂ)) * Wᴴ := by
    have e1 : Matrix.diagonal (fun i => (d (e.symm i) : ℂ)) =
        (Matrix.diagonal fun k => (d k : ℂ)).submatrix e.symm e.symm := by
      rw [Matrix.submatrix_diagonal_equiv]
      rfl
    rw [e1, hW, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
    exact h
  have hchar : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d (e.symm i) : ℂ)) := by
    rw [hAW, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.charpoly_diagonal]
  have hroots : A.charpoly.roots = Multiset.map (fun k => (d k : ℂ)) Finset.univ.val := by
    rw [hchar, Equiv.prod_comp e.symm (fun k => Polynomial.X - Polynomial.C (d k : ℂ)),
      Finset.prod_eq_multiset_prod, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun k => (d k : ℂ)),
      Multiset.map_map]
    rfl
  rw [hA.roots_charpoly_eq_eigenvalues₀] at hroots
  have hm : Multiset.map hA.eigenvalues₀ Finset.univ.val = Multiset.map d Finset.univ.val := by
    refine Multiset.map_injective Complex.ofReal_injective ?_
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hm
  exact (List.ofFn_injective (hm.eq_of_sortedGE (List.sortedGE_ofFn_iff.2 hA.eigenvalues₀_antitone)
    (List.sortedGE_ofFn_iff.2 hd))).symm

/-- The ordered eigenvalues of a measurable family of Hermitian matrices are measurable. -/
lemma measurable_eigenvalues₀ {A : X → Matrix ι ι ℂ} (hm : Measurable A) (hA : ∀ x, (A x).IsHermitian) :
    Measurable fun x => (hA x).eigenvalues₀ := by
  refine measurable_of_isClosed fun S hS => ?_
  set K : Set (Matrix ι (Fin (Fintype.card ι)) ℂ) := {V | Vᴴ * V = 1} with hK
  have hKc : IsCompact K := by
    have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : Fin (Fintype.card ι) =>
        Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine IsCompact.of_isClosed_subset hbox (isClosed_eq (by fun_prop) continuous_const) fun V hV i _ k _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := congrFun (congrFun hV k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 : ∑ j, ‖V j k‖ ^ 2 = 1 := by
      have := congrArg Complex.re h
      simpa [Complex.sq_norm, Complex.normSq_apply] using this
    have h3 : ‖V i k‖ ^ 2 ≤ 1 :=
      h2 ▸ Finset.single_le_sum (f := fun j => ‖V j k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set d : Matrix ι (Fin (Fintype.card ι)) ℂ → Matrix ι ι ℂ → Fin (Fintype.card ι) → ℝ :=
    fun V B k => ((Vᴴ * B * V) k k).re with hddef
  have hd : Continuous fun p : K × Matrix ι ι ℂ => d p.1 p.2 := by
    refine continuous_pi fun k => Complex.continuous_re.comp (Continuous.matrix_elem ?_ k k)
    fun_prop
  set C : Set (K × Matrix ι ι ℂ) :=
    {p | p.2 = p.1.1 * Matrix.diagonal (fun k => (d p.1 p.2 k : ℂ)) * (p.1.1)ᴴ ∧ Antitone (d p.1 p.2) ∧
      d p.1 p.2 ∈ S} with hC
  have hCc : IsClosed C := by
    refine IsClosed.inter (isClosed_eq continuous_snd ?_) (IsClosed.inter (isClosed_antitone.preimage hd) (hS.preimage hd))
    have hdiag : Continuous fun p : K × Matrix ι ι ℂ => Matrix.diagonal (fun k => (d p.1 p.2 k : ℂ)) :=
      Continuous.matrix_diagonal (continuous_pi fun k => Complex.continuous_ofReal.comp ((continuous_apply k).comp hd))
    have hV : Continuous fun p : K × Matrix ι ι ℂ => (p.1.1 : Matrix ι (Fin (Fintype.card ι)) ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact (hV.matrix_mul hdiag).matrix_mul hV.matrix_conjTranspose
  have himg : IsClosed (Prod.snd '' C) := isClosedMap_snd_of_compactSpace C hCc
  have hpre : (fun x => (hA x).eigenvalues₀) ⁻¹' S = A ⁻¹' (Prod.snd '' C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨V, hV, -, hVA⟩ := exists_sorted_frame (hA x)
      have hdV : d V (A x) = (hA x).eigenvalues₀ := by
        funext k
        have : Vᴴ * A x * V = Matrix.diagonal (fun k => ((hA x).eigenvalues₀ k : ℂ)) := by
          conv_lhs => rw [hVA]
          simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
        simp only [hddef, this, Matrix.diagonal_apply_eq, Complex.ofReal_re]
      refine ⟨(⟨V, hV⟩, A x), ?_, rfl⟩
      change A x = V * Matrix.diagonal (fun k => (d V (A x) k : ℂ)) * Vᴴ ∧ Antitone (d V (A x)) ∧ d V (A x) ∈ S
      rw [hdV]
      exact ⟨hVA, (hA x).eigenvalues₀_antitone, hx⟩
    · rintro ⟨⟨V, B⟩, ⟨h1, h2, h3⟩, (rfl : B = A x)⟩
      change (hA x).eigenvalues₀ ∈ S
      rw [← eq_eigenvalues₀_of_frame (hA x) V.2 h2 h1]
      exact h3
  rw [hpre]
  exact hm himg.measurableSet

/-! ### The kernel projection -/


end QD.Lib.EigFrame
