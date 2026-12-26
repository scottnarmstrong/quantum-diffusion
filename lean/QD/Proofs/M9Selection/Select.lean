module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Matrix.Normed

/-!
# Lemma 14.6: the measurable choice of the correction

"Enumerate the rational Hermitian range-one matrices satisfying (14.7) and take the first
that works." Here the enumeration is a countable dense subset of the set `𝒱` of admissible corrections, and `V` works for `H` if
`H - V` lies within `ε` of the set `T` of matrices passing the strict inequalities: this condition is open in `H`, so the choice is
measurable without a measurability statement about `T`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Selection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A measurable selection.** There is a measurable `Vsel` with values in `𝒱` such that `H - Vsel H` is within `ε` of `T` as soon
as `H - V` is within `ε/2` of `T` for some `V ∈ 𝒱`. -/
lemma exists_selection (T 𝒱 : Set (Matrix n n ℂ)) (h0 : (0 : Matrix n n ℂ) ∈ 𝒱) {ε : ℝ} (hε : 0 < ε) :
    ∃ Vsel : Matrix n n ℂ → Matrix n n ℂ, Measurable Vsel ∧ (∀ H, Vsel H ∈ 𝒱) ∧
      ∀ H, (∃ V ∈ 𝒱, ∃ H₁ ∈ T, ‖H - V - H₁‖ < ε / 2) → ∃ H₁ ∈ T, ‖H - Vsel H - H₁‖ < ε := by
  classical
  have hsc : SecondCountableTopology (Matrix n n ℂ) := inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  have hne : Nonempty 𝒱 := ⟨⟨0, h0⟩⟩
  set d : ℕ → 𝒱 := TopologicalSpace.denseSeq 𝒱 with hd
  set O : ℕ → Set (Matrix n n ℂ) := fun k => {H | ∃ H₁ ∈ T, ‖H - (d k).1 - H₁‖ < ε} with hO
  have hOo : ∀ k, IsOpen (O k) := by
    intro k
    have e : O k = ⋃ H₁ ∈ T, {H | ‖H - (d k).1 - H₁‖ < ε} := by
      ext H
      simp [hO]
    rw [e]
    exact isOpen_biUnion fun H₁ _ =>
      isOpen_lt ((continuous_id.sub continuous_const).sub continuous_const).norm continuous_const
  have hex : ∀ H, ∃ k, H ∈ O k ∨ ∀ j, H ∉ O j := by
    intro H
    by_cases h : ∃ k, H ∈ O k
    · exact h.imp fun k hk => Or.inl hk
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  set U : Set (Matrix n n ℂ) := ⋃ j, O j with hU
  have hUm : MeasurableSet U := (isOpen_iUnion hOo).measurableSet
  have hNm : Measurable fun H => Nat.find (hex H) := by
    refine measurable_find hex fun k => ?_
    have e : {H | H ∈ O k ∨ ∀ j, H ∉ O j} = O k ∪ Uᶜ := by
      ext H
      simp [hU]
    rw [e]
    exact (hOo k).measurableSet.union hUm.compl
  refine ⟨fun H => if H ∈ U then (d (Nat.find (hex H))).1 else 0, ?_, fun H => ?_, ?_⟩
  · exact Measurable.ite hUm ((measurable_from_nat (f := fun k => (d k).1)).comp hNm) measurable_const
  · dsimp only
    split_ifs
    exacts [(d _).2, h0]
  · rintro H ⟨V, hV, H₁, hH₁, hlt⟩
    have hdense : DenseRange d := TopologicalSpace.denseRange_denseSeq 𝒱
    have hop : IsOpen {W : 𝒱 | ‖V - W.1‖ < ε / 2} :=
      isOpen_lt (continuous_const.sub continuous_subtype_val).norm continuous_const
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hop ⟨⟨V, hV⟩, by simpa using half_pos hε⟩
    have hkO : H ∈ O k := by
      refine ⟨H₁, hH₁, ?_⟩
      have e : H - (d k).1 - H₁ = (H - V - H₁) + (V - (d k).1) := by abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      have hk' : ‖V - (d k).1‖ < ε / 2 := hk
      linarith
    have hHU : H ∈ U := Set.mem_iUnion.2 ⟨k, hkO⟩
    have hfind : H ∈ O (Nat.find (hex H)) :=
      (Nat.find_spec (hex H)).resolve_right fun h => h k hkO
    dsimp only
    rw [ite_eq_left hHU]
    exact hfind

end QD.M9Selection
