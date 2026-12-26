module

public import UnboundedSpectral.Defs.Calculus

/-!
# From a countable index set to `ℕ`

An injection `j : ι → ℕ` carries a family `b`, and a density matrix `ρ` over it, to `ℕ` (zero off the range of `j`). The
extended matrix is a density matrix of the extended family, its blocks over `j '' F` are those of `ρ` over `F`, and the span
does not shrink.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnboundedSpectral.MultiplicityEquivalence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type} (j : ι → ℕ)

open Classical in
/-- The family `b` carried to `ℕ` by `j`. -/
noncomputable def extFam (b : ι → E) (n : ℕ) : E := if h : ∃ i, j i = n then b h.choose else 0

open Classical in
/-- The matrix `ρ` carried to `ℕ` by `j`. -/
noncomputable def extMat (ρ : ι → ι → ℝ → ℂ) (n m : ℕ) (s : ℝ) : ℂ :=
  if h : (∃ i, j i = n) ∧ ∃ i, j i = m then ρ h.1.choose h.2.choose s else 0

variable {j}

theorem choose_eq (hj : Function.Injective j) {i : ι} (h : ∃ i', j i' = j i) : h.choose = i := hj h.choose_spec

omit [InnerProductSpace ℂ E] in
theorem extFam_apply (hj : Function.Injective j) (b : ι → E) (i : ι) : extFam j b (j i) = b i := by
  have h : ∃ i', j i' = j i := ⟨i, rfl⟩
  rw [extFam, dite_eq_left_of_eq_true (eq_true h), choose_eq hj h]

theorem extMat_apply (hj : Function.Injective j) (ρ : ι → ι → ℝ → ℂ) (i i' : ι) :
    extMat j ρ (j i) (j i') = ρ i i' := by
  have h : (∃ i₀, j i₀ = j i) ∧ ∃ i₀, j i₀ = j i' := ⟨⟨i, rfl⟩, ⟨i', rfl⟩⟩
  funext s
  rw [extMat, dite_eq_left_of_eq_true (eq_true h), choose_eq hj h.1, choose_eq hj h.2]

theorem measurable_extMat {ρ : ι → ι → ℝ → ℂ} (hρm : ∀ i i', Measurable (ρ i i')) (n m : ℕ) :
    Measurable (extMat j ρ n m) := by
  by_cases h : (∃ i, j i = n) ∧ ∃ i, j i = m
  · have he : extMat j ρ n m = ρ h.1.choose h.2.choose := funext fun s => dite_eq_left_of_eq_true (eq_true h)
    rw [he]
    exact hρm _ _
  · have he : extMat j ρ n m = 0 := funext fun s => dite_eq_right_of_eq_false (eq_false h)
    rw [he]
    exact measurable_const

theorem isSpectralDensityOn_ext (hj : Function.Injective j) {Φ : (ℝ → ℂ) → E →L[ℂ] E} {b : ι → E} {I : Set ℝ}
    {ρ : ι → ι → ℝ → ℂ} (hρ : IsSpectralDensityOn Φ b I ρ) : IsSpectralDensityOn Φ (extFam j b) I (extMat j ρ) := by
  intro n m
  by_cases h : (∃ i, j i = n) ∧ ∃ i, j i = m
  · obtain ⟨⟨i, rfl⟩, ⟨i', rfl⟩⟩ := h
    rw [extMat_apply hj, extFam_apply hj, extFam_apply hj]
    exact hρ i i'
  · have he : extMat j ρ n m = 0 := funext fun s => dite_eq_right_of_eq_false (eq_false h)
    rw [he]
    refine ⟨integrableOn_zero, fun B _ _ => ?_⟩
    have h0 : extFam j b n = 0 ∨ extFam j b m = 0 := by
      by_cases hn : ∃ i, j i = n
      · exact Or.inr (dite_eq_right_of_eq_false (eq_false fun hm => h ⟨hn, hm⟩))
      · exact Or.inl (dite_eq_right_of_eq_false (eq_false hn))
    rcases h0 with h0 | h0 <;> simp [h0]

theorem dense_extFam (hj : Function.Injective j) {b : ι → E} (hb : Dense (Submodule.span ℂ (Set.range b) : Set E)) :
    Dense (Submodule.span ℂ (Set.range (extFam j b)) : Set E) := by
  refine hb.mono (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨j i, extFam_apply hj b i⟩

theorem rank_extMat (hj : Function.Injective j) {ρ : ι → ι → ℝ → ℂ} {s : ℝ}
    (hr : ∀ k : ℕ, ∃ F : Finset ι, k ≤ (Matrix.of fun i i' : F => ρ i i' s).rank) (k : ℕ) :
    ∃ F : Finset ℕ, k ≤ (Matrix.of fun n m : F => extMat j ρ n m s).rank := by
  classical
  obtain ⟨F, hF⟩ := hr k
  refine ⟨F.map ⟨j, hj⟩, ?_⟩
  let e : F ≃ F.map ⟨j, hj⟩ := Equiv.ofBijective (fun i => ⟨j i, Finset.mem_map_of_mem _ i.2⟩) ⟨fun i i' h =>
    Subtype.ext (hj (congrArg Subtype.val h)), fun n => by
      obtain ⟨i, hi, hn⟩ := Finset.mem_map.1 n.2
      exact ⟨⟨i, hi⟩, Subtype.ext hn⟩⟩
  have hM : (Matrix.of fun n m : F.map ⟨j, hj⟩ => extMat j ρ n m s).submatrix e e =
      Matrix.of fun i i' : F => ρ i i' s := by
    ext i i'
    change extMat j ρ (j i) (j i') s = ρ i i' s
    rw [extMat_apply hj]
  rw [← Matrix.rank_submatrix _ e e, hM]
  exact hF

end UnboundedSpectral.MultiplicityEquivalence
