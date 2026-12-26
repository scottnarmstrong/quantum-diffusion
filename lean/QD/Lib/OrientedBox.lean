module

public import QD.Defs.M8.Count

/-!
# Library: inclusion of oriented boxes

§13.1, §13.7: cells and subcubes of `Λ'` are boxes with the same corner and inward directions. The general
form of the inclusion of a cell in `Λ'`; used by Lemma 13.13 for the cells of the corner subcube `Λ'₀`.
-/

public section

namespace QD.Lib.OrientedBox

/-- A box whose range of coordinates lies in that of another box with the same corner and directions is contained in it. -/
lemma orientedBox_subset_orientedBox (c ε : Fin 3 → ℤ) {lo lo' : Fin 3 → ℕ} {len len' : ℕ} (h1 : ∀ i, lo' i ≤ lo i)
    (h2 : ∀ i, lo i + len ≤ lo' i + len') : M8.orientedBox c ε lo len ⊆ M8.orientedBox c ε lo' len' := by
  intro x hx
  rw [M8.orientedBox, Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [Fintype.mem_piFinset] at ht
  rw [M8.orientedBox, Finset.mem_image]
  refine ⟨fun i => lo i - lo' i + t i, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have := Finset.mem_range.1 (ht i)
    have := h1 i
    have := h2 i
    exact Finset.mem_range.2 (by omega)
  · funext i
    have := h1 i
    rw [show lo' i + (lo i - lo' i + t i) = lo i + t i by omega]

end QD.Lib.OrientedBox
