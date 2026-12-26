module

public import QD.Defs.Setting.Lengths

/-!
# Library: the cells of a grid of level `ℓ` are boxes

A general form, for every positive `ℓ`, of the cell description used in the grid facts of Lemma 14.21
(§3.1: "its cells are the resulting boxes").
-/

public section

namespace QD.Lib.GridBoxCells

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Every cell of a grid of level `ℓ > 0` is a box whose sides have at least `ℓ` sites. -/
lemma isBoxWithSidesAtLeast_of_mem_parts {ℓ : ℕ} (hℓ : 0 < ℓ) {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢)
    {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ 𝒢.parts) : IsBoxWithSidesAtLeast (ℓ : ℝ) Q := by
  obtain ⟨a, n, -, P, hP, hparts⟩ := h
  rw [hparts, Finset.mem_image] at hQ
  obtain ⟨I, hI, rfl⟩ := hQ
  have key : ∀ i, ∃ e : ℤ × ℤ, I i = Finset.Icc e.1 e.2 ∧ (ℓ : ℤ) ≤ e.2 + 1 - e.1 := by
    intro i
    obtain ⟨⟨u, v, he⟩, hlow, -⟩ := hP i (I i) (Fintype.mem_piFinset.1 hI i)
    rw [he, Int.card_Icc] at hlow
    exact ⟨(u, v), he, by change (ℓ : ℤ) ≤ v + 1 - u; omega⟩
  choose e he hlen using key
  refine ⟨fun i => (e i).1, fun i => (e i).2, fun i => ?_, ?_, fun i => ?_⟩
  · have := hlen i
    change (e i).1 ≤ (e i).2
    omega
  · rw [box, Pi.Icc_eq]
    exact congrArg _ (funext he)
  · have h1 : (ℓ : ℤ) ≤ boxSide (fun i => (e i).1) (fun i => (e i).2) i := by
      have := hlen i
      change (ℓ : ℤ) ≤ (e i).2 - (e i).1 + 1
      omega
    exact_mod_cast h1

end QD.Lib.GridBoxCells
