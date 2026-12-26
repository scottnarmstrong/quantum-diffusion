module

public import QD.Defs.M3.Band
public import QD.Defs.Setting.Lengths

/-!
# Library: the diameter of a grid of level `ℓ`
-/

@[expose] public section

namespace QD.Lib.GridDiameter

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The cells of a grid of level `ℓ` have diameter at most `3ℓ`. -/
lemma gridDiameter_le {ℓ : ℕ} {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢) : M3.gridDiameter 𝒢 ≤ 3 * ℓ := by
  obtain ⟨a, n, -, P, hP, hparts⟩ := h
  refine Finset.sup_le fun Q hQ => Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  rw [hparts, Finset.mem_image] at hQ
  obtain ⟨I, hI, rfl⟩ := hQ
  rw [Fintype.mem_piFinset] at hI hx hy
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨⟨u, v, he⟩, -, hc⟩ := hP i (I i) (hI i)
  have hx' := hx i
  have hy' := hy i
  rw [he, Finset.mem_Icc] at hx' hy'
  rw [he, Int.card_Icc] at hc
  omega

end QD.Lib.GridDiameter
