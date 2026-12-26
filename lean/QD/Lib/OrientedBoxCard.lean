module

public import QD.Defs.M8.Count

/-!
# Library: the number of sites of an oriented box

§13.1: the box with corner `c`, directions `ε` (all nonzero), offsets `lo` and side `len` has `len³`
sites. The general form of the count used by Lemma 13.13 (directions `±1`) and `M9CountstepClaim`.
-/

public section

namespace QD.Lib.OrientedBoxCard

/-- An oriented box with nonzero directions has `len³` sites. -/
lemma card_orientedBox {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i ≠ 0) (lo : Fin 3 → ℕ) (len : ℕ) :
    (M8.orientedBox c ε lo len).card = len ^ 3 := by
  rw [M8.orientedBox, Finset.card_image_of_injective, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin]
  intro t t' h
  funext i
  have hi := congrFun h i
  have h2 : ((lo i + t i : ℕ) : ℤ) = ((lo i + t' i : ℕ) : ℤ) := mul_left_cancel₀ (hε i) (add_left_cancel hi)
  omega

end QD.Lib.OrientedBoxCard
