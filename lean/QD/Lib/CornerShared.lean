module

public import QD.Defs.M1.Walk
public import QD.Defs.M8.Count

/-!
# Library: counting sites, boxes, projections and extensions by zero
-/

public section

open scoped Matrix

namespace QD.Lib

open Finset Matrix

/-- The number of sites of `Λ` in a set `Z ⊆ Λ`. -/
lemma card_filter_mem {Λ Z : Finset (Fin 3 → ℤ)} (h : Z ⊆ Λ) :
    (univ.filter fun y : Λ => y.1 ∈ Z).card = Z.card := by
  have e : (univ.filter fun y : Λ => y.1 ∈ Z) = Z.subtype (· ∈ Λ) := by
    ext y
    simp
  rw [e, card_subtype, filter_true_of_mem fun x hx => h hx]

lemma orbProjSet_conjTranspose {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = orbProjSet M Q := by
  rw [orbProjSet, diagonal_conjTranspose]
  congr 1
  funext p
  by_cases h : p.1.1 ∈ Q <;> simp [h]

lemma sum_extend_mul {m n : Type*} [Fintype m] [Fintype n] {f : m → n} (hf : Function.Injective f) (x : m → ℂ)
    (g : n → ℂ) : ∑ j, Function.extend f x 0 j * g j = ∑ i, x i * g (f i) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hj), Pi.zero_apply, zero_mul]
  · rw [hf.extend_apply]

lemma card_orientedBox_le (c ε : Fin 3 → ℤ) (lo : Fin 3 → ℕ) (len : ℕ) :
    (M8.orientedBox c ε lo len).card ≤ len ^ 3 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]

end QD.Lib
