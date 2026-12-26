module

public import QD.Defs.M2.Displacement
public import QD.Lib.Eigenbasis

/-!
# Lemma 10.10, Step 2: the dilation in block form

"The square of the Hermitian dilation of a block `Z` has diagonal blocks `ZZ^*, Z^*Z`, and its bilinear tests are sums of two
block tests." With `f = (f₁, f₂)`, `g = (g₁, g₂)`: `f^* 𝒟(Z) g = f₁^* Z g₂ + f₂^* Z^* g₁`; hence `‖𝒟(Z)‖ ≤ ‖Z‖`,
`‖diag(A, D)‖ ≤ max(‖A‖, ‖D‖)` and `𝒟(Z)² = diag(ZZ^*, Z^*Z)`.
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The first half of a vector on `m ⊕ m`. -/
def fst (f : m ⊕ m → ℂ) : m → ℂ := fun i => f (Sum.inl i)

/-- The second half of a vector on `m ⊕ m`. -/
def snd (f : m ⊕ m → ℂ) : m → ℂ := fun i => f (Sum.inr i)

omit [DecidableEq m] in
lemma nv_sq_eq {n : Type*} [Fintype n] (f : n → ℂ) : nv f ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  unfold nv
  rw [EuclideanSpace.norm_sq_eq]

omit [DecidableEq m] in
lemma nv_sq_split (f : m ⊕ m → ℂ) : nv f ^ 2 = nv (fst f) ^ 2 + nv (snd f) ^ 2 := by
  rw [nv_sq_eq, nv_sq_eq, nv_sq_eq, Fintype.sum_sum_type]
  rfl

omit [DecidableEq m] in
lemma nv_nonneg {n : Type*} [Fintype n] (f : n → ℂ) : 0 ≤ nv f := norm_nonneg _

omit [DecidableEq m] in
/-- `a b + c d ≤ ‖(a, c)‖ ‖(b, d)‖` for the halves of two vectors. -/
lemma split_le (f g : m ⊕ m → ℂ) :
    nv (fst f) * nv (snd g) + nv (snd f) * nv (fst g) ≤ nv f * nv g := by
  have h0 := nv_nonneg (fst f)
  have h1 := nv_nonneg (snd f)
  have h2 := nv_nonneg (fst g)
  have h3 := nv_nonneg (snd g)
  have hsq : (nv (fst f) * nv (snd g) + nv (snd f) * nv (fst g)) ^ 2 ≤ (nv f * nv g) ^ 2 := by
    rw [mul_pow, nv_sq_split f, nv_sq_split g]
    nlinarith [sq_nonneg (nv (fst f) * nv (fst g) - nv (snd f) * nv (snd g))]
  exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (nv_nonneg f) (nv_nonneg g)) two_ne_zero).1 hsq

omit [DecidableEq m] in
lemma split_le' (f g : m ⊕ m → ℂ) :
    nv (fst f) * nv (fst g) + nv (snd f) * nv (snd g) ≤ nv f * nv g := by
  have h0 := nv_nonneg (fst f)
  have h1 := nv_nonneg (snd f)
  have h2 := nv_nonneg (fst g)
  have h3 := nv_nonneg (snd g)
  have hsq : (nv (fst f) * nv (fst g) + nv (snd f) * nv (snd g)) ^ 2 ≤ (nv f * nv g) ^ 2 := by
    rw [mul_pow, nv_sq_split f, nv_sq_split g]
    nlinarith [sq_nonneg (nv (fst f) * nv (snd g) - nv (snd f) * nv (fst g))]
  exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (nv_nonneg f) (nv_nonneg g)) two_ne_zero).1 hsq

omit [DecidableEq m] in
/-- The bilinear test of a block matrix. -/
lemma dot_fromBlocks (A B C D : Matrix m m ℂ) (f g : m ⊕ m → ℂ) :
    star f ⬝ᵥ (fromBlocks A B C D *ᵥ g) =
      star (fst f) ⬝ᵥ (A *ᵥ fst g) + star (fst f) ⬝ᵥ (B *ᵥ snd g) +
        (star (snd f) ⬝ᵥ (C *ᵥ fst g) + star (snd f) ⬝ᵥ (D *ᵥ snd g)) := by
  rw [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.star_apply, mul_add, Finset.sum_add_distrib]
  rfl

omit [DecidableEq m] in
lemma dot_dilation (Z : Matrix m m ℂ) (f g : m ⊕ m → ℂ) :
    star f ⬝ᵥ (dilation Z *ᵥ g) = star (fst f) ⬝ᵥ (Z *ᵥ snd g) + star (snd f) ⬝ᵥ (Zᴴ *ᵥ fst g) := by
  unfold dilation
  rw [dot_fromBlocks]
  simp

/-- `‖𝒟(Z)‖ ≤ ‖Z‖`. -/
lemma norm_dilation_le (Z : Matrix m m ℂ) : ‖dilation Z‖ ≤ ‖Z‖ := by
  refine norm_le_of_dot (norm_nonneg Z) fun f g => ?_
  rw [dot_dilation]
  have h1 := dot_le Z (fst f) (snd g)
  have h2 := dot_le Zᴴ (snd f) (fst g)
  rw [Matrix.l2_opNorm_conjTranspose] at h2
  calc ‖star (fst f) ⬝ᵥ (Z *ᵥ snd g) + star (snd f) ⬝ᵥ (Zᴴ *ᵥ fst g)‖
      ≤ ‖Z‖ * nv (fst f) * nv (snd g) + ‖Z‖ * nv (snd f) * nv (fst g) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ‖Z‖ * (nv (fst f) * nv (snd g) + nv (snd f) * nv (fst g)) := by ring
    _ ≤ ‖Z‖ * (nv f * nv g) := mul_le_mul_of_nonneg_left (split_le f g) (norm_nonneg Z)
    _ = ‖Z‖ * nv f * nv g := by ring

/-- `‖diag(A, D)‖ ≤ max(‖A‖, ‖D‖)`. -/
lemma norm_fromBlocks_diag_le (A D : Matrix m m ℂ) : ‖fromBlocks A 0 0 D‖ ≤ max ‖A‖ ‖D‖ := by
  refine norm_le_of_dot ((norm_nonneg A).trans (le_max_left _ _)) fun f g => ?_
  rw [dot_fromBlocks]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add]
  have h1 := dot_le A (fst f) (fst g)
  have h2 := dot_le D (snd f) (snd g)
  have hA := le_max_left ‖A‖ ‖D‖
  have hD := le_max_right ‖A‖ ‖D‖
  have p1 := mul_nonneg (nv_nonneg (fst f)) (nv_nonneg (fst g))
  have p2 := mul_nonneg (nv_nonneg (snd f)) (nv_nonneg (snd g))
  calc ‖star (fst f) ⬝ᵥ (A *ᵥ fst g) + star (snd f) ⬝ᵥ (D *ᵥ snd g)‖
      ≤ ‖A‖ * nv (fst f) * nv (fst g) + ‖D‖ * nv (snd f) * nv (snd g) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ max ‖A‖ ‖D‖ * (nv (fst f) * nv (fst g) + nv (snd f) * nv (snd g)) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (nv_nonneg _)) (nv_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (nv_nonneg _)) (nv_nonneg _))
    _ ≤ max ‖A‖ ‖D‖ * (nv f * nv g) :=
        mul_le_mul_of_nonneg_left (split_le' f g) ((norm_nonneg A).trans hA)
    _ = max ‖A‖ ‖D‖ * nv f * nv g := by ring

/-- `𝒟(Z)² = diag(ZZ^*, Z^*Z)`. -/
lemma dilation_mul_self (Z : Matrix m m ℂ) : dilation Z * dilation Z = fromBlocks (Z * Zᴴ) 0 0 (Zᴴ * Z) := by
  unfold dilation
  rw [fromBlocks_multiply]
  simp

end QD.M6Pole
