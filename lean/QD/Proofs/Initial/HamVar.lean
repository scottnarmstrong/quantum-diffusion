module

public import QD.Defs.M2.Directions
public import QD.Lib.Direction
public import QD.Lib.Walk

/-!
# Proposition 10.3, Step 3: the variance of one scalar test of a block of the input (proof of Proposition 10.3)

"On each nonzero block take fixed `1/4`-nets of the two unit spheres … Each scalar test has bracket at most `C/M` over
`[0, 1]`." The scalar test `u^* (H_s)_{xy} u'` is `∑_ι W_ι(s) c_ι` with `c_ι = u^* (V_ι)_{xy} u'` (`blockTest`), and
`∑_ι |c_ι|² = M⁻¹ S_{xy} ‖u‖² ‖u'‖²` by the contraction `∑_{ι ∈ b} (V_ι)_{rt} (V_ι)_{uv} = M⁻¹ (S_b)_{rt} 1[u = t, v = r]`.
-/

@[expose] public section

open Finset
open scoped Matrix ComplexConjugate NNReal

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The coefficient `c_ι = u^* (V_ι)_{xy} u'` of the scalar test of the block `(x, y)`. -/
noncomputable def blockTest (S : Matrix Λ Λ ℝ) (x y : Λ) (u u' : Fin M → ℂ) (ι : CubeDirection Λ M) : ℂ :=
  star u ⬝ᵥ (block (direction S ι) x y *ᵥ u')

/-- The contraction of two entries of the directions of the block `(x, y)` and of the block `(y, x)`. -/
lemma sum_direction_block (c : Cond) (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1) (x y : Λ) (a b a' b' : Fin M) :
    ∑ ι : CubeDirection Λ M, direction S ι (x, a) (y, b) * direction S ι (y, b') (x, a') =
      if b' = b ∧ a' = a then ((S x y / M : ℝ) : ℂ) else 0 := by
  rw [← sum_fiberwise univ CubeDirection.root]
  simp only [QD.Lib.Direction.sum_direction_mul S hS hsymm _ (x, a) (y, b) (y, b') (x, a'), Prod.mk.injEq, true_and]
  split_ifs
  · rw [← sum_div, ← Complex.ofReal_sum, ← Matrix.sum_apply, QD.Lib.Direction.sum_rootMatrix c S hbond]
    push_cast
    rfl
  · simp

/-- `c_ι` as a double sum over the orbitals. -/
lemma blockTest_eq_sum (S : Matrix Λ Λ ℝ) (x y : Λ) (u u' : Fin M → ℂ) (ι : CubeDirection Λ M) :
    blockTest S x y u u' ι = ∑ a, ∑ b, star (u a) * direction S ι (x, a) (y, b) * u' b := by
  simp only [blockTest, dotProduct, Matrix.mulVec, block, Pi.star_apply, Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- `c_ι conj(c_ι)` as a sum over four orbitals. -/
lemma blockTest_mul_conj (S : Matrix Λ Λ ℝ) (x y : Λ) (u u' : Fin M → ℂ) (ι : CubeDirection Λ M) :
    blockTest S x y u u' ι * conj (blockTest S x y u u' ι) =
      ∑ p : (Fin M × Fin M) × (Fin M × Fin M),
        (star (u p.1.1) * u' p.1.2 * u p.2.1 * star (u' p.2.2)) *
          (direction S ι (x, p.1.1) (y, p.1.2) * direction S ι (y, p.2.2) (x, p.2.1)) := by
  have hH := QD.Lib.Direction.isHermitian_direction S ι
  have hc : conj (blockTest S x y u u' ι) =
      ∑ a', ∑ b', u a' * direction S ι (y, b') (x, a') * star (u' b') := by
    rw [blockTest_eq_sum]
    simp only [map_sum, map_mul]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    have e : conj (direction S ι (x, a') (y, b')) = direction S ι (y, b') (x, a') := by
      rw [← hH.apply (y, b') (x, a')]
      rfl
    rw [e]
    simp only [Complex.star_def, Complex.conj_conj]
  rw [hc, blockTest_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
  ring

/-- **The variance of a scalar test**: `∑_ι |u^* (V_ι)_{xy} u'|² = M⁻¹ S_{xy} ‖u‖² ‖u'‖²`. -/
lemma sum_normSq_blockTest (c : Cond) (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hbond : ∀ x y : Λ, x ≠ y → S x y = c.bond x.1 y.1) (x y : Λ) (u u' : Fin M → ℂ) :
    ∑ ι : CubeDirection Λ M, ‖blockTest S x y u u' ι‖ ^ 2 =
      S x y / M * (∑ a, ‖u a‖ ^ 2) * ∑ b, ‖u' b‖ ^ 2 := by
  have h1 : ∀ ι, ((‖blockTest S x y u u' ι‖ ^ 2 : ℝ) : ℂ) =
      blockTest S x y u u' ι * conj (blockTest S x y u u' ι) := fun ι => by
    rw [Complex.mul_conj']
    push_cast
    rfl
  have h2 : ∑ ι : CubeDirection Λ M, blockTest S x y u u' ι * conj (blockTest S x y u u' ι) =
      ((S x y / M * (∑ a, ‖u a‖ ^ 2) * ∑ b, ‖u' b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [blockTest_mul_conj]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_direction_block c S hS hsymm hbond, mul_ite, mul_zero]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have e : ∀ a b : Fin M, (∑ a', ∑ b', if b' = b ∧ a' = a then
        star (u a) * u' b * u a' * star (u' b') * ((S x y / M : ℝ) : ℂ) else 0) =
        ((‖u a‖ ^ 2 * ‖u' b‖ ^ 2 * (S x y / M) : ℝ) : ℂ) := by
      intro a b
      simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have ea : star (u a) * u a = ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      have eb : u' b * star (u' b) = ((‖u' b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      calc star (u a) * u' b * u a * star (u' b) * ((S x y / M : ℝ) : ℂ)
          = (star (u a) * u a) * (u' b * star (u' b)) * ((S x y / M : ℝ) : ℂ) := by ring
        _ = _ := by rw [ea, eb]; push_cast; ring
    simp only [e]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [← h1] at h2
  exact_mod_cast h2

/-- The scalar test of the block of a real combination of the directions is the combination of the coefficients. -/
lemma test_sum_direction (S : Matrix Λ Λ ℝ) (x y : Λ) (u u' : Fin M → ℂ) (w : CubeDirection Λ M → ℝ) :
    star u ⬝ᵥ (block (∑ ι : CubeDirection Λ M, ((w ι : ℝ) : ℂ) • direction S ι) x y *ᵥ u') =
      ∑ ι, ((w ι : ℝ) : ℂ) * blockTest S x y u u' ι := by
  simp only [blockTest_eq_sum, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, block, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  calc (∑ a, ∑ b, ∑ ι : CubeDirection Λ M, star (u a) * ((w ι : ℂ) * direction S ι (x, a) (y, b) * u' b))
      = ∑ a, ∑ ι : CubeDirection Λ M, ∑ b, star (u a) * ((w ι : ℂ) * direction S ι (x, a) (y, b) * u' b) :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ ι : CubeDirection Λ M, ∑ a, ∑ b, (w ι : ℂ) * (star (u a) * direction S ι (x, a) (y, b) * u' b) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun ι _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end QD.Initial
