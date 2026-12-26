module

public import QD.Lib.BlockSum
public import QD.Lib.BlockTools
public import QD.Lib.ResolventDrift
public import QD.Defs.M3.Drift
public import QD.Defs.M2.Displacement
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Algebra for the block test: fibre vectors, adjoints of displacements, the drift over all roots

Sources: proof of Lemma 8.20 (`u₃ = G^{(k₃)} P_y u'`, `u₁ = G^{(k₁)*} P_x u`, the trace against `u₃u₁^*`).
-/

public section

open scoped Matrix

namespace QD.Block

open QD.Lib QD.Lib.BlockSum

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The vector `Pₓ u` of the orbital space, for `u ∈ ℂ^M` at the site `x`. -/
@[expose] def fibre (x : Λ) (u : Fin M → ℂ) : Λ × Fin M → ℂ :=
  fun p => if p.1 = x then u p.2 else 0

/-- The unnormalized displacement is `γ_{|k|}` times the normalized one. -/
lemma orbDisplace_eq_smul (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (hγ : γ (multiIndexAbs k) ≠ 0)
    (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplace k Z = ((γ (multiIndexAbs k) : ℝ) : ℂ) • orbDisplaceNorm γ k Z := by
  rw [orbDisplaceNorm, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hγ), one_smul]

lemma block_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block Zᴴ x y = (block Z y x)ᴴ := by
  ext a b
  rfl

lemma block_smul (c : ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (c • Z) x y = c • block Z x y := by
  ext a b
  rfl

lemma block_neg (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (-Z) x y = -block Z x y := by
  ext a b
  rfl

lemma block_mulVec_eq (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (u' : Fin M → ℂ) (a : Fin M) :
    (block Z x y *ᵥ u') a = (Z *ᵥ fibre y u') (x, a) := by
  simp only [Matrix.mulVec, dotProduct, block, fibre, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- `u^* Z_{xy} u' = (Pₓu)^* Z (P_y u')`. -/
lemma dot_block (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (u u' : Fin M → ℂ) :
    star u ⬝ᵥ (block Z x y *ᵥ u') = star (fibre x u) ⬝ᵥ (Z *ᵥ fibre y u') := by
  simp only [dotProduct, Fintype.sum_prod_type, block_mulVec_eq]
  rw [Finset.sum_eq_single x]
  · simp [fibre]
  · intro z _ hz
    simp [fibre, hz]
  · simp

/-- `u^* (AVB)_{xy} u' = Tr(V u₃ u₁^*)` with `u₃ = B P_y u'` and `u₁ = A^* Pₓ u`. -/
lemma dot_block_mul (A V B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (u u' : Fin M → ℂ) :
    star u ⬝ᵥ (block (A * V * B) x y *ᵥ u') =
      (Matrix.vecMulVec (B *ᵥ fibre y u') (star (Aᴴ *ᵥ fibre x u)) * V).trace := by
  have h1 : (A * V * B) *ᵥ fibre y u' = A *ᵥ (V *ᵥ (B *ᵥ fibre y u')) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : ∀ z : Λ × Fin M → ℂ, star (fibre x u) ⬝ᵥ (A *ᵥ z) = star (Aᴴ *ᵥ fibre x u) ⬝ᵥ z := by
    intro z
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [dot_block, h1, h2]
  generalize B *ᵥ fibre y u' = v
  generalize star (Aᴴ *ᵥ fibre x u) = w
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The squared site norms of `Z P_y u'` are the column weights of `Z` at `(y, u')`. -/
lemma fibreNormSq_eq (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y y' : Λ) (u' : Fin M → ℂ) :
    ∑ a, ‖(Z *ᵥ fibre y u') (y', a)‖ ^ 2 = M3.columnWeight Z y u' y' := by
  simp only [M3.columnWeight, M3.euclidNormSq, block_mulVec_eq]

lemma hsNorm_block_vecMulVec_sq (v w : Λ × Fin M → ℂ) (y x : Λ) :
    hsNorm (block (Matrix.vecMulVec v w) y x) ^ 2 = (∑ a, ‖v (y, a)‖ ^ 2) * ∑ b, ‖w (x, b)‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (by positivity), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [block, Matrix.vecMulVec_apply, mul_pow]

lemma columnWeight_smul (c : ℂ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (u : Fin M → ℂ) (x : Λ) :
    M3.columnWeight (c • Z) y u x = ‖c‖ ^ 2 * M3.columnWeight Z y u x := by
  simp only [M3.columnWeight, M3.euclidNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [block_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

end QD.Block
