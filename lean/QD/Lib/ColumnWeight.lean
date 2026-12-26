module

public import QD.Defs.M1.Matrices
public import QD.Defs.M3.Columns
public import QD.Defs.M4.Tests
public import QD.Lib.Displacement
public import QD.Lib.Resolvent

/-!
# Column weights at basis vectors, and the passage from column bounds to bounds on `X⁺ = 𝒳(G, G^*)`

Source: proof of Lemma 8.14 (an orthonormal basis `e_{y,o}` at `y`; `(X⁺)ₓᵧ = M⁻¹∑_o‖G_{xy}e_{y,o}‖²`;
`M⁻¹∑_o U(e_{y,o}) = Im g_{s₀,y}`).
-/

public section

open scoped Matrix

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma columnWeight_single (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y x : Λ) (o : Fin M) :
    M3.columnWeight Z y (Pi.single o 1) x = ∑ a, ‖Z (x, a) (y, o)‖ ^ 2 := by
  unfold M3.columnWeight M3.euclidNormSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_single_one]
  rfl

lemma isUnitVec_single (o : Fin M) : M3.IsUnitVec (Pi.single o (1 : ℂ)) := by
  unfold M3.IsUnitVec M3.euclidNormSq
  rw [Finset.sum_eq_single o]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The test vector value at a basis vector is the imaginary part of the diagonal entry. -/
lemma testU_single (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (o : Fin M) :
    M4.testU G₀ y (Pi.single o 1) = (G₀ (y, o) (y, o)).im := by
  have h : star (Pi.single o (1 : ℂ) : Fin M → ℂ) = Pi.single o 1 := by
    rw [← Pi.single_star, star_one]
  unfold M4.testU
  rw [h, single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
  simp [matImPart, block, Complex.sub_conj]

/-- The two one-sided sums of `X⁺`: from a column bound at each basis vector at `y`, in the orientation `G` (`rev = false`,
entries `(X⁺)ₓᵧ`) or `G^*` (`rev = true`, entries `(X⁺)ᵧₓ`). -/
lemma sum_twoRes_le_of_columns (hM : 1 ≤ M) (W : Λ → ℝ) (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (γ : ℕ → ℝ)
    (k : Fin 3 → ℕ) (y : Λ) (B m : ℝ) (hm : m = (siteTrace G₀ y).im) (rev : Bool)
    (hint : ∀ o : Fin M,
      ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k (if rev then Gᴴ else G)) y (Pi.single o 1) x ≤
        B * M4.testU G₀ y (Pi.single o 1)) :
    ∑ x, W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) *
        (if rev then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re ≤ B * m := by
  set w : Λ → ℝ := fun x => W x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2)
    with hw
  set G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := if rev then Gᴴ else G with hG'
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hIm : (M : ℝ)⁻¹ * ∑ o : Fin M, M4.testU G₀ y (Pi.single o 1) = m := by
    have h2 : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, siteTrace, h2, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    exact Finset.sum_congr rfl fun o _ => testU_single G₀ y o
  have hre : ∀ x, (if rev then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re =
      (M : ℝ)⁻¹ * ∑ o : Fin M, ∑ a : Fin M, ‖G' (x, a) (y, o)‖ ^ 2 := by
    intro x
    cases rev
    · simp only [hG', Bool.false_eq_true, ite_false]
      rw [Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re,
        Finset.sum_comm (f := fun a b => ‖G (x, a) (y, b)‖ ^ 2)]
    · simp only [hG', ite_true]
      rw [Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]
      simp only [Matrix.conjTranspose_apply, norm_star]
  have h1 : ∑ x, w x * ((M : ℝ)⁻¹ * ∑ o : Fin M, ∑ a : Fin M, ‖G' (x, a) (y, o)‖ ^ 2) =
      (M : ℝ)⁻¹ * ∑ o : Fin M, ∑ x, W x * M3.columnWeight (orbDisplaceNorm γ k G') y (Pi.single o 1) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun x _ => ?_
    rw [columnWeight_displace, columnWeight_single]
    simp only [hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => by rw [hre]) ?_
  rw [h1, ← hIm, mul_left_comm, Finset.mul_sum _ _ B]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => hint o) (inv_nonneg.2 hM0.le)

end QD.Lib
