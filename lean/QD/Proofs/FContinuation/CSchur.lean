module

public import QD.Lib.Schur
public import QD.Defs.M2.Displacement

/-!
# Proposition 11.5, part (c): Schur's test for a family

Source: ("Schur's test on the matrix of Euclidean norms over directions bounds both concatenations, by
Cauchy-Schwarz at each site"). For a family `D_ι` with entries bounded by `e_ι(x, y)`, the square matrices `∑ D_ι D_ι^*` and
`∑ D_ι^* D_ι` have absolute row and column sums at most the products of the row sums summed over the family and the column sums
of one member (and conversely), so `𝒱(D) ≤ max(R_all C₁, C_all R₁)` (`familyVariance_le_of_entries`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {κ n : Type} [Fintype κ] [Fintype n]

lemma norm_sum_mul_conj_le (D : κ → Matrix n n ℂ) (x x' : n) :
    ‖(∑ ι, D ι * (D ι)ᴴ) x x'‖ ≤ ∑ ι, ∑ y, ‖D ι x y‖ * ‖D ι x' y‖ := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, Matrix.conjTranspose_apply, norm_star]

lemma norm_sum_conj_mul_le (D : κ → Matrix n n ℂ) (y y' : n) :
    ‖(∑ ι, (D ι)ᴴ * D ι) y y'‖ ≤ ∑ ι, ∑ x, ‖D ι x y‖ * ‖D ι x y'‖ := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Matrix.conjTranspose_apply, norm_star]

/-- `∑_{x'} ∑_ι ∑_y |D(x,y)| |D(x',y)| ≤ R_all C₁`. -/
lemma sum_sum_le {e : κ → n → n → ℝ} (D : κ → Matrix n n ℂ) (he : ∀ ι x y, ‖D ι x y‖ ≤ e ι x y) {Ra C1 : ℝ}
    (hRa : ∀ x, ∑ ι, ∑ y, e ι x y ≤ Ra) (hC1 : ∀ ι y, ∑ x, e ι x y ≤ C1) (hC0 : 0 ≤ C1) (x : n) :
    ∑ x', ∑ ι, ∑ y, ‖D ι x y‖ * ‖D ι x' y‖ ≤ Ra * C1 := by
  rw [Finset.sum_comm]
  calc ∑ ι, ∑ x', ∑ y, ‖D ι x y‖ * ‖D ι x' y‖ = ∑ ι, ∑ y, ‖D ι x y‖ * ∑ x', ‖D ι x' y‖ := by
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ ι, ∑ y, e ι x y * C1 := by
        refine Finset.sum_le_sum fun ι _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul (he ι x y) ((Finset.sum_le_sum fun x' _ => he ι x' y).trans (hC1 ι y))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (he ι x y))
    _ = (∑ ι, ∑ y, e ι x y) * C1 := by rw [Finset.sum_mul]; simp only [Finset.sum_mul]
    _ ≤ Ra * C1 := mul_le_mul_of_nonneg_right (hRa x) hC0

/-- **Schur's test for a family.** -/
theorem familyVariance_le_of_entries [DecidableEq n] (D : κ → Matrix n n ℂ) (e : κ → n → n → ℝ) (he : ∀ ι x y, ‖D ι x y‖ ≤ e ι x y)
    {Ra Ca R1 C1 : ℝ} (hRa : ∀ x, ∑ ι, ∑ y, e ι x y ≤ Ra) (hCa : ∀ y, ∑ ι, ∑ x, e ι x y ≤ Ca)
    (hR1 : ∀ ι x, ∑ y, e ι x y ≤ R1) (hC1 : ∀ ι y, ∑ x, e ι x y ≤ C1) (hR0 : 0 ≤ R1) (hC0 : 0 ≤ C1)
    (hRa0 : 0 ≤ Ra) (hCa0 : 0 ≤ Ca) :
    familyVariance D ≤ max (Ra * C1) (Ca * R1) := by
  -- the transposed family
  set Dt : κ → Matrix n n ℂ := fun ι => (D ι)ᵀ with hDt
  have het : ∀ ι x y, ‖Dt ι x y‖ ≤ e ι y x := fun ι x y => he ι y x
  have hRat : ∀ y, ∑ ι, ∑ x, e ι x y ≤ Ca := hCa
  have h1 : matOpNorm (∑ ι, D ι * (D ι)ᴴ) ≤ Ra * C1 := by
    refine QD.Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg hRa0 hC0) (fun x => ?_) fun x' => ?_
    · refine (Finset.sum_le_sum fun x' _ => norm_sum_mul_conj_le D x x').trans ?_
      exact sum_sum_le D he hRa hC1 hC0 x
    · refine (Finset.sum_le_sum fun x _ => norm_sum_mul_conj_le D x x').trans ?_
      have := sum_sum_le D he hRa hC1 hC0 x'
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ι _ =>
        Finset.sum_congr rfl fun y _ => mul_comm _ _) this
  have h2 : matOpNorm (∑ ι, (D ι)ᴴ * D ι) ≤ Ca * R1 := by
    refine QD.Lib.Schur.norm_le_of_row_col_sum _ (mul_nonneg hCa0 hR0) (fun y => ?_) fun y' => ?_
    · refine (Finset.sum_le_sum fun y' _ => norm_sum_conj_mul_le D y y').trans ?_
      exact sum_sum_le Dt het hRat (fun ι x => hR1 ι x) hR0 y
    · refine (Finset.sum_le_sum fun y _ => norm_sum_conj_mul_le D y y').trans ?_
      have := sum_sum_le Dt het hRat (fun ι x => hR1 ι x) hR0 y'
      refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ι _ =>
        Finset.sum_congr rfl fun x _ => mul_comm _ _) this
  exact max_le_max h1 h2

end QD.FContinuation
