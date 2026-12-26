module

public import QD.Proofs.M8Tail.Step2

/-!
# Step 3 of Lemma 13.9: replacing the data after the first correction

"Replace the initial data in the deterministic continuation by those before the first correction. The difference of the
continuations is the initial difference multiplied on the left and right by the two continuation inverses. Each has maximum row
sum bounded by `CR⁴(h̃(s')/h̃(s₁))²` [...]"

* `continuation_eq_mul_right`: `(1 - δXS)⁻¹X = X(1 - δSX)⁻¹` (push-through);
* `continuation_sub`: `𝒴(X₁) - 𝒴(X₀) = (1 - δX₁S)⁻¹ (X₁ - X₀) (1 - δSX₀)⁻¹`;
* `rowSum_mul_le`, `rowSum_triple_le`: maximum row sums are submultiplicative;
* `wMass_le_of_sub`: the far mass of `𝒴(X₁)` is at most that of `𝒴(X₀)` plus the row sum of the difference.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Push-through: `(1 - δXS)⁻¹X = X(1 - δSX)⁻¹` when both are invertible. -/
lemma continuation_eq_mul_right (S : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℂ)
    (hL : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (hR : IsUnit (1 - (δ : ℂ) • (cplx S * X))) :
    continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹ := by
  have e : X * (1 - (δ : ℂ) • (cplx S * X)) = (1 - (δ : ℂ) • (X * cplx S)) * X := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  have hLd : IsUnit (1 - (δ : ℂ) • (X * cplx S)).det := (Matrix.isUnit_iff_isUnit_det _).1 hL
  have hRd : IsUnit (1 - (δ : ℂ) • (cplx S * X)).det := (Matrix.isUnit_iff_isUnit_det _).1 hR
  unfold continuation
  calc (1 - (δ : ℂ) • (X * cplx S))⁻¹ * X
      = (1 - (δ : ℂ) • (X * cplx S))⁻¹ * (X * (1 - (δ : ℂ) • (cplx S * X))) *
          (1 - (δ : ℂ) • (cplx S * X))⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRd, Matrix.mul_one]
    _ = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹ := by
        rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLd, Matrix.one_mul]

/-- **The difference of two continuations** (proof of Lemma 13.9):
`𝒴(X₁) - 𝒴(X₀) = (1 - δX₁S)⁻¹(X₁ - X₀)(1 - δSX₀)⁻¹`. -/
lemma continuation_sub (S : Matrix ι ι ℝ) (δ : ℝ) (X₁ X₀ : Matrix ι ι ℂ)
    (hL : IsUnit (1 - (δ : ℂ) • (X₁ * cplx S))) (hL₀ : IsUnit (1 - (δ : ℂ) • (X₀ * cplx S)))
    (hR : IsUnit (1 - (δ : ℂ) • (cplx S * X₀))) :
    continuation S δ X₁ - continuation S δ X₀ =
      (1 - (δ : ℂ) • (X₁ * cplx S))⁻¹ * (X₁ - X₀) * (1 - (δ : ℂ) • (cplx S * X₀))⁻¹ := by
  have hLd : IsUnit (1 - (δ : ℂ) • (X₁ * cplx S)).det := (Matrix.isUnit_iff_isUnit_det _).1 hL
  have hRd : IsUnit (1 - (δ : ℂ) • (cplx S * X₀)).det := (Matrix.isUnit_iff_isUnit_det _).1 hR
  rw [continuation_eq_mul_right S δ X₀ hL₀ hR]
  set L := (1 - (δ : ℂ) • (X₁ * cplx S))⁻¹
  set R := (1 - (δ : ℂ) • (cplx S * X₀))⁻¹
  have e : X₁ - X₀ = X₁ * (1 - (δ : ℂ) • (cplx S * X₀)) - (1 - (δ : ℂ) • (X₁ * cplx S)) * X₀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    abel
  rw [e, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, Matrix.mul_assoc (L * X₁),
    Matrix.mul_nonsing_inv _ hRd, Matrix.mul_one, Matrix.nonsing_inv_mul _ hLd, Matrix.one_mul]
  rfl

omit [DecidableEq ι] in
/-- Maximum row sums are submultiplicative. -/
lemma rowSum_mul_le {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : ∀ y, ∑ z, ‖A y z‖ ≤ a) (hB : ∀ z, ∑ x, ‖B z x‖ ≤ b)
    (hb : 0 ≤ b) (y : ι) : ∑ x, ‖(A * B) y x‖ ≤ a * b := by
  calc ∑ x, ‖(A * B) y x‖ ≤ ∑ x, ∑ z, ‖A y z‖ * ‖B z x‖ := Finset.sum_le_sum fun x _ => by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_mul _ _).le)
    _ = ∑ z, ‖A y z‖ * ∑ x, ‖B z x‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ z, ‖A y z‖ * b := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)
    _ = (∑ z, ‖A y z‖) * b := by rw [Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA y) hb

omit [DecidableEq ι] in
lemma rowSum_triple_le {A D B : Matrix ι ι ℂ} {a d b : ℝ} (hA : ∀ y, ∑ z, ‖A y z‖ ≤ a)
    (hD : ∀ z, ∑ w, ‖D z w‖ ≤ d) (hB : ∀ w, ∑ x, ‖B w x‖ ≤ b) (hd : 0 ≤ d) (hb : 0 ≤ b) (y : ι) :
    ∑ x, ‖(A * D * B) y x‖ ≤ a * (d * b) := by
  rw [Matrix.mul_assoc]
  exact rowSum_mul_le hA (rowSum_mul_le hD hB hb) (mul_nonneg hd hb) y

omit [Fintype ι] [DecidableEq ι] in
/-- The far mass of `Y₁` is at most that of `Y₀` plus the row sum of `Y₁ - Y₀`. -/
lemma wMass_le_of_sub (Y₁ Y₀ : Matrix ι ι ℂ) (y : ι) (T : Finset ι) {e : ℝ}
    (he : ∑ x ∈ T, ‖(Y₁ - Y₀) y x‖ ≤ e) :
    wMass Y₁ (fun _ => 1) y T ≤ wMass Y₀ (fun _ => 1) y T + e := by
  have h : wMass Y₁ (fun _ => 1) y T = wMass Y₀ (fun _ => 1) y T + wMass (Y₁ - Y₀) (fun _ => 1) y T := by
    rw [← wMass_add, add_sub_cancel]
  rw [h]
  refine add_le_add_right ((Finset.sum_le_sum fun x _ => ?_).trans he) _
  rw [mul_one]
  exact Complex.re_le_norm _

end QD.M8Tail
