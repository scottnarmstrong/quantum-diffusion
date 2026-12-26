module

public import QD.Defs.M1.Transforms
public import QD.Lib.MatrixBasics
public import QD.Lib.RelNorm

/-!
# Library: symmetry and the triangle inequality for the distances `distOpp` and `distSame`
-/

public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma relNorm_sub_comm (Φ A B : Matrix n n ℂ) : relNorm Φ (A - B) = relNorm Φ (B - A) := by
  rw [← QD.Lib.MatrixBasics.relNorm_neg, neg_sub]

/-- The distance `distOpp` is symmetric. -/
lemma distOpp_comm (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v : n → ℂ) (X : Matrix n n ℂ)
    (v' : n → ℂ) (X' : Matrix n n ℂ) :
    distOpp S 𝒬 τ Δ vs v X v' X' = distOpp S 𝒬 τ Δ vs v' X' v X := by
  have e : Matrix.diagonal (fun x => v x - v' x) * 𝒬 = -(Matrix.diagonal (fun x => v' x - v x) * 𝒬) := by
    rw [← Matrix.neg_mul, Matrix.diagonal_neg]
    congr 2
    funext x
    ring
  have hm : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  rw [distOpp, distOpp, e, hm, hm, hm, hm, norm_neg, norm_sub_rev X, relNorm_sub_comm]

/-- The triangle inequality for `distOpp`. -/
lemma distOpp_triangle (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) {τ : ℝ} (Δ vs : ℂ) (hτ : 0 ≤ τ + ‖Δ‖)
    (v : n → ℂ) (X : Matrix n n ℂ) (v' : n → ℂ) (X' : Matrix n n ℂ) (v'' : n → ℂ) (X'' : Matrix n n ℂ) :
    distOpp S 𝒬 τ Δ vs v X v'' X'' ≤ distOpp S 𝒬 τ Δ vs v X v' X' + distOpp S 𝒬 τ Δ vs v' X' v'' X'' := by
  have hm : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  have e1 : Matrix.diagonal (fun x => v x - v'' x) * 𝒬 =
      Matrix.diagonal (fun x => v x - v' x) * 𝒬 + Matrix.diagonal (fun x => v' x - v'' x) * 𝒬 := by
    rw [← Matrix.add_mul, Matrix.diagonal_add]
    congr 2
    funext x
    ring
  have h1 : ENNReal.ofReal ‖Matrix.diagonal (fun x => v x - v'' x) * 𝒬‖ ≤
      ENNReal.ofReal ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ +
        ENNReal.ofReal ‖Matrix.diagonal (fun x => v' x - v'' x) * 𝒬‖ := by
    rw [e1]
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ENNReal.ofReal_add_le
  have h2 : ENNReal.ofReal ((τ + ‖Δ‖) * ‖X - X''‖) ≤
      ENNReal.ofReal ((τ + ‖Δ‖) * ‖X - X'‖) + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X' - X''‖) := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hτ
  set T := fun w => transformT 𝒬 τ Δ vs w
  have h3 : relNorm (energyForm S τ ‖Δ‖) (centredC S τ X (T v) - centredC S τ X'' (T v'')) ≤
      relNorm (energyForm S τ ‖Δ‖) (centredC S τ X (T v) - centredC S τ X' (T v')) +
        relNorm (energyForm S τ ‖Δ‖) (centredC S τ X' (T v') - centredC S τ X'' (T v'')) := by
    rw [show centredC S τ X (T v) - centredC S τ X'' (T v'') = (centredC S τ X (T v) - centredC S τ X' (T v')) +
      (centredC S τ X' (T v') - centredC S τ X'' (T v'')) by abel]
    exact QD.Lib.RelNorm.relNorm_add_le _ _ _
  rw [distOpp, distOpp, distOpp, hm, hm, hm, hm, hm, hm]
  calc _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- The triangle inequality for `distSame`. -/
lemma distSame_triangle {τ η : ℝ} (h : 0 ≤ τ + η) (X X' X'' : Matrix n n ℂ) :
    distSame τ η X X'' ≤ distSame τ η X X' + distSame τ η X' X'' := by
  have hm : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  rw [distSame, distSame, distSame, hm, hm, hm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) h

end QD.Lib
