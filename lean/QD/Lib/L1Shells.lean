module

public import QD.Defs.M14.Shells
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: membership in the `ℓ¹` shells and balls of Definition 19.1, and the Euclidean norm `vecNorm2`

The finite sets `QD.shellSet` and `QD.shellBall` are filters of a box; the box condition is
automatic. `vecNorm2` is the norm of `EuclideanSpace`, so it satisfies the triangle inequality and is bounded by `matOpNorm`.
-/

public section

open scoped Matrix

namespace QD.Lib.L1Shells

/-- A filter of the box of radius `k` whose predicate forces `|x - x₀|₁ ≤ k` is the predicate itself. -/
lemma mem_filter_box {x₀ x : Site} {k : ℤ} {p : Site → Prop} [DecidablePred p] (h : p x → Site.norm1 (x - x₀) ≤ k) :
    x ∈ (Finset.Icc (x₀ - fun _ => k) (x₀ + fun _ => k)).filter p ↔ p x := by
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hp
  have key : ∀ i : Fin 3, |x i - x₀ i| ≤ k := fun i =>
    le_trans (Finset.single_le_sum (f := fun i => |(x - x₀) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (h hp)
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (key i)).1
    simp only [Pi.sub_apply]
    omega
  · have := (abs_le.1 (key i)).2
    simp only [Pi.add_apply]
    omega

/-- Membership in the shell `𝒮_k`. -/
lemma mem_shellSet {x₀ x : Site} {k : ℕ} : x ∈ shellSet x₀ k ↔ Site.norm1 (x - x₀) = k :=
  mem_filter_box fun h => h.le

/-- Membership in the ball `𝖢`. -/
lemma mem_shellBall {x₀ x : Site} {l : ℕ} : x ∈ shellBall x₀ l ↔ Site.norm1 (x - x₀) ≤ l :=
  mem_filter_box fun h => h

section Norm

variable {m n : Type*} [Fintype m] [Fintype n]

lemma vecNorm2_eq_norm (u : n → ℂ) : vecNorm2 u = ‖WithLp.toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vecNorm2_nonneg (u : n → ℂ) : 0 ≤ vecNorm2 u :=
  Real.sqrt_nonneg _

lemma vecNorm2_sq (u : n → ℂ) : vecNorm2 u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma vecNorm2_add_le (u v : n → ℂ) : vecNorm2 (u + v) ≤ vecNorm2 u + vecNorm2 v := by
  simp only [vecNorm2_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vecNorm2_sub_le (u v : n → ℂ) : vecNorm2 (u - v) ≤ vecNorm2 u + vecNorm2 v := by
  simp only [vecNorm2_eq_norm, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma vecNorm2_smul (c : ℂ) (u : n → ℂ) : vecNorm2 (c • u) = ‖c‖ * vecNorm2 u := by
  simp only [vecNorm2_eq_norm, WithLp.toLp_smul]
  exact norm_smul _ _

/-- `‖A u‖ ≤ ‖A‖ ‖u‖` for the operator norm `matOpNorm`. -/
lemma vecNorm2_mulVec_le [DecidableEq n] (A : Matrix n n ℂ) (u : n → ℂ) :
    vecNorm2 (A *ᵥ u) ≤ matOpNorm A * vecNorm2 u := by
  rw [vecNorm2_eq_norm, vecNorm2_eq_norm, matOpNorm, ← Matrix.toEuclideanCLM_toLp (𝕜 := ℂ)]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

/-- A bound `‖A u‖ ≤ B ‖u‖` on all vectors bounds `matOpNorm A`. -/
lemma matOpNorm_le_of_vecNorm2 [DecidableEq n] (A : Matrix n n ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : n → ℂ, vecNorm2 (A *ᵥ u) ≤ B * vecNorm2 u) : matOpNorm A ≤ B := by
  rw [matOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have hx := h (WithLp.ofLp x)
  rwa [vecNorm2_eq_norm, vecNorm2_eq_norm, ← Matrix.toEuclideanCLM_toLp (𝕜 := ℂ), WithLp.toLp_ofLp] at hx

/-- `‖A^* y‖ ≤ B ‖y‖` from `‖A u‖ ≤ B ‖u‖`, for a rectangular matrix. -/
lemma vecNorm2_conjTranspose_le (A : Matrix m n ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : n → ℂ, vecNorm2 (A *ᵥ u) ≤ B * vecNorm2 u) (y : m → ℂ) : vecNorm2 (Aᴴ *ᵥ y) ≤ B * vecNorm2 y := by
  set v := Aᴴ *ᵥ y with hv
  have h1 : vecNorm2 v ^ 2 ≤ vecNorm2 y * vecNorm2 (A *ᵥ v) := by
    have e : inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v) = inner ℂ (WithLp.toLp 2 y) (WithLp.toLp 2 (A *ᵥ v)) := by
      have e2 : star y ᵥ* A = star v := by
        rw [hv, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm (A *ᵥ v),
        Matrix.dotProduct_mulVec, e2, dotProduct_comm]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y) (WithLp.toLp 2 (A *ᵥ v))
    rw [← e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
    simpa only [vecNorm2_eq_norm] using h2
  have h3 : vecNorm2 v * vecNorm2 v ≤ vecNorm2 v * (B * vecNorm2 y) := by
    rw [← sq]
    refine h1.trans ((mul_le_mul_of_nonneg_left (h v) (vecNorm2_nonneg y)).trans_eq ?_)
    ring
  rcases (vecNorm2_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hB (vecNorm2_nonneg y)
  · exact le_of_mul_le_mul_left h3 h0

end Norm

end QD.Lib.L1Shells
