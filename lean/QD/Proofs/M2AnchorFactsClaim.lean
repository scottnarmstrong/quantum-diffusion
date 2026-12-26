module

public import QD.Statements.M2.M2AnchorFactsClaim
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed

/-!
# Proof of the claim `M2AnchorFactsClaim` (the anchored parts)

§6.6.
-/

@[expose] public section

open scoped Matrix

namespace QD.M2AnchorFactsClaim

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The vector `eₓ - e_o`. -/
def diffVec (x o : σ) : σ → ℂ := (Pi.single x 1 : σ → ℂ) - (Pi.single o 1 : σ → ℂ)

lemma one_dotProduct_diffVec (x o : σ) : (fun _ => (1 : ℂ)) ⬝ᵥ diffVec x o = 0 := by
  simp [diffVec, dotProduct_sub, dotProduct_single]

lemma diffVec_dotProduct_one (x o : σ) : diffVec x o ⬝ᵥ (fun _ => (1 : ℂ)) = 0 := by
  rw [dotProduct_comm, one_dotProduct_diffVec]

lemma norm_toLp_single (x : σ) : ‖WithLp.toLp 2 (Pi.single x 1 : σ → ℂ)‖ = 1 := by
  simp

lemma norm_toLp_diffVec_le (x o : σ) : ‖WithLp.toLp 2 (diffVec x o)‖ ≤ √2 := by
  have h : WithLp.toLp 2 (diffVec x o) =
      EuclideanSpace.single x (1 : ℂ) - EuclideanSpace.single o (1 : ℂ) := rfl
  rw [h]
  by_cases hx : x = o
  · simp [hx]
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [@norm_sub_sq ℂ]
    simp [EuclideanSpace.inner_single_left, hx]
    norm_num

lemma matOpNorm_vecMulVec_le (u v : σ → ℂ) (hv : star v = v) :
    matOpNorm (Matrix.vecMulVec u v) ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.vecMulVec u v) =
      InnerProductSpace.rankOne ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
    refine ContinuousLinearMap.ext fun z => ?_
    apply (WithLp.linearEquiv 2 ℂ (σ → ℂ)).injective
    simp [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, hv, dotProduct_comm]
  rw [matOpNorm, h, InnerProductSpace.norm_rankOne]

lemma matOpNorm_sum_smul_le {ι : Type*} (P : Finset ι) (c : ι → ℂ) (A : ι → Matrix σ σ ℂ) (C : ℝ)
    (hA : ∀ p ∈ P, matOpNorm (A p) ≤ C) : matOpNorm (∑ p ∈ P, c p • A p) ≤ C * ∑ p ∈ P, ‖c p‖ := by
  unfold matOpNorm at hA ⊢
  rw [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [map_smul, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hA p hp) (norm_nonneg _)

omit [Fintype σ] in
lemma star_single_one (x : σ) : star (Pi.single x 1 : σ → ℂ) = Pi.single x 1 := by
  rw [← Pi.single_star, star_one]

omit [Fintype σ] in
lemma star_diffVec (x o : σ) : star (diffVec x o) = diffVec x o := by
  rw [diffVec, star_sub, star_single_one, star_single_one]

omit [DecidableEq σ] in
lemma sum_smul_vecMulVec_apply (Z : Matrix σ σ ℂ) (u v : σ → σ → ℂ) (a b : σ) :
    (∑ p : σ × σ, Z p.1 p.2 • Matrix.vecMulVec (u p.1) (v p.2)) a b =
      ∑ x, u x a * ∑ y, Z x y * v y b := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

lemma sum_mul_single (f : σ → ℂ) (b : σ) : ∑ y, f y * (Pi.single y 1 : σ → ℂ) b = f b := by
  simp [Pi.single_apply]

lemma sum_diffVec_mul (f : σ → ℂ) (o a : σ) (hf : ∑ x, f x = 0) :
    ∑ x, diffVec x o a * f x = f a := by
  simp [diffVec, sub_mul, Pi.single_apply, hf]

theorem proof : QD.M2AnchorFactsClaim.Stmt := by
  intro n Λ _ Z o
  refine ⟨fun hZ => ?_, fun P => ⟨?_, ?_⟩, fun hZ => ?_, fun P => ⟨?_, ?_⟩⟩
  · obtain ⟨hrow, hcol⟩ := hZ
    have hr : ∀ x, ∑ y, Z x y = 0 := fun x => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hrow x
    have hc : ∀ y, ∑ x, Z x y = 0 := fun y => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hcol y
    ext a b
    change (∑ p : Λ × Λ, Z p.1 p.2 • Matrix.vecMulVec (diffVec p.1 o) (diffVec p.2 o)) a b = Z a b
    rw [sum_smul_vecMulVec_apply Z (fun x => diffVec x o) (fun y => diffVec y o)]
    have h1 : ∀ x, ∑ y, Z x y * diffVec y o b = Z x b := fun x => by
      simp_rw [mul_comm (Z x _)]
      exact sum_diffVec_mul (Z x) o b (hr x)
    simp_rw [h1]
    exact sum_diffVec_mul (fun x => Z x b) o a (hc b)
  · change HasZeroSums (∑ p ∈ P, Z p.1 p.2 • Matrix.vecMulVec (diffVec p.1 o) (diffVec p.2 o))
    constructor
    · simp [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, diffVec_dotProduct_one]
    · simp [Matrix.vecMul_sum, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, one_dotProduct_diffVec]
  · refine matOpNorm_sum_smul_le P (fun p => Z p.1 p.2)
      (fun p => Matrix.vecMulVec (diffVec p.1 o) (diffVec p.2 o)) 2 fun p _ => ?_
    refine (matOpNorm_vecMulVec_le _ _ (star_diffVec _ _)).trans ?_
    refine (mul_le_mul (norm_toLp_diffVec_le _ _) (norm_toLp_diffVec_le _ _) (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt zero_le_two
  · have hc : ∀ y, ∑ x, Z x y = 0 := fun y => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hZ y
    ext a b
    change (∑ p : Λ × Λ, Z p.1 p.2 • Matrix.vecMulVec (diffVec p.1 o) (Pi.single p.2 1 : Λ → ℂ)) a b = Z a b
    rw [sum_smul_vecMulVec_apply Z (fun x => diffVec x o) (fun y => (Pi.single y 1 : Λ → ℂ))]
    simp_rw [sum_mul_single]
    exact sum_diffVec_mul (fun x => Z x b) o a (hc b)
  · change (fun _ => (1 : ℂ)) ᵥ* (∑ p ∈ P, Z p.1 p.2 • Matrix.vecMulVec (diffVec p.1 o) (Pi.single p.2 1)) = 0
    simp [Matrix.vecMul_sum, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, one_dotProduct_diffVec]
  · refine matOpNorm_sum_smul_le P (fun p => Z p.1 p.2)
      (fun p => Matrix.vecMulVec (diffVec p.1 o) (Pi.single p.2 1)) (√2) fun p _ => ?_
    refine (matOpNorm_vecMulVec_le _ _ (star_single_one _)).trans ?_
    rw [norm_toLp_single, mul_one]
    exact norm_toLp_diffVec_le _ _

end QD.M2AnchorFactsClaim
