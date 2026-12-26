module

public import QD.Defs.M12.Packets
public import QD.Defs.M11.Response
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Lib.ResponseForms

/-!
# Proposition 17.1: the normalized test expressions move by at most the operator norm of the change of matrix

proof of Proposition 17.1 (Step 4: "After normalization the two test estimates change by at most `CJ^{-0.1+6ν}`") and
  (Step 5: the changes over a mesh cube). For matrices `Y, Y'` on the sites and samples `f_{i,r}`:

* `scaledNorm_mulVec_le`: `‖Y φ‖_{(r)} ≤ ‖Y‖ ‖φ‖_{(r)}`;
* `matOpNorm_transpose`: `‖Yᵀ‖ = ‖Y‖`;
* `norm_testPairing_sub_le`: `|⟨f₂, Y f₁⟩_r - ⟨f₂, Y' f₁⟩_r| ≤ r^{-2} ‖Y - Y'‖ ‖f_{2,r}‖_{(r)} ‖f_{1,r}‖_{(r)}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma scaledNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (φ : ι → ℂ) : 0 ≤ scaledNorm r φ :=
  mul_nonneg (Real.rpow_nonneg hr _) (Real.sqrt_nonneg _)

/-- `‖Y φ‖_{(r)} ≤ ‖Y‖ ‖φ‖_{(r)}`. -/
lemma scaledNorm_mulVec_le {r : ℝ} (hr : 0 ≤ r) (Y : Matrix ι ι ℂ) (φ : ι → ℂ) :
    scaledNorm r (Y *ᵥ φ) ≤ matOpNorm Y * scaledNorm r φ := by
  unfold scaledNorm
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (QD.Lib.ResponseForms.sqrt_sum_mulVec_le Y φ) (Real.rpow_nonneg hr _)

omit [DecidableEq ι] in
/-- `‖c φ‖_{(r)} = |c| ‖φ‖_{(r)}`. -/
lemma scaledNorm_smul (r : ℝ) (c : ℂ) (φ : ι → ℂ) : scaledNorm r (c • φ) = ‖c‖ * scaledNorm r φ := by
  unfold scaledNorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  ring

omit [DecidableEq ι] in
/-- The triangle inequality for `‖·‖_{(r)}`. -/
lemma scaledNorm_add_le {r : ℝ} (hr : 0 ≤ r) (φ ψ : ι → ℂ) :
    scaledNorm r (φ + ψ) ≤ scaledNorm r φ + scaledNorm r ψ := by
  unfold scaledNorm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr _)
  have h := norm_add_le (WithLp.toLp 2 φ : EuclideanSpace ℂ ι) (WithLp.toLp 2 ψ)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa using h

omit [DecidableEq ι] in
lemma scaledNorm_sub_le {r : ℝ} (hr : 0 ≤ r) (φ ψ χ : ι → ℂ) :
    scaledNorm r (φ - χ) ≤ scaledNorm r (φ - ψ) + scaledNorm r (ψ - χ) := by
  have h := scaledNorm_add_le hr (φ - ψ) (ψ - χ)
  rwa [sub_add_sub_cancel] at h

/-- `‖Yᵀ‖ ≤ ‖Y‖`: `Yᵀ v` is the conjugate of `Yᴴ v̄`. -/
lemma matOpNorm_transpose_le (Y : Matrix ι ι ℂ) : matOpNorm Yᵀ ≤ matOpNorm Y := by
  have hY : matOpNorm Yᴴ = matOpNorm Y := Matrix.l2_opNorm_conjTranspose Y
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold matOpNorm; exact norm_nonneg _) fun x => ?_
  have hconj : ∀ i, (Yᵀ *ᵥ x.ofLp) i = star ((Yᴴ *ᵥ fun j => star (x.ofLp j)) i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star]
  have h := QD.Lib.ResponseForms.sqrt_sum_mulVec_le Yᴴ fun j => star (x.ofLp j)
  simp only [norm_star] at h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← hY]
  simp only [Matrix.ofLp_toEuclideanCLM, hconj, norm_star]
  exact h

/-- `‖Yᵀ‖ = ‖Y‖`. -/
lemma matOpNorm_transpose (Y : Matrix ι ι ℂ) : matOpNorm Yᵀ = matOpNorm Y := by
  refine le_antisymm (matOpNorm_transpose_le Y) ?_
  have h := matOpNorm_transpose_le Yᵀ
  rwa [Matrix.transpose_transpose] at h

variable {Λ : Finset Site}

lemma testPairing_sub (r : ℝ) (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y Y' : Matrix Λ Λ ℂ) :
    testPairing r f₂ Y f₁ - testPairing r f₂ Y' f₁ = testPairing r f₂ (Y - Y') f₁ := by
  unfold testPairing
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply]
  ring

/-- The pairing is `r^{-5}` times a sum of `f_{2,r}` against `Y f_{1,r}`. -/
lemma testPairing_eq (r : ℝ) (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Matrix Λ Λ ℂ) :
    testPairing r f₂ Y f₁ = ((r ^ (-5 : ℤ) : ℝ) : ℂ) *
      ∑ x : Λ, sampleScaled r f₂ x.1 * (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) x := by
  unfold testPairing
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **The pairing moves by at most the operator norm**: `|⟨f₂, Y f₁⟩_r| ≤ r^{-2} ‖Y‖ ‖f_{2,r}‖_{(r)} ‖f_{1,r}‖_{(r)}`. -/
lemma norm_testPairing_le {r : ℝ} (hr : 0 < r) (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Matrix Λ Λ ℂ) :
    ‖testPairing r f₂ Y f₁‖ ≤ r ^ (-2 : ℤ) * matOpNorm Y * scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
      scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) := by
  set a : Λ → ℂ := fun x => sampleScaled r f₂ x.1
  set v : Λ → ℂ := fun y => sampleScaled r f₁ y.1
  rw [testPairing_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _)]
  have hcs : ‖∑ x : Λ, a x * (Y *ᵥ v) x‖ ≤ √(∑ x, ‖a x‖ ^ 2) * √(∑ x, ‖(Y *ᵥ v) x‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hY := QD.Lib.ResponseForms.sqrt_sum_mulVec_le Y v
  have hr32 : r ^ (-(3 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) = r ^ (-3 : ℤ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_intCast]
    norm_num
  have hr5 : (r ^ (-5 : ℤ) : ℝ) = r ^ (-2 : ℤ) * r ^ (-3 : ℤ) := by
    rw [← zpow_add₀ hr.ne']
    norm_num
  unfold scaledNorm
  calc r ^ (-5 : ℤ) * ‖∑ x : Λ, a x * (Y *ᵥ v) x‖
      ≤ r ^ (-5 : ℤ) * (√(∑ x, ‖a x‖ ^ 2) * (matOpNorm Y * √(∑ x, ‖v x‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)))
          (zpow_nonneg hr.le _)
    _ = r ^ (-2 : ℤ) * matOpNorm Y * (r ^ (-(3 / 2 : ℝ)) * √(∑ x, ‖a x‖ ^ 2)) *
          (r ^ (-(3 / 2 : ℝ)) * √(∑ x, ‖v x‖ ^ 2)) := by
        rw [hr5, ← hr32]
        ring

/-- **The normalized vector moves by at most the operator norm**:
`‖r^{-2} Y φ - r^{-2} Y' φ‖_{(r)} ≤ r^{-2} ‖Y - Y'‖ ‖φ‖_{(r)}`. -/
lemma scaledNorm_smul_mulVec_sub_le {r : ℝ} (hr : 0 < r) (Y Y' : Matrix Λ Λ ℂ) (φ : Λ → ℂ) :
    scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ φ) - ((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y' *ᵥ φ)) ≤
      r ^ (-2 : ℤ) * matOpNorm (Y - Y') * scaledNorm r φ := by
  rw [← smul_sub, ← Matrix.sub_mulVec, scaledNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (zpow_nonneg hr.le _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaledNorm_mulVec_le hr.le _ _) (zpow_nonneg hr.le _)

/-- **Transfer of the first line** of (17.4) from `Y'` to `Y`. -/
lemma norm_testPairing_sub_le_of {r : ℝ} (hr : 0 < r) {f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ} {Y Y' : Matrix Λ Λ ℂ}
    {target : ℂ} {ε δ : ℝ} (hδ : matOpNorm (Y - Y') ≤ δ) (h : ‖testPairing r f₂ Y' f₁ - target‖ ≤ ε) :
    ‖testPairing r f₂ Y f₁ - target‖ ≤ ε + r ^ (-2 : ℤ) * δ * scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
      scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) := by
  have e : testPairing r f₂ Y f₁ - target = (testPairing r f₂ Y' f₁ - target) + testPairing r f₂ (Y - Y') f₁ := by
    rw [← testPairing_sub]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h ((norm_testPairing_le hr f₂ f₁ _).trans ?_))
  have h2 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₂ x.1)
  have h1 := scaledNorm_nonneg hr.le (fun x : Λ => sampleScaled r f₁ x.1)
  gcongr

/-- **Transfer of the second line** of (17.4) from `Y'` to `Y`, one vector. -/
lemma scaledNorm_smul_mulVec_sub_le_of {r : ℝ} (hr : 0 < r) {Y Y' : Matrix Λ Λ ℂ} {φ w : Λ → ℂ} {δ : ℝ}
    (hδ : matOpNorm (Y - Y') ≤ δ) :
    scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ φ) - w) ≤
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y' *ᵥ φ) - w) + r ^ (-2 : ℤ) * δ * scaledNorm r φ := by
  have h := scaledNorm_sub_le hr.le (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ φ)) (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y' *ᵥ φ)) w
  refine h.trans ?_
  rw [add_comm]
  refine add_le_add_right ((scaledNorm_smul_mulVec_sub_le hr Y Y' φ).trans ?_) _
  have := scaledNorm_nonneg hr.le φ
  have := zpow_nonneg hr.le (-2 : ℤ) (a := r)
  gcongr

/-- The transpose of a difference has the same operator norm. -/
lemma matOpNorm_transpose_sub (Y Y' : Matrix Λ Λ ℂ) : matOpNorm (Yᵀ - Y'ᵀ) = matOpNorm (Y - Y') := by
  rw [← Matrix.transpose_sub, matOpNorm_transpose]

end QD.PResponse
