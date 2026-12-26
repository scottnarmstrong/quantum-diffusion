module

public import QD.Defs.M1.Transforms
public import QD.Lib.RelNorm
public import QD.Lib.MomentKernel

/-!
# `M6DistanceClaim`: bookkeeping for the chain of continuations

Symmetry and the triangle inequality of the distance `distOpp` between two data at one time, so that both data of each
comparison lie in the neighborhood of Proposition 5.9 ("by the distance bound up to the stopping time and the lemma",
§10.4), and the sum of the comparison errors over the steps of the chain.
-/

public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- The relative norm is even. -/
lemma relNorm_neg' (Φ Y : Matrix Λ Λ ℂ) : relNorm Φ (-Y) = relNorm Φ Y := by
  unfold relNorm
  simp only [Matrix.neg_mulVec, dotProduct_neg, enorm_neg]

omit [DecidableEq Λ] in
/-- The relative norm of a difference is symmetric. -/
lemma relNorm_sub_symm (Φ A B : Matrix Λ Λ ℂ) : relNorm Φ (A - B) = relNorm Φ (B - A) := by
  rw [← relNorm_neg', neg_sub]

/-- `distOpp` is symmetric in its two data. -/
lemma distOpp_symm (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' : Λ → ℂ)
    (X X' : Matrix Λ Λ ℂ) : distOpp S 𝒬 τ Δ vs v X v' X' = distOpp S 𝒬 τ Δ vs v' X' v X := by
  unfold distOpp
  have h1 : Matrix.diagonal (fun x => v x - v' x) * 𝒬 = -(Matrix.diagonal (fun x => v' x - v x) * 𝒬) := by
    rw [← Matrix.neg_mul, Matrix.diagonal_neg]
    congr 2
    ext x
    ring
  simp only [h1, QD.Lib.Moment.matOpNorm_eq_norm, norm_neg]
  rw [norm_sub_rev X X', relNorm_sub_symm]

/-- The triangle inequality for `distOpp` (for `τ + |Δ| ≥ 0`). -/
lemma distOpp_le_add (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) {τ : ℝ} (Δ vs : ℂ) (hτ : 0 ≤ τ + ‖Δ‖)
    (v₁ v₂ v₃ : Λ → ℂ) (X₁ X₂ X₃ : Matrix Λ Λ ℂ) :
    distOpp S 𝒬 τ Δ vs v₁ X₁ v₃ X₃ ≤ distOpp S 𝒬 τ Δ vs v₁ X₁ v₂ X₂ + distOpp S 𝒬 τ Δ vs v₂ X₂ v₃ X₃ := by
  unfold distOpp
  simp only [QD.Lib.Moment.matOpNorm_eq_norm]
  set D : (Λ → ℂ) → (Λ → ℂ) → Matrix Λ Λ ℂ := fun v v' => Matrix.diagonal (fun x => v x - v' x) * 𝒬 with hD
  set Z : Matrix Λ Λ ℂ → (Λ → ℂ) → Matrix Λ Λ ℂ := fun X v => centredC S τ X (transformT 𝒬 τ Δ vs v) with hZ
  have hd : D v₁ v₃ = D v₁ v₂ + D v₂ v₃ := by
    simp only [hD, ← Matrix.add_mul, Matrix.diagonal_add]
    congr 2
    ext x
    ring
  have e1 : ENNReal.ofReal ‖D v₁ v₃‖ ≤ ENNReal.ofReal ‖D v₁ v₂‖ + ENNReal.ofReal ‖D v₂ v₃‖ := by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), hd]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  have e2 : ENNReal.ofReal ((τ + ‖Δ‖) * ‖X₁ - X₃‖) ≤
      ENNReal.ofReal ((τ + ‖Δ‖) * ‖X₁ - X₂‖) + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X₂ - X₃‖) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hτ (norm_nonneg _)) (mul_nonneg hτ (norm_nonneg _)), ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hτ)
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have e3 : relNorm (energyForm S τ ‖Δ‖) (Z X₁ v₁ - Z X₃ v₃) ≤
      relNorm (energyForm S τ ‖Δ‖) (Z X₁ v₁ - Z X₂ v₂) + relNorm (energyForm S τ ‖Δ‖) (Z X₂ v₂ - Z X₃ v₃) := by
    have h := QD.Lib.RelNorm.relNorm_add_le (energyForm S τ ‖Δ‖) (Z X₁ v₁ - Z X₂ v₂) (Z X₂ v₂ - Z X₃ v₃)
    rwa [sub_add_sub_cancel] at h
  calc _ ≤ (ENNReal.ofReal ‖D v₁ v₂‖ + ENNReal.ofReal ‖D v₂ v₃‖) +
        (ENNReal.ofReal ((τ + ‖Δ‖) * ‖X₁ - X₂‖) + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X₂ - X₃‖)) +
        (relNorm (energyForm S τ ‖Δ‖) (Z X₁ v₁ - Z X₂ v₂) + relNorm (energyForm S τ ‖Δ‖) (Z X₂ v₂ - Z X₃ v₃)) :=
        add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

/-- The continued data of a comparison lie within `ε₁ + ε₂` of the reference. -/
lemma cont_near (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) {τ : ℝ} (Δ vs : ℂ) (hτ : 0 ≤ τ + ‖Δ‖)
    (v va : Λ → ℂ) (X Y K : Matrix Λ Λ ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hnew : distOpp S 𝒬 τ Δ vs v X (fun _ => vs) K ≤ ENNReal.ofReal ε₁)
    (hcmp : distOpp S 𝒬 τ Δ vs v X va Y ≤ ENNReal.ofReal ε₂) :
    distOpp S 𝒬 τ Δ vs va Y (fun _ => vs) K ≤ ENNReal.ofReal (ε₁ + ε₂) := by
  have h := distOpp_le_add S 𝒬 Δ vs hτ va v (fun _ => vs) Y X K
  have h2 : distOpp S 𝒬 τ Δ vs va Y v X = distOpp S 𝒬 τ Δ vs v X va Y := distOpp_symm S 𝒬 τ Δ vs va v Y X
  rw [h2] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_add hε₁ hε₂, add_comm (ENNReal.ofReal ε₁)]
  exact add_le_add hcmp hnew

/-- The sum of the comparison errors over `k` steps. -/
lemma sum_Icc_le {f : ℕ → ℝ≥0∞} {k : ℕ} {ε : ℝ} (h : ∀ j, 1 ≤ j → j ≤ k → f j ≤ ENNReal.ofReal ε) :
    ∑ j ∈ Finset.Icc 1 k, f j ≤ ENNReal.ofReal (k * ε) := by
  calc ∑ j ∈ Finset.Icc 1 k, f j ≤ ∑ _j ∈ Finset.Icc 1 k, ENNReal.ofReal ε :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
    _ = ENNReal.ofReal (k * ε) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QD.M6DistanceClaim
