module

public import QD.Lib.ContinuationMap

/-!
# Lemma 10.7: algebra of the continuation ((10.26), §10.4)

The continuation is a semigroup, `𝒴_{δ}(𝒴_{δ_a}(X)) = 𝒴_{δ + δ_a}(X)`, and two data continued to the same horizon differ by the
difference of the continued data between the undone factors: `A - B = (1 - δAS)(𝒴_δ(A) - 𝒴_δ(B))(1 - δSB)`. Hence the matrix
part of the distance at a time reached is controlled by the increment of `𝒴` to a fixed horizon `s' ≥ s` (no mesh is needed
for this part).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The semigroup property of the continuation. -/
lemma continuation_continuation (S : Matrix n n ℝ) (δ δa : ℝ) (X : Matrix n n ℂ)
    (ha : IsUnit (1 - (δa : ℂ) • (X * cplx S))) (hb : IsUnit (1 - ((δ + δa : ℝ) : ℂ) • (X * cplx S))) :
    IsUnit (1 - (δ : ℂ) • (continuation S δa X * cplx S)) ∧
      continuation S δ (continuation S δa X) = continuation S (δ + δa) X := by
  set R := 1 - (δa : ℂ) • (X * cplx S) with hR
  set R' := 1 - ((δ + δa : ℝ) : ℂ) • (X * cplx S) with hR'
  have hRd := (Matrix.isUnit_iff_isUnit_det _).1 ha
  have hR'd := (Matrix.isUnit_iff_isUnit_det _).1 hb
  have key : 1 - (δ : ℂ) • (continuation S δa X * cplx S) = R⁻¹ * R' := by
    have e : R⁻¹ * R' = R⁻¹ * (R - (δ : ℂ) • (X * cplx S)) := by
      congr 1
      rw [hR', hR]
      push_cast
      rw [add_smul]
      abel
    rw [e, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hRd, Matrix.mul_smul, continuation, Matrix.mul_assoc]
  have hu : IsUnit (R⁻¹ * R') :=
    ((Matrix.isUnit_nonsing_inv_iff).2 ha).mul hb
  refine ⟨key ▸ hu, ?_⟩
  rw [continuation, key, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hRd, continuation, Matrix.mul_assoc,
    ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hRd, Matrix.one_mul]
  rfl

/-- Two data continued to the same horizon: `A - B = (1 - δAS)(𝒴_δ(A) - 𝒴_δ(B))(1 - δSB)`. -/
lemma sub_eq_factor (S : Matrix n n ℝ) (δ : ℝ) (A B : Matrix n n ℂ) (hA : IsUnit (1 - (δ : ℂ) • (A * cplx S)))
    (hB : IsUnit (1 - (δ : ℂ) • (B * cplx S))) :
    A - B = (1 - (δ : ℂ) • (A * cplx S)) * (continuation S δ A - continuation S δ B) * (1 - (δ : ℂ) • (cplx S * B)) := by
  obtain ⟨hB', eB⟩ := QD.Lib.ContinuationMap.continuation_swap S δ B hB
  have hAd := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hB'
  rw [eB, continuation]
  set R := 1 - (δ : ℂ) • (A * cplx S) with hR
  set R' := 1 - (δ : ℂ) • (cplx S * B) with hR'
  have h1 : R * (R⁻¹ * A) = A := Matrix.mul_nonsing_inv_cancel_left _ _ hAd
  have h2 : B * R'⁻¹ * R' = B := Matrix.nonsing_inv_mul_cancel_right _ _ hBd
  calc A - B = A * R' - R * B := by
        rw [hR, hR']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        abel
    _ = R * (R⁻¹ * A) * R' - R * (B * R'⁻¹ * R') := by rw [h1, h2]
    _ = R * (R⁻¹ * A - B * R'⁻¹) * R' := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The matrix part at a time reached from the increment of the continued data to a horizon `s' = s + δ`. -/
lemma norm_sub_continuation_le (S : Matrix n n ℝ) (δ δa : ℝ) (A X : Matrix n n ℂ)
    (hA : IsUnit (1 - (δ : ℂ) • (A * cplx S))) (ha : IsUnit (1 - (δa : ℂ) • (X * cplx S)))
    (hb : IsUnit (1 - ((δ + δa : ℝ) : ℂ) • (X * cplx S))) :
    ‖A - continuation S δa X‖ ≤ ‖1 - (δ : ℂ) • (A * cplx S)‖ * ‖continuation S δ A - continuation S (δ + δa) X‖ *
      ‖1 - (δ : ℂ) • (cplx S * continuation S δa X)‖ := by
  obtain ⟨hu, e⟩ := continuation_continuation S δ δa X ha hb
  rw [sub_eq_factor S δ A _ hA hu, e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

end QD.M6Relative
