module

public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.Walk
public import QD.Lib.CellAverage
public import QD.Lib.TransferSums

/-!
# Lemma 5.8: the algebra of the sums and the relative norm of the removed diagonal

The facts about the grid average and the two norm bounds come from `QD.Lib.CellAverage`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace QD.M1Sums

open QD.Lib.TransferSums

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `T_τᵗ𝟙 = 𝟙 + τ/(Δ + τv_*) 𝒬(v - v_*𝟙)`. -/
lemma transpose_transformT_one {𝒬 : Matrix n n ℂ} (hQT : 𝒬ᵀ = 𝒬) (τ : ℝ) (Δ vs : ℂ) (v : n → ℂ) :
    (transformT 𝒬 τ Δ vs v)ᵀ *ᵥ 1 = 1 + ((τ : ℂ) / (Δ + τ * vs)) • (𝒬 *ᵥ fun x => v x - vs) := by
  rw [transformT, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hQT,
    Matrix.diagonal_transpose, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  congr 3
  funext x
  simp [Matrix.mulVec_diagonal]

/-- Lemma 5.8. -/
theorem core (hwalk : QD.WalkScalarClaim.Stmt) : QD.M1Sums.Stmt := by
  intro cstar hc0 hc12 a b ha hab hb
  obtain ⟨c₀, C₀, hc₀, -, -, htwo⟩ := hwalk a b ha hab hb
  refine ⟨(c₀ ^ 4)⁻¹, by positivity, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E₁ E₂ η hE₁ hE₂ hη0 hη1 s hs0 hs1 S 𝒬 z₁ z₂ m₁ m₂ Δ vs τ hpos T v X hW
  have hτ : 0 ≤ τ := sub_nonneg.2 hs1
  have H := htwo E₁ E₂ η hE₁ hE₂ hη0 hη1 true false s hs0 hs1
  have hL : (1 - cplx S).PosSemidef := (H.2.1 cstar hc0 hc12 Λ hΛ c hc hdeg).2.1
  obtain ⟨hvs, hlam, hre, -, hsym⟩ : vs ≠ 0 ∧ walkLambda m₁ m₂ = 1 + Δ / vs ∧ c₀ ≤ vs.re ∧ ‖vs‖ ≤ C₀ ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c₀ * (‖Δ‖ + τ + 1 - u) ≤ ‖walkLambda m₁ m₂ - s * u‖ ∧
        ‖walkLambda m₁ m₂ - s * u‖ ≤ C₀ * (‖Δ‖ + τ + 1 - u) := H.2.2.1 rfl rfl
  have hlow : c₀ ^ 2 * (‖Δ‖ + τ) ≤ ‖Δ + τ * vs‖ := by
    have h1 := (hsym 1 zero_le_one le_rfl).1
    have e : walkLambda m₁ m₂ - (s : ℂ) * (1 : ℝ) = (Δ + τ * vs) / vs := by
      rw [hlam, eq_div_iff hvs, sub_mul, add_mul, div_mul_cancel₀ _ hvs]
      simp only [τ]
      push_cast
      ring
    rw [e, norm_div, le_div_iff₀ (norm_pos_iff.2 hvs), add_sub_cancel_right] at h1
    refine le_trans ?_ h1
    rw [sq, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hre.trans (Complex.re_le_norm _)) (mul_nonneg hc₀.le hpos.le)
  have hd : Δ + τ * vs ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (pow_pos hc₀ 2) hpos) hlow)
  have hS : (cplx S)ᵀ = cplx S := by
    ext x y
    simp only [Matrix.transpose_apply, cplx, Matrix.map_apply, S]
    rw [QD.Lib.Walk.walkMatrix_symm]
  have hS1 : cplx S *ᵥ 1 = 1 := by
    funext x
    have h := congrArg (fun t : ℝ => (t : ℂ)) (QD.Lib.Walk.walkMatrix_row_sum (cf := c) x)
    simpa [Matrix.mulVec, dotProduct, cplx, S] using h
  have hQ1 : 𝒬 *ᵥ 1 = 1 := QD.Lib.cellAverage_mulVec_one 𝒢
  have hQT : 𝒬ᵀ = 𝒬 := QD.Lib.cellAverage_transpose 𝒢
  have hC := sums_centredC hS hS1 hQ1 hd hW
  have hcirc : ∀ (u : Λ → ℂ) (Y : Matrix Λ Λ ℂ), centredC S τ Y (T u) - centredCirc S τ Δ vs Y (T u) =
      alphaTau τ Δ vs • Matrix.diagonal ((T u)ᵀ *ᵥ 1) := fun u Y => sub_sub_cancel _ _
  have hdiag : ∀ u : Λ → ℂ, Matrix.diagonal u *ᵥ 1 = u := fun u => by
    funext x
    simp [Matrix.mulVec_diagonal]
  refine ⟨?_, fun v' X' hW' => ?_⟩
  · have hC1 : centredCirc S τ Δ vs X (T v) *ᵥ 1 = 0 := by
      rw [centredCirc, Matrix.sub_mulVec, Matrix.smul_mulVec]
      change _ - _ • (Matrix.diagonal ((T v)ᵀ *ᵥ 1) *ᵥ 1) = 0
      rw [hdiag, hC.1, sub_self]
    have hC2 : (centredCirc S τ Δ vs X (T v))ᵀ *ᵥ 1 = 0 := by
      rw [centredCirc, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.diagonal_transpose,
        Matrix.sub_mulVec, Matrix.smul_mulVec]
      change _ - _ • (Matrix.diagonal ((T v)ᵀ *ᵥ 1) *ᵥ 1) = 0
      rw [hdiag, hC.2, sub_self]
    rw [Matrix.mulVec_transpose] at hC2
    exact ⟨hC1, hC2⟩
  intro D w
  have hC' := sums_centredC hS hS1 hQ1 hd hW'
  have hw : alphaTau τ Δ vs • ((T v)ᵀ *ᵥ 1 - (T v')ᵀ *ᵥ 1) = w := by
    have e : (𝒬 *ᵥ fun x => v x - vs) - (𝒬 *ᵥ fun x => v' x - vs) = 𝒬 *ᵥ (v - v') := by
      rw [← Matrix.mulVec_sub]
      congr 1
      funext x
      simp
    simp only [T, w, transpose_transformT_one hQT]
    rw [add_sub_add_left_eq_sub, ← smul_sub, e, smul_smul, mul_div_assoc]
  refine ⟨?_, ?_, ?_⟩
  · change (centredC S τ X (T v) - centredC S τ X' (T v')) *ᵥ 1 = w
    rw [Matrix.sub_mulVec, hC.1, hC'.1, ← smul_sub, hw]
  · change (centredC S τ X (T v) - centredC S τ X' (T v'))ᵀ *ᵥ 1 = w
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, hC.2, hC'.2, ← smul_sub, hw]
  have hdw : (centredC S τ X (T v) - centredCirc S τ Δ vs X (T v)) -
      (centredC S τ X' (T v') - centredCirc S τ Δ vs X' (T v')) = Matrix.diagonal w := by
    rw [hcirc, hcirc, ← smul_sub, Matrix.diagonal_sub, ← Matrix.diagonal_smul, ← hw]
    rfl
  rw [hdw]
  by_cases hΔ : Δ = 0
  · have hw0 : w = 0 := by simp [w, alphaTau, hΔ]
    rw [hw0, Pi.zero_def, Matrix.diagonal_zero]
    refine le_trans (sInf_le fun f g => ?_) bot_le
    simp
  have hΔ0 : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ
  set N := ‖𝒬 *ᵥ (v - v')‖ with hN
  set r := ‖Δ‖ / (‖Δ‖ + τ) with hr
  have hr0 : 0 < r := div_pos hΔ0 hpos
  have hwx : ∀ x, ‖w x‖ ≤ (c₀ ^ 4)⁻¹ * N * r := by
    intro x
    have hk : 0 < c₀ ^ 2 * (‖Δ‖ + τ) := mul_pos (pow_pos hc₀ 2) hpos
    have hα : ‖alphaTau τ Δ vs‖ ≤ ‖Δ‖ / (c₀ ^ 2 * (‖Δ‖ + τ)) := by
      rw [alphaTau, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hk hlow
    have hβ : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ (c₀ ^ 2)⁻¹ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ, div_le_iff₀ (norm_pos_iff.2 hd),
        inv_mul_eq_div, le_div_iff₀ (pow_pos hc₀ 2), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (sq_nonneg _)).trans hlow
    have e : ‖w x‖ = ‖alphaTau τ Δ vs‖ * ‖(τ : ℂ) / (Δ + τ * vs)‖ * ‖(𝒬 *ᵥ (v - v')) x‖ := by
      simp only [w, Pi.smul_apply, smul_eq_mul, mul_div_assoc, norm_mul]
    rw [e]
    refine (mul_le_mul (mul_le_mul hα hβ (norm_nonneg _) (div_nonneg (norm_nonneg _) hk.le))
      (norm_le_pi_norm _ x) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hr, hN]
    field_simp
  refine (QD.Lib.relNorm_diagonal_le (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hr0.le) hr0 hwx
    (QD.Lib.energyForm_lower hL hΔ0 hτ)).trans_eq ?_
  rw [mul_div_cancel_right₀ _ hr0.ne']

end QD.M1Sums
