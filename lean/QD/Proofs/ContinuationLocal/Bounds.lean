module

public import QD.Proofs.ContinuationLocal.Build
public import QD.Proofs.ContinuationLocal.Facts

/-!
# Lemma 11.3: the sizes of the inverted matrices

Step 2 bounds the inverses; the band approximation of the inverses also needs the sizes of
the matrices themselves, which follow from the same closeness to the walk kernels, and the size of the multipliers of the
transform from the trace multiplier bound (f).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.ContinuationLocal

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The continuation inverse at closeness `ε ≤ 1` to a kernel of size `h²`, over a time `t ≤ 3/(4h²)`. -/
lemma norm_cont_le {X K A : Matrix σ σ ℂ} {t h ε : ℝ} (hA : ‖A‖ ≤ 1) (hK : ‖K‖ ≤ h ^ 2) (hh : 0 < h)
    (hX : (h ^ 2)⁻¹ * ‖X - K‖ ≤ ε) (hε : ε ≤ 1) (ht0 : 0 ≤ t) (ht : t * h ^ 2 ≤ 3 / 4) :
    ‖1 - (t : ℂ) • (X * A)‖ ≤ 5 / 2 ∧ ‖1 - (t : ℂ) • (A * X)‖ ≤ 5 / 2 := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hXK : ‖X - K‖ ≤ ε * h ^ 2 := by
    rw [inv_mul_le_iff₀ hh2] at hX
    linarith
  have hXn : ‖X‖ ≤ 2 * h ^ 2 := by
    have := norm_le_insert' X K
    have e : ‖X‖ ≤ ‖K‖ + ‖X - K‖ := by
      calc ‖X‖ = ‖K + (X - K)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have htX : t * ‖X‖ ≤ 3 / 2 := by nlinarith
  have h1 := QD.Lib.Approx.norm_one_le (n := σ)
  have hn : ∀ B : Matrix σ σ ℂ, ‖B‖ ≤ ‖X‖ → ‖1 - (t : ℂ) • B‖ ≤ 5 / 2 := by
    intro B hB
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have := mul_le_mul_of_nonneg_left hB ht0
    linarith
  refine ⟨hn _ ?_, hn _ ?_⟩
  · refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hA (norm_nonneg X)
    linarith
  · refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right hA (norm_nonneg X)
    linarith

/-- The Jacobian of the repeated trace equation at closeness `ε ≤ 1` to a kernel of size `C`. -/
lemma norm_jac_le {X K A : Matrix σ σ ℂ} {τ h ε C : ℝ} (hA : ‖A‖ ≤ 1) (hK : ‖K‖ ≤ C) (hh : 0 < h)
    (hX : (h ^ 2)⁻¹ * ‖X - K‖ ≤ ε) (hε : ε ≤ 1) (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) (ht : τ * h ^ 2 ≤ 1) :
    ‖1 - (τ : ℂ) • (X * A)‖ ≤ 2 + C := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hXK : ‖X - K‖ ≤ ε * h ^ 2 := by
    rw [inv_mul_le_iff₀ hh2] at hX
    linarith
  have e : ‖X‖ ≤ ‖K‖ + ‖X - K‖ := by
    calc ‖X‖ = ‖K + (X - K)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hε0 : 0 ≤ ε := le_trans (by positivity) hX
  have h2 : τ * ‖X - K‖ ≤ 1 := by
    have h5 := mul_le_mul_of_nonneg_left hXK ht0
    have h6 : τ * (ε * h ^ 2) = ε * (τ * h ^ 2) := by ring
    have h7 := mul_le_mul_of_nonneg_left ht hε0
    nlinarith
  have hC0 : 0 ≤ C := (norm_nonneg K).trans hK
  have h3 : τ * ‖K‖ ≤ C := by nlinarith [norm_nonneg K]
  have h1 := QD.Lib.Approx.norm_one_le (n := σ)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h4 : ‖X * A‖ ≤ ‖X‖ := by
    refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hA (norm_nonneg X)
    linarith
  have := mul_le_mul_of_nonneg_left h4 ht0
  have := mul_le_mul_of_nonneg_left e ht0
  linarith

/-- The transfer matrix at a real parameter. -/
lemma norm_transfer_le {Y K A : Matrix σ σ ℂ} {τ C ε : ℝ} (hA : ‖1 - A‖ ≤ 2) (ht0 : 0 ≤ τ)
    (hY : τ * ‖Y - K‖ ≤ C * ε) (hK : ‖(τ : ℂ) • (K * (1 - A))‖ ≤ τ) (hτ : τ ≤ 1) (hε : ε ≤ 1) (hC : 0 ≤ C) :
    ‖1 + (τ : ℂ) • (Y * (1 - A))‖ ≤ 2 + 2 * C := by
  have h1 := QD.Lib.Approx.norm_one_le (n := σ)
  have e : (τ : ℂ) • (Y * (1 - A)) = (τ : ℂ) • ((Y - K) * (1 - A)) + (τ : ℂ) • (K * (1 - A)) := by
    rw [← smul_add, ← add_mul, sub_add_cancel]
  have h2 : ‖(τ : ℂ) • ((Y - K) * (1 - A))‖ ≤ 2 * C := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have h3 := norm_mul_le (Y - K) (1 - A)
    have h4 : ‖Y - K‖ * ‖1 - A‖ ≤ ‖Y - K‖ * 2 := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    have h5 : C * ε ≤ C := by nlinarith
    nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [e]
  have := norm_add_le ((τ : ℂ) • ((Y - K) * (1 - A))) ((τ : ℂ) • (K * (1 - A)))
  linarith

/-- The multipliers of the transform from the trace multiplier bound (f). -/
lemma norm_mult_le {Δ v : ℂ} {τ c : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hpos : 0 < ‖Δ‖ + τ)
    (hf : c * (‖Δ‖ + τ) ≤ ‖Δ + τ * v‖) :
    ‖(τ : ℂ) / (Δ + τ * v)‖ ≤ c⁻¹ ∧ ‖Δ / (Δ + τ * v)‖ ≤ c⁻¹ := by
  have hd : 0 < ‖Δ + τ * v‖ := lt_of_lt_of_le (mul_pos hc hpos) hf
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ ‖Δ‖ + τ → a / ‖Δ + τ * v‖ ≤ c⁻¹ := by
    intro a ha0 ha
    rw [div_le_iff₀ hd]
    have : a * c ≤ ‖Δ + τ * v‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ]
    exact key τ hτ (by linarith [norm_nonneg Δ])
  · rw [norm_div]
    exact key ‖Δ‖ (norm_nonneg _) (by linarith)

/-- `|v_*| ≤ 1` when both values are in the closed unit disc. -/
lemma norm_vStarPair_le {m₁ m₂ : ℂ} (h₁ : ‖m₁‖ ≤ 1) (h₂ : ‖m₂‖ ≤ 1) : ‖vStarPair m₁ m₂‖ ≤ 1 := by
  unfold vStarPair
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one, div_le_one (by norm_num)]
  linarith [norm_sub_le m₁ m₂]

/-- The inverse bounds transferred to the complex conjugate. -/
lemma invBound_conj {Λ : Finset (Fin 3 → ℤ)} {Z : Matrix Λ Λ ℂ} {C : ℝ} (h : InvBound C Z) : InvBound C (Z.map conj) := by
  obtain ⟨hu, h1, h2⟩ := h
  exact conj_bounds hu h1 h2

/-- Complex conjugation of `1 - r 𝒳 S`. -/
lemma map_conj_oneSub {Λ : Finset (Fin 3 → ℤ)} (A : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) (r : ℝ) :
    (1 - (r : ℂ) • (A * cplx S)).map conj = 1 - (r : ℂ) • (A.map conj * cplx S) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply, cplx, map_sub,
    map_sum, map_mul, smul_eq_mul, Complex.conj_ofReal, apply_ite conj, map_one, map_zero]

/-- `h(s_J) ≥ J/2` for `η ≤ J^{-2}`. -/
lemma half_le_heightLength {J η : ℝ} (hJ : 1 ≤ J) (hη0 : 0 ≤ η) (hη : η ≤ J ^ (-2 : ℝ)) :
    J / 2 ≤ heightLength (J ^ (-2 : ℝ)) η := by
  have hJ0 : 0 < J := by linarith
  have hJ2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have e4 : (J / 2) ^ (-2 : ℝ) = 4 * J ^ (-2 : ℝ) := by
    rw [Real.div_rpow hJ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring
  have e1 : J / 2 = ((J / 2) ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_mul (by linarith)]
    norm_num
  unfold heightLength
  rw [e1]
  refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by norm_num)
  rw [e4]
  linarith

end QD.ContinuationLocal
