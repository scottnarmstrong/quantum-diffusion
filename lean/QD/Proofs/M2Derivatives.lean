module

public import QD.Statements.M2.M2Derivatives
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.CellAverage
public import QD.Lib.ContinuationDeriv
public import QD.Lib.MatrixBasics
public import QD.Lib.MomentKernel
public import QD.Lib.PairBounds
public import QD.Lib.TransformLine
public import QD.Lib.FContinuationShared

/-!
# Lemma 6.16: derivatives in the horizon
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M2Derivatives

open QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The column sums `(1 + κ diag(u) 𝒬)ᵗ 𝟙 = 𝟙 + κ 𝒬 u`, bounded entrywise through the grid average. -/
private lemma norm_colSum_le (𝒢 : Finpartition Λ) {u : Λ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ y, ‖u y‖ ≤ b) (κ : ℂ) :
    ‖Matrix.diagonal ((κ • (Matrix.diagonal u * cellAverage 𝒢))ᵀ *ᵥ fun _ => 1)‖ ≤ ‖κ‖ * b := by
  have e : (κ • (Matrix.diagonal u * cellAverage 𝒢))ᵀ *ᵥ (fun _ => (1 : ℂ)) = κ • (cellAverage 𝒢 *ᵥ u) := by
    have h : Matrix.diagonal u *ᵥ (fun _ => (1 : ℂ)) = u := by
      funext x
      rw [Matrix.mulVec_diagonal, mul_one]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose, QD.Lib.cellAverage_transpose,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h]
  rw [e, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hb)).2 fun x => ?_
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 hu x) (norm_nonneg _)

private lemma norm_mul3_le {A B C : Matrix Λ Λ ℂ} {a b c : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) :
    ‖A * B * C‖ ≤ a * b * c :=
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)) hC
    (norm_nonneg _) (mul_nonneg ha hb))

/-- A derivative in the matrix space gives the entrywise derivative within a set. -/
private lemma entries_of_hasDerivAt {F : ℝ → Matrix Λ Λ ℂ} {D : Matrix Λ Λ ℂ} {σ : ℝ} (h : HasDerivAt F D σ)
    (I : Set ℝ) : HasDerivWithinAt (fun t => (F t : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) I σ :=
  ((ofSymmL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt σ h).hasDerivWithinAt

private lemma norm_one_le : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le

private lemma hasDerivAt_time (σ : ℝ) : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1) σ := by
  simpa using ((hasDerivAt_id σ).const_sub 1).ofReal_comp

private lemma norm_time_smul_le {σ : ℝ} (hσ0 : 0 ≤ 1 - σ) (hσ1 : 1 - σ ≤ 1) {A : Matrix Λ Λ ℂ} {r : ℝ} (h : ‖A‖ ≤ r) :
    ‖((1 - σ : ℝ) : ℂ) • A‖ ≤ r := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ0]
  exact (mul_le_mul hσ1 h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The derivatives of `τ/d` and of `α_τ = Δ/d`, `d = Δ + τ v_*`, and their bounds. -/
private lemma coeff_bounds {Δ vs : ℂ} {σ P K₀ : ℝ} (hτ0 : 0 ≤ 1 - σ) (hK1 : 1 ≤ K₀) (hpos : 0 < ‖Δ‖ + (1 - σ))
    (hinv : (‖Δ‖ + (1 - σ))⁻¹ ≤ P) (hvs : ‖vs‖ ≤ 1)
    (hdK : ‖Δ‖ + (1 - σ) ≤ K₀ * ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖) :
    ∃ κ' α' : ℂ, HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) / (Δ + ((1 - t : ℝ) : ℂ) * vs)) κ' σ ∧
      HasDerivAt (fun t => alphaTau (1 - t) Δ vs) α' σ ∧ ‖κ'‖ ≤ K₀ ^ 2 * P ∧ ‖α'‖ ≤ K₀ ^ 2 * P ∧
      ‖((1 - σ : ℝ) : ℂ) / (Δ + ((1 - σ : ℝ) : ℂ) * vs)‖ ≤ K₀ ∧ ‖alphaTau (1 - σ) Δ vs‖ ≤ K₀ := by
  have hdder : HasDerivAt (fun t : ℝ => Δ + ((1 - t : ℝ) : ℂ) * vs) (-vs) σ := by
    simpa using ((hasDerivAt_time σ).mul_const vs).const_add Δ
  have hτn : ‖((1 - σ : ℝ) : ℂ)‖ = 1 - σ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have hdpos : 0 < ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖ := pos_of_mul_pos_right (hpos.trans_le hdK) (by linarith)
  have hd0 : Δ + ((1 - σ : ℝ) : ℂ) * vs ≠ 0 := norm_pos_iff.1 hdpos
  have hτd : ‖((1 - σ : ℝ) : ℂ)‖ / ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖ ≤ K₀ := by
    rw [div_le_iff₀ hdpos, hτn]
    linarith [norm_nonneg Δ]
  have hΔd : ‖Δ‖ / ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖ ≤ K₀ := by
    rw [div_le_iff₀ hdpos]
    linarith
  have h1d : ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖⁻¹ ≤ K₀ * P := by
    have h : ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖⁻¹ ≤ K₀ * (‖Δ‖ + (1 - σ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ hdpos, mul_comm ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖]
      exact hdK
    exact h.trans (mul_le_mul_of_nonneg_left hinv (by linarith))
  have hΔdd : ‖Δ‖ / ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖ ^ 2 ≤ K₀ ^ 2 * P := by
    rw [sq, ← div_div, div_eq_mul_inv]
    refine (mul_le_mul hΔd h1d (inv_nonneg.2 hdpos.le) (by linarith)).trans_eq ?_
    ring
  refine ⟨-Δ / (Δ + ((1 - σ : ℝ) : ℂ) * vs) ^ 2, Δ * vs / (Δ + ((1 - σ : ℝ) : ℂ) * vs) ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_time σ).fun_div hdder hd0).congr_deriv ?_
    congr 1
    ring
  · refine ((hasDerivAt_const σ Δ).fun_div hdder hd0).congr_deriv ?_
    ring
  · rw [norm_div, norm_neg, norm_pow]
    exact hΔdd
  · rw [norm_div, norm_mul, norm_pow]
    refine le_trans ?_ hΔdd
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hvs) (sq_nonneg _)
  · rw [norm_div]
    exact hτd
  · change ‖Δ / (Δ + ((1 - σ : ℝ) : ℂ) * vs)‖ ≤ K₀
    rw [norm_div]
    exact hΔd

/-- The transform `T_τ`, its derivative, and the column sums of both. -/
private lemma transform_bounds (𝒢 : Finpartition Λ) {Δ vs : ℂ} {v : Λ → ℂ} {σ P K₀ W : ℝ} (hτ0 : 0 ≤ 1 - σ)
    (hK1 : 1 ≤ K₀) (hW : W = 1 + 2 * K₀) (hP : 1 ≤ P) (hpos : 0 < ‖Δ‖ + (1 - σ))
    (hinv : (‖Δ‖ + (1 - σ))⁻¹ ≤ P) (hvs : ‖vs‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ P)
    (hdK : ‖Δ‖ + (1 - σ) ≤ K₀ * ‖Δ + ((1 - σ : ℝ) : ℂ) * vs‖) :
    ∃ (T' : Matrix Λ Λ ℂ) (α' : ℂ),
      HasDerivAt (fun t => transformT (cellAverage 𝒢) (1 - t) Δ vs v) T' σ ∧ ‖T'‖ ≤ 2 * W ^ 2 * P ^ 2 ∧
      ‖transformT (cellAverage 𝒢) (1 - σ) Δ vs v‖ ≤ W * P ∧
      ‖transformT (cellAverage 𝒢) (1 - σ) Δ vs v - 1‖ ≤ 2 * K₀ * P ∧
      HasDerivAt (fun t => alphaTau (1 - t) Δ vs) α' σ ∧ ‖α'‖ ≤ W ^ 2 * P ∧ ‖alphaTau (1 - σ) Δ vs‖ ≤ W ∧
      ‖Matrix.diagonal ((transformT (cellAverage 𝒢) (1 - σ) Δ vs v)ᵀ *ᵥ fun _ => 1)‖ ≤ W * P ∧
      ‖Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1)‖ ≤ 2 * W ^ 2 * P ^ 2 := by
  obtain ⟨κ', α', hκder, hαder, hκ'n, hα'n, hκn, hαn⟩ := coeff_bounds hτ0 hK1 hpos hinv hvs hdK
  have hP0 : 0 < P := by linarith
  have hKW : K₀ ≤ W := by linarith
  have hK2 : K₀ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hKW 2
  have hun : ∀ x, ‖v x - vs‖ ≤ 2 * P := fun x => by
    have h := norm_sub_le (v x) vs
    linarith [hv x]
  set κ : ℂ := ((1 - σ : ℝ) : ℂ) / (Δ + ((1 - σ : ℝ) : ℂ) * vs) with hκ
  set N : Matrix Λ Λ ℂ := Matrix.diagonal (fun x => v x - vs) * cellAverage 𝒢 with hN
  have hNn : ‖N‖ ≤ 2 * P := by
    have h1 : ‖Matrix.diagonal (fun x => v x - vs)‖ ≤ 2 * P := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by linarith)).2 hun
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul h1 (QD.Lib.PairBounds.norm_cellAverage_le 𝒢) (norm_nonneg _) (by linarith)).trans_eq ?_
    rw [mul_one]
  have hTeq : transformT (cellAverage 𝒢) (1 - σ) Δ vs v = 1 + κ • N := rfl
  have hT1 : ‖transformT (cellAverage 𝒢) (1 - σ) Δ vs v - 1‖ ≤ 2 * K₀ * P := by
    rw [hTeq, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul hκn hNn (norm_nonneg _) (by linarith)).trans_eq (by ring)
  have hWP : 1 + 2 * K₀ * P ≤ W * P := by
    rw [hW]
    nlinarith
  refine ⟨κ' • N, α', (hκder.smul_const N).const_add 1, ?_, ?_, hT1, hαder, ?_, hαn.trans hKW, ?_, ?_⟩
  · rw [norm_smul]
    refine (mul_le_mul hκ'n hNn (norm_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right hK2 (sq_nonneg P)
    linear_combination 2 * h
  · have h := norm_le_norm_add_norm_sub' (transformT (cellAverage 𝒢) (1 - σ) Δ vs v) 1
    linarith [norm_one_le (Λ := Λ)]
  · exact hα'n.trans (mul_le_mul_of_nonneg_right hK2 hP0.le)
  · have e : (transformT (cellAverage 𝒢) (1 - σ) Δ vs v)ᵀ *ᵥ (fun _ => (1 : ℂ)) =
        (fun _ => 1) + (κ • N)ᵀ *ᵥ (fun _ => 1) := by
      rw [hTeq, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec]
    have e2 : ∀ a b : Λ → ℂ, Matrix.diagonal (a + b) = Matrix.diagonal a + Matrix.diagonal b := fun a b =>
      (Matrix.diagonal_add a b).symm
    have e1 : Matrix.diagonal (fun _ : Λ => (1 : ℂ)) = 1 := Matrix.diagonal_one
    rw [e, e2, e1]
    refine (norm_add_le _ _).trans ?_
    have h := norm_colSum_le 𝒢 (by linarith : (0 : ℝ) ≤ 2 * P) hun κ
    have h' := mul_le_mul_of_nonneg_right hκn (by linarith : (0 : ℝ) ≤ 2 * P)
    linarith [norm_one_le (Λ := Λ)]
  · refine (norm_colSum_le 𝒢 (by linarith : (0 : ℝ) ≤ 2 * P) hun κ').trans ?_
    refine (mul_le_mul_of_nonneg_right hκ'n (by linarith : (0 : ℝ) ≤ 2 * P)).trans ?_
    have h := mul_le_mul_of_nonneg_right hK2 (sq_nonneg P)
    linear_combination 2 * h

/-- The derivative of the comparison matrix `C_τ = (1 + K(T - 1))ᵗ (1 - τ 𝒴 K) T`. -/
private lemma centred_deriv {K Y' T' : Matrix Λ Λ ℂ} {Y T : ℝ → Matrix Λ Λ ℂ} {σ P K₀ W : ℝ} (hτ0 : 0 ≤ 1 - σ)
    (hτ1 : 1 - σ ≤ 1) (hK1 : 1 ≤ K₀) (hW : W = 1 + 2 * K₀) (hP : 1 ≤ P) (hK : ‖K‖ ≤ 1) (hY : HasDerivAt Y Y' σ)
    (hY'n : ‖Y'‖ ≤ P ^ 2) (hYn : ‖Y σ‖ ≤ P) (hT : HasDerivAt T T' σ) (hT'n : ‖T'‖ ≤ 2 * W ^ 2 * P ^ 2)
    (hTn : ‖T σ‖ ≤ W * P) (hT1 : ‖T σ - 1‖ ≤ 2 * K₀ * P) :
    ∃ D, HasDerivAt (fun t => (1 + K * (T t - 1))ᵀ * (1 - ((1 - t : ℝ) : ℂ) • (Y t * K)) * T t) D σ ∧
      ‖D‖ ≤ 10 * W ^ 3 * P ^ 4 := by
  have hP0 : 0 < P := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hW23 : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW1 (by norm_num)
  have htr : ∀ {A : Matrix Λ Λ ℂ} {r : ℝ}, ‖A‖ ≤ r → ‖Aᵀ‖ ≤ r := fun h =>
    (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans h
  have hL : HasDerivAt (fun t => 1 + K * (T t - 1)) (K * T') σ := ((hT.sub_const 1).const_mul K).const_add 1
  have hLt : HasDerivAt (fun t => (1 + K * (T t - 1))ᵀ) (K * T')ᵀ σ :=
    (trL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt σ hL
  have hLn : ‖1 + K * (T σ - 1)‖ ≤ W * P := by
    have h1 : ‖K * (T σ - 1)‖ ≤ 2 * K₀ * P :=
      (norm_mul_le _ _).trans ((mul_le_mul hK hT1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    refine (norm_add_le _ _).trans ?_
    rw [hW]
    nlinarith [norm_one_le (Λ := Λ)]
  have hL'n : ‖K * T'‖ ≤ 2 * W ^ 2 * P ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hK hT'n (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hBd : HasDerivAt (fun t => 1 - ((1 - t : ℝ) : ℂ) • (Y t * K))
      (Y σ * K - ((1 - σ : ℝ) : ℂ) • (Y' * K)) σ := by
    refine (((hasDerivAt_time σ).fun_smul (hY.mul_const K)).const_sub 1).congr_deriv ?_
    rw [neg_one_smul]
    abel
  have hYK : ‖Y σ * K‖ ≤ P :=
    (norm_mul_le _ _).trans ((mul_le_mul hYn hK (norm_nonneg _) hP0.le).trans_eq (mul_one _))
  have hY'K : ‖Y' * K‖ ≤ P ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hY'n hK (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _))
  have hBn : ‖1 - ((1 - σ : ℝ) : ℂ) • (Y σ * K)‖ ≤ 2 * P := by
    refine (norm_sub_le _ _).trans ?_
    have h := norm_time_smul_le hτ0 hτ1 hYK
    linarith [norm_one_le (Λ := Λ)]
  have hB'n : ‖Y σ * K - ((1 - σ : ℝ) : ℂ) • (Y' * K)‖ ≤ 2 * P ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h := norm_time_smul_le hτ0 hτ1 hY'K
    have h2 : P ≤ P ^ 2 := by nlinarith
    linarith
  refine ⟨_, (hLt.fun_mul hBd).fun_mul hT, ?_⟩
  rw [Matrix.add_mul]
  have h1 := norm_mul3_le (htr hL'n) hBn hTn
  have h2 := norm_mul3_le (htr hLn) hB'n hTn
  have h3 := norm_mul3_le (htr hLn) hBn hT'n
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  have h := mul_le_mul_of_nonneg_right hW23 (pow_nonneg hP0.le 4)
  linear_combination 2 * h

/-- The derivative of the transfer matrix `𝓕_τ = 1 - Ξ⁻¹ τ𝒴`, `Ξ = 1 + τ𝒴(1 - K)`. -/
private lemma transfer_deriv {K Y' : Matrix Λ Λ ℂ} {Y : ℝ → Matrix Λ Λ ℂ} {σ P : ℝ} (hτ0 : 0 ≤ 1 - σ)
    (hτ1 : 1 - σ ≤ 1) (hP : 1 ≤ P) (hK : ‖K‖ ≤ 1) (hY : HasDerivAt Y Y' σ) (hY'n : ‖Y'‖ ≤ P ^ 2)
    (hYn : ‖Y σ‖ ≤ P) (hunit : IsUnit (1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - K))))
    (hinv : ‖(1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - K)))⁻¹‖ ≤ P) :
    ∃ D, HasDerivAt (fun t => 1 - (1 + ((1 - t : ℝ) : ℂ) • (Y t * (1 - K)))⁻¹ * (((1 - t : ℝ) : ℂ) • Y t)) D σ ∧
      ‖D‖ ≤ 6 * P ^ 5 ∧
      ‖1 - (1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - K)))⁻¹ * (((1 - σ : ℝ) : ℂ) • Y σ)‖ ≤ 2 * P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have h2P : P ≤ P ^ 2 := by nlinarith
  have h1P : 1 ≤ P ^ 2 := by nlinarith
  have e : ∀ t : ℝ, 1 - (((1 - t : ℝ) : ℂ) • Y t) * -(1 - K) = 1 + ((1 - t : ℝ) : ℂ) • (Y t * (1 - K)) := by
    intro t
    rw [Matrix.mul_neg, sub_neg_eq_add, Matrix.smul_mul]
  have hZd : HasDerivAt (fun t => ((1 - t : ℝ) : ℂ) • Y t) (-Y σ + ((1 - σ : ℝ) : ℂ) • Y') σ := by
    refine ((hasDerivAt_time σ).fun_smul hY).congr_deriv ?_
    rw [neg_one_smul, add_comm]
  have h := (QD.Lib.ContinuationDeriv.hasDerivAt_cont (Φ := fun _ => -(1 - K)) hZd (hasDerivAt_const σ _)
    (by rw [e]; exact hunit)).2
  simp only [e, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
  set R : Matrix Λ Λ ℂ := (1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - K)))⁻¹ with hR
  set Z : Matrix Λ Λ ℂ := ((1 - σ : ℝ) : ℂ) • Y σ with hZ
  set Z' : Matrix Λ Λ ℂ := -Y σ + ((1 - σ : ℝ) : ℂ) • Y' with hZ'
  have hZn : ‖Z‖ ≤ P := norm_time_smul_le hτ0 hτ1 hYn
  have hZ'n : ‖Z'‖ ≤ 2 * P ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h := norm_time_smul_le hτ0 hτ1 hY'n
    linarith
  have hRZ : ‖R * Z‖ ≤ P ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hinv hZn (norm_nonneg _) hP0.le)
  have hK1' : ‖-(1 - K)‖ ≤ 2 := by
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (by linarith [norm_one_le (Λ := Λ)])
  have hlast : ‖1 + -(1 - K) * (R * Z)‖ ≤ 3 * P ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h := (norm_mul_le (-(1 - K)) (R * Z)).trans (mul_le_mul hK1' hRZ (norm_nonneg _) zero_le_two)
    linarith [norm_one_le (Λ := Λ)]
  refine ⟨_, h.const_sub 1, ?_, ?_⟩
  · rw [norm_neg]
    refine (norm_mul3_le hinv hZ'n hlast).trans_eq ?_
    ring
  · refine (norm_sub_le _ _).trans ?_
    linarith [norm_one_le (Λ := Λ)]

/-- `|Δ| + τ ≤ K |Δ + τ v_*|` and the bound `|v_*| ≤ 1` for bulk opposite-sign parameters. -/
private lemma pair_data {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 ≤ z₁.im → z₁.im ≤ 1 →
      z₂.im = -z₁.im →
      let m₁ : ℂ := if 0 < z₁.im then scStieltjes z₁ else mscBoundary z₁.re
      let m₂ : ℂ := if 0 < z₁.im then scStieltjes z₂ else conj (mscBoundary z₂.re)
      ‖vStarPair m₁ m₂‖ ≤ 1 ∧
        ∀ τ : ℝ, 0 ≤ τ → ‖specGap z₁ z₂‖ + τ ≤ K₀ * ‖specGap z₁ z₂ + (τ : ℂ) * vStarPair m₁ m₂‖ := by
  set A₀ : ℝ := max |a| |b| with hA₀
  have hA2 : A₀ < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  set c₀ : ℝ := √((4 - A₀ ^ 2) / 64) with hc₀
  have hc0 : 0 < c₀ := by
    have h0 : 0 ≤ A₀ := (abs_nonneg a).trans (le_max_left _ _)
    exact Real.sqrt_pos.2 (div_pos (by nlinarith) (by norm_num))
  refine ⟨(c₀ + 2) / c₀, by rw [le_div_iff₀ hc0]; linarith, ?_⟩
  intro z₁ z₂ hz1 hz2 hη hη1 hz2im m₁ m₂
  set η : ℝ := z₁.im with hηdef
  set w : ℂ := conj z₂ with hw
  have hwim : w.im = η := by rw [hw, Complex.conj_im, hz2im, neg_neg]
  set m₂' : ℂ := if 0 < η then scStieltjes w else mscBoundary z₂.re with hm₂'
  have hm₂ : m₂ = conj m₂' := by
    simp only [m₂, hm₂', ← hηdef]
    split_ifs
    · rw [hw, QD.Lib.Semicircle.scStieltjes_conj, Complex.conj_conj]
    · rfl
  have hEA : ∀ E ∈ Set.Icc a b, |E| ≤ A₀ := fun E hE =>
    abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hE.1], (hE.2.trans (le_abs_self b)).trans
      (le_max_right _ _)⟩
  have hb1 := QD.Lib.PairBounds.msc_bounds (E := z₁.re) (η := η) (hEA _ hz1) hA2 hη hη1 m₁ (by
    have h : (⟨z₁.re, η⟩ : ℂ) = z₁ := rfl
    simp only [m₁, h, ← hηdef])
  have hb2 := QD.Lib.PairBounds.msc_bounds (E := z₂.re) (η := η) (hEA _ hz2) hA2 hη hη1 m₂' (by
    have h : (⟨z₂.re, η⟩ : ℂ) = w := Complex.ext (by simp [hw]) hwim.symm
    rw [hm₂', h])
  have hΔ : specGap z₁ z₂ = specGap z₁ (conj w) := by rw [hw, Complex.conj_conj]
  rw [hm₂, hΔ]
  refine ⟨(QD.Lib.PairBounds.spec_bounds (E₁ := 0) (E₂ := 0) hb1.1 hb2.1 hb1.2 hb2.2 hη).2.2, fun τ hτ => ?_⟩
  have h := QD.Lib.PairBounds.trace_bound (z₁ := z₁) (z₂ := w) hc0 hη hηdef.symm hwim hb1.2 hb2.2 hb1.1 hb2.1 hτ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  linarith

theorem proof : QD.M1ContinuationClaim.Stmt → QD.WardPairClaim.Stmt → QD.M2Derivatives.Stmt := by
  intro _ _
  refine ⟨7, by norm_num, fun a b ha hab hb cstar hcs _ => ?_⟩
  obtain ⟨K₀, hK1, hpair⟩ := pair_data ha hab hb
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 1 + 2 * K₀ := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by linarith
  have hW23 : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW1 (by norm_num)
  have hW03 : 1 ≤ W ^ 3 := one_le_pow₀ hW1
  refine ⟨14 * W ^ 3, by positivity, ?_⟩
  intro n Λ _ c hc hdeg z₁ z₂ hz1 hz2 hη hη1 hz2im 𝒢 s s' P v X S m₁ m₂ Δ vs Y T hs _ hs' hP _ hbd
  have hP0 : 0 < P := by linarith
  have hK : ‖cplx S‖ ≤ 1 :=
    QD.Lib.Moment.norm_cplx_walkMatrix_le (fun x j => hcs.le.trans (hc x j)) hdeg
  obtain ⟨hvs, hden⟩ := hpair z₁ z₂ hz1 hz2 hη hη1 hz2im
  replace hvs : ‖vs‖ ≤ 1 := hvs
  replace hden : ∀ τ : ℝ, 0 ≤ τ → ‖Δ‖ + τ ≤ K₀ * ‖Δ + (τ : ℂ) * vs‖ := hden
  have key : ∀ σ ∈ Set.Icc s s', 0 ≤ 1 - σ ∧ 1 - σ ≤ 1 ∧ ∃ (T' Y' : Matrix Λ Λ ℂ) (α' : ℂ),
      HasDerivAt Y Y' σ ∧ ‖Y'‖ ≤ P ^ 2 ∧ ‖Y σ‖ ≤ P ∧
      HasDerivAt T T' σ ∧ ‖T'‖ ≤ 2 * W ^ 2 * P ^ 2 ∧ ‖T σ‖ ≤ W * P ∧ ‖T σ - 1‖ ≤ 2 * K₀ * P ∧
      HasDerivAt (fun t => alphaTau (1 - t) Δ vs) α' σ ∧ ‖α'‖ ≤ W ^ 2 * P ∧ ‖alphaTau (1 - σ) Δ vs‖ ≤ W ∧
      ‖Matrix.diagonal ((T σ)ᵀ *ᵥ fun _ => 1)‖ ≤ W * P ∧
      ‖Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1)‖ ≤ 2 * W ^ 2 * P ^ 2 := by
    intro σ hσ
    obtain ⟨hunit, hpos, hsum⟩ := hbd σ hσ
    have hτ0 : 0 ≤ 1 - σ := by linarith [hσ.2]
    have hτ1 : 1 - σ ≤ 1 := by linarith [hσ.1]
    have hsup0 : 0 ≤ ⨆ x, ‖v x‖ := Real.iSup_nonneg fun x => norm_nonneg _
    have hinv0 : 0 ≤ (‖Δ‖ + (1 - σ))⁻¹ := inv_nonneg.2 hpos.le
    have hn0 : 0 ≤ matOpNorm (Y σ) := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (Y σ))
    have hYn : ‖Y σ‖ ≤ P := by
      change matOpNorm (Y σ) ≤ P
      linarith
    have hv : ∀ x, ‖v x‖ ≤ P := fun x => by
      have h : ‖v x‖ ≤ ⨆ x, ‖v x‖ := le_ciSup (f := fun x => ‖v x‖) (Set.finite_range _).bddAbove x
      linarith
    have hinv : (‖Δ‖ + (1 - σ))⁻¹ ≤ P := by linarith
    obtain ⟨T', α', hT, hT'n, hTn, hT1, hα, hα'n, hαn, hcol, hcol'⟩ :=
      transform_bounds 𝒢 (v := v) hτ0 hK1 hW hP hpos hinv hvs hv (hden _ hτ0)
    have hΦ : HasDerivAt (fun t : ℝ => ((t - s : ℝ) : ℂ) • cplx S) (cplx S) σ := by
      have h : HasDerivAt (fun t : ℝ => ((t - s : ℝ) : ℂ)) 1 σ := by
        simpa using ((hasDerivAt_id σ).sub_const s).ofReal_comp
      simpa using h.smul_const (cplx S)
    have hY := (QD.Lib.ContinuationDeriv.hasDerivAt_cont (hasDerivAt_const σ X) hΦ
      (by rw [Matrix.mul_smul]; exact hunit)).2
    simp only [Matrix.mul_smul, Matrix.mul_zero, Matrix.zero_mul, zero_add] at hY
    have hYd : HasDerivAt Y (Y σ * cplx S * Y σ) σ := hY
    have hY'n : ‖Y σ * cplx S * Y σ‖ ≤ P ^ 2 := by
      rw [sq]
      refine (norm_mul3_le hYn hK hYn).trans_eq ?_
      ring
    exact ⟨hτ0, hτ1, T', _, α', hYd, hY'n, hYn, hT, hT'n, hTn, hT1, hα, hα'n, hαn, hcol, hcol'⟩
  have finish : ∀ (F : ℝ → Matrix Λ Λ ℂ) (σ : ℝ), (∃ D, HasDerivAt F D σ ∧ ∃ (k : ℝ) (j : ℕ), ‖D‖ ≤ k * P ^ j ∧
        k ≤ 14 * W ^ 3 ∧ j ≤ 7) →
      ∃ D : Matrix Λ Λ ℂ, HasDerivWithinAt (fun t => (F t : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc s s') σ ∧
        matOpNorm D ≤ 14 * W ^ 3 * P ^ (7 : ℝ) := by
    rintro F σ ⟨D, hD, k, j, hn, hk, hj⟩
    refine ⟨D, entries_of_hasDerivAt hD _, ?_⟩
    change ‖D‖ ≤ _
    have h7 : P ^ (7 : ℝ) = P ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast P 7
    rw [h7]
    exact hn.trans (mul_le_mul hk (pow_le_pow_right₀ hP hj) (by positivity) (by positivity))
  have hC : ∀ σ ∈ Set.Icc s s', ∃ D, HasDerivAt (fun t => centredC S (1 - t) (Y t) (T t)) D σ ∧
      ‖D‖ ≤ 10 * W ^ 3 * P ^ 4 := by
    intro σ hσ
    obtain ⟨hτ0, hτ1, T', Y', α', hY, hY'n, hYn, hT, hT'n, hTn, hT1, -⟩ := key σ hσ
    exact centred_deriv hτ0 hτ1 hK1 hW hP hK hY hY'n hYn hT hT'n hTn hT1
  refine ⟨?_, ?_⟩
  · intro F hF σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    obtain ⟨-, -, T', Y', α', hY, hY'n, hYn, hT, hT'n, hTn, hT1, hα, hα'n, hαn, hcol, hcol'⟩ := key σ hσ
    have hL : HasDerivAt (fun t => transformS S (T t)) (cplx S * T') σ :=
      ((hT.sub_const 1).const_mul (cplx S)).const_add 1
    have hL'n : ‖cplx S * T'‖ ≤ 2 * W ^ 2 * P ^ 2 :=
      (norm_mul_le _ _).trans ((mul_le_mul hK hT'n (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    refine finish F σ ?_
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Y', hY, 1, 2, by rwa [one_mul], by linarith, by norm_num⟩
    · exact ⟨T', hT, 2 * W ^ 2, 2, hT'n, by linarith, by norm_num⟩
    · exact ⟨_, hL, 2 * W ^ 2, 2, hL'n, by linarith, by norm_num⟩
    · obtain ⟨D, hD, hDn⟩ := hC σ hσ
      exact ⟨D, hD, 10 * W ^ 3, 4, hDn, by linarith, by norm_num⟩
    · obtain ⟨D, hD, hDn⟩ := hC σ hσ
      have hd := hD.fun_sub (hα.fun_smul
        ((diagL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt σ ((colSumL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt σ hT)))
      refine ⟨_, hd, 13 * W ^ 3, 4, ?_, by linarith, by norm_num⟩
      have h1 : ‖alphaTau (1 - σ) Δ vs • Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1)‖ ≤ W * (2 * W ^ 2 * P ^ 2) := by
        rw [norm_smul]
        exact mul_le_mul hαn hcol' (norm_nonneg _) (by linarith)
      have h2 : ‖α' • Matrix.diagonal ((T σ)ᵀ *ᵥ fun _ => 1)‖ ≤ W ^ 2 * P * (W * P) := by
        rw [norm_smul]
        exact mul_le_mul hα'n hcol (norm_nonneg _) (by positivity)
      refine (norm_sub_le _ _).trans ((add_le_add hDn ((norm_add_le _ _).trans (add_le_add h1 h2))).trans ?_)
      have h24 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
      have h := mul_le_mul_of_nonneg_left h24 (show 0 ≤ 3 * W ^ 3 by positivity)
      linear_combination h
  · intro hXi F hF σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    obtain ⟨hτ0, hτ1, T', Y', α', hY, hY'n, hYn, hT, hT'n, hTn, -⟩ := key σ hσ
    obtain ⟨hunit, hinv⟩ := hXi σ hσ
    obtain ⟨F', hF', hF'n, hFn⟩ := transfer_deriv hτ0 hτ1 hP hK hY hY'n hYn hunit hinv
    have hFd : HasDerivAt (fun t => transfer S (1 - t) (Y t)) F' σ := hF'
    replace hFn : ‖transfer S (1 - σ) (Y σ)‖ ≤ 2 * P ^ 2 := hFn
    refine finish F σ ?_
    rcases hF with rfl | rfl
    · exact ⟨_, hFd, 6, 5, hF'n, by linarith, by norm_num⟩
    · have htr : ∀ {A : Matrix Λ Λ ℂ} {r : ℝ}, ‖A‖ ≤ r → ‖Aᵀ‖ ≤ r := fun h =>
        (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans h
      have hTt : HasDerivAt (fun t => (T t)ᵀ) T'ᵀ σ := (trL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt σ hT
      have hd := (hTt.fun_mul hFd).fun_mul hT
      refine ⟨_, hd, 14 * W ^ 3, 7, ?_, le_rfl, le_rfl⟩
      rw [Matrix.add_mul]
      have h1 := norm_mul3_le (htr hT'n) hFn hTn
      have h2 := norm_mul3_le (htr hTn) hF'n hTn
      have h3 := norm_mul3_le (htr hTn) hFn hT'n
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
      have h57 : P ^ 5 ≤ P ^ 7 := pow_le_pow_right₀ hP (by norm_num)
      have ha := mul_le_mul_of_nonneg_left h57 (show 0 ≤ 8 * W ^ 3 by positivity)
      have hb := mul_le_mul_of_nonneg_right hW23 (pow_nonneg hP0.le 7)
      linear_combination ha + 6 * hb

end QD.M2Derivatives
