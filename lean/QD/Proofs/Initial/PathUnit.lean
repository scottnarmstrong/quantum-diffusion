module

public import QD.Lib.Walk
public import QD.Lib.OrbSiteFacts
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.Approx
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 10.3: at `η = 0` the transfer is defined where the distance bound holds (§10.2)

"At `η = 0` the relative error is also defined throughout. Indeed, the distance bound gives `τ‖X_s^+ - K_s^+‖ ≤ M^{-0.49}`,
so `Id + τX_s^+(Id - S)` is a small perturbation of a matrix bounded below by `Id`."

With `K = (1 - sS)⁻¹` (`|msc| = 1` at a real energy) and `N = 1 + τ - S`: `1 + τK(1 - S) = KN`, and
`1 + τX(1 - S) = K(1 + K⁻¹ τ(X - K)(1 - S)N⁻¹)N`, where `‖K⁻¹‖ ≤ 1` and `‖(1 - S)N⁻¹‖ = ‖1 - τN⁻¹‖ ≤ 2`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `1 + τX(1 - S)` is invertible when `τ‖X - (1 - sS)⁻¹‖ ≤ ε < 1/2`. -/
lemma isUnit_transfer_of_near {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {X : Matrix Λ Λ ℂ} {ε : ℝ}
    (hX : (1 - s) * ‖X - ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ))⁻¹‖ ≤ ε)
    (hε : ε < 1 / 2) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx (walkMatrix c Λ)))) := by
  obtain ⟨B, hSB, hB, hS1, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  set S := cplx (walkMatrix c Λ) with hSdef
  set τ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  set Ki := (1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • S with hKi
  have hKu : IsUnit Ki := QD.Lib.BranchRegularity.isUnit_one_sub_walk hSB hB hs0 hs1
  have hKd : IsUnit Ki.det := (Matrix.isUnit_iff_isUnit_det _).1 hKu
  set K := Ki⁻¹ with hK
  have hKKi : K * Ki = 1 := Matrix.nonsing_inv_mul _ hKd
  have hKiK : Ki * K = 1 := Matrix.mul_nonsing_inv _ hKd
  -- `‖K⁻¹‖ ≤ 1`
  have hKin : ‖Ki‖ ≤ 1 := by
    have e : Ki = (((1 - s / 2 : ℝ)) : ℂ) • (1 : Matrix Λ Λ ℂ) - (((s / 2 : ℝ)) : ℂ) • B := by
      rw [hKi, hSB]; push_cast; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h1 := QD.Lib.Approx.norm_one_le (n := Λ)
    nlinarith
  -- `N = 1 + τ - S`
  set N := (((1 + τ : ℝ)) : ℂ) • (1 : Matrix Λ Λ ℂ) - S with hN
  have hNa : ‖S‖ < ‖(((1 + τ : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  obtain ⟨hNu, hRn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le le_rfl hNa
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + τ)] at hRn
  have hNd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).1 hNu
  set R := N⁻¹ with hR
  have hRN : R * N = 1 := Matrix.nonsing_inv_mul _ hNd
  have hNR : N * R = 1 := Matrix.mul_nonsing_inv _ hNd
  have hRn' : ‖R‖ ≤ τ⁻¹ := by
    have e : 1 + τ - ‖S‖ ≥ τ := by linarith
    calc ‖R‖ ≤ (1 + τ - ‖S‖)⁻¹ := hRn
      _ ≤ τ⁻¹ := inv_anti₀ hτ e
  -- `(1 - S) N⁻¹ = 1 - τ N⁻¹`
  have h1SR : (1 - S) * R = 1 - (τ : ℂ) • R := by
    have e : 1 - S = N - (τ : ℂ) • (1 : Matrix Λ Λ ℂ) := by rw [hN]; push_cast; module
    rw [e, Matrix.sub_mul, hNR, Matrix.smul_mul, Matrix.one_mul]
  have h1SRn : ‖(1 - S) * R‖ ≤ 2 := by
    rw [h1SR]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    have h1 := QD.Lib.Approx.norm_one_le (n := Λ)
    have : τ * ‖R‖ ≤ 1 := by
      calc τ * ‖R‖ ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left hRn' hτ.le
        _ = 1 := mul_inv_cancel₀ hτ.ne'
    linarith
  -- the factorization
  set E' := (τ : ℂ) • ((X - K) * (1 - S) * R) with hE'
  have hNK : N = Ki + (τ : ℂ) • (1 - S) := by
    rw [hN, hKi, hτdef]; push_cast; module
  have hfac : 1 + (τ : ℂ) • (X * (1 - S)) = K * (1 + Ki * E') * N := by
    have h1 : K * (1 + Ki * E') * N = K * N + E' * N := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hKKi, Matrix.one_mul, Matrix.add_mul]
    have h2 : E' * N = (τ : ℂ) • ((X - K) * (1 - S)) := by
      rw [hE', Matrix.smul_mul, Matrix.mul_assoc _ R N, hRN, Matrix.mul_one]
    have h3 : K * N = 1 + (τ : ℂ) • (K * (1 - S)) := by
      rw [hNK, Matrix.mul_add, hKKi, Matrix.mul_smul]
    rw [h1, h2, h3, Matrix.sub_mul, smul_sub]
    abel
  have hsmall : ‖-(Ki * E')‖ < 1 := by
    rw [norm_neg]
    have hE'n : ‖E'‖ ≤ ε * 2 := by
      rw [hE', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      calc τ * ‖(X - K) * (1 - S) * R‖ ≤ τ * (‖X - K‖ * ‖(1 - S) * R‖) := by
            rw [Matrix.mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ.le
        _ = (τ * ‖X - K‖) * ‖(1 - S) * R‖ := by ring
        _ ≤ ε * 2 := mul_le_mul hX h1SRn (norm_nonneg _) ((mul_nonneg hτ.le (norm_nonneg _)).trans hX)
    calc ‖Ki * E'‖ ≤ ‖Ki‖ * ‖E'‖ := norm_mul_le _ _
      _ ≤ 1 * (ε * 2) := mul_le_mul hKin hE'n (norm_nonneg _) zero_le_one
      _ < 1 := by linarith
  have hmid : IsUnit (1 + Ki * E') := by
    have := isUnit_one_sub_of_norm_lt_one hsmall
    rwa [sub_neg_eq_add] at this
  have hKu' : IsUnit K := (Matrix.isUnit_nonsing_inv_iff).2 hKu
  change IsUnit (1 + (τ : ℂ) • (X * (1 - S)))
  rw [hfac]
  exact (hKu'.mul hmid).mul hNu

/-- **The transfer is defined under the distance bound at a real energy** (§10.2): if the distance from the walk at
`(z, z̄)` with `Im z = 0` and `|m| = 1` is at most `μ < 1/2`, then `1 + τX(1 - S)` is invertible. -/
lemma isUnit_transfer_of_distFromWalk {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (𝒬 : Matrix Λ Λ ℂ) {z m : ℂ} (hz : z.im = 0) (hm : ‖m‖ = 1) (g₁ g₂ : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) {μ : ℝ} (hμ : μ < 1 / 2)
    (hd : distFromWalk (walkMatrix c Λ) 𝒬 s z (conj z) m (conj m) g₁ g₂ X ≤ ENNReal.ofReal μ) :
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx (walkMatrix c Λ)))) := by
  unfold distFromWalk distOpp at hd
  have hΔ : ‖specGap z (conj z)‖ = 0 := by
    rw [QD.Lib.OrbSiteFacts.specGap_conj_self, hz, Complex.ofReal_zero, norm_zero]
  have hl : walkLambda m (conj m) = 1 := by
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
    simp
  have hK : walkKernel (walkMatrix c Λ) s m (conj m) =
      ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ))⁻¹ := by
    rw [walkKernel, hl]
  rw [hΔ, add_zero, hK, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at hd
  have h2 := (le_add_self.trans le_self_add).trans hd
  rcases (ENNReal.ofReal_le_ofReal_iff').1 h2 with h | h
  · exact isUnit_transfer_of_near hc hdeg hs0 hs1 h hμ
  · exact isUnit_transfer_of_near hc hdeg hs0 hs1 h (by norm_num)

end QD.Initial
