module

public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.TransferSums
public import QD.Lib.OrbDiagSolve
public import QD.Lib.Semicircle

/-!
# `M2UncenteredClaim` (a): the two sums of a difference of uncentered comparison matrices

§6.2: "For the uncentered `C_{τ'}`, the two sums of a difference at fixed spectral parameters and horizon are
therefore both `α_{τ'}τ'𝒬(v₂ - v₁)/(Δ + τ'v_*)`". Both sums of `C_{τ'}` are `α_{τ'}T_{τ'}ᵗ𝟙` (`QD.Lib.TransferSums.sums_centredC`, the
zero sums of `C°_{τ'}`), and `T_{τ'}ᵗ𝟙 = 𝟙 + τ'/(Δ + τ'v_*) 𝒬(v - v_*𝟙)`. The denominator `Δ + τ'v_*` is nonzero: its real part is
`η + τ' Re v_*` with `Re v_* > 0` by the semicircle equation (`MscEquationClaim`), and when `η = τ' = 0` it is `Δ ≠ 0`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M2UncenteredClaim

/-- `Re Δ = η` for `z₁ = E₁ + iη`, `z₂ = E₂ - iη`. -/
lemma re_specGap (E₁ E₂ η : ℝ) : (specGap ⟨E₁, η⟩ ⟨E₂, -η⟩).re = η := by
  have e : specGap ⟨E₁, η⟩ ⟨E₂, -η⟩ = ⟨η, (E₂ - E₁) / 2⟩ := by
    rw [specGap, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    apply Complex.ext
    · simp
    · simp
      ring
  rw [e]

/-- `Re v_* = (Im m₁ - Im m₂)/2`. -/
lemma re_vStarPair (m₁ m₂ : ℂ) : (vStarPair m₁ m₂).re = (m₁.im - m₂.im) / 2 := by
  have e : vStarPair m₁ m₂ = ⟨(m₁.im - m₂.im) / 2, -(m₁.re - m₂.re) / 2⟩ := by
    rw [vStarPair, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    apply Complex.ext <;> simp
  rw [e]

/-- The semicircle values of an opposite-sign pair in the bulk lie on opposite sides of the real axis. -/
lemma im_pair (hmsc : QD.MscEquationClaim.Stmt) {E₁ E₂ η : ℝ} (h₁ : -2 < E₁ ∧ E₁ < 2) (h₂ : -2 < E₂ ∧ E₂ < 2) :
    0 < (if 0 < η then scStieltjes ⟨E₁, η⟩ else mscBoundary E₁).im ∧
      (if 0 < η then scStieltjes ⟨E₂, -η⟩ else conj (mscBoundary E₂)).im < 0 := by
  by_cases hη : 0 < η
  · simp only [hη, ite_true]
    refine ⟨(hmsc.1 ⟨E₁, η⟩ hη).2, ?_⟩
    have e : (⟨E₂, -η⟩ : ℂ) = conj ⟨E₂, η⟩ := by
      apply Complex.ext <;> simp
    rw [e, QD.Lib.Semicircle.scStieltjes_conj, Complex.conj_im, neg_lt_zero]
    exact (hmsc.1 ⟨E₂, η⟩ hη).2
  · simp only [hη, ite_false]
    refine ⟨?_, ?_⟩
    · exact (hmsc.2 E₁ h₁.1 h₁.2).2.2.2
    · rw [Complex.conj_im, neg_lt_zero]
      exact (hmsc.2 E₂ h₂.1 h₂.2).2.2.2

/-- The denominator `Δ + τ'v_*` is nonzero when `Re Δ = η ≥ 0`, `τ' ≥ 0`, `Re v_* > 0` and `|Δ| + τ' > 0`. -/
lemma den_ne_zero {Δ vs : ℂ} {τ η : ℝ} (hΔ : Δ.re = η) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hvs : 0 < vs.re)
    (hpos : 0 < ‖Δ‖ + τ) : Δ + τ * vs ≠ 0 := by
  intro h
  have hre : η + τ * vs.re = 0 := by
    have := congrArg Complex.re h
    rwa [Complex.add_re, Complex.re_ofReal_mul, hΔ, Complex.zero_re] at this
  have hτv : 0 ≤ τ * vs.re := mul_nonneg hτ hvs.le
  have hτ0 : τ = 0 := by
    have h0 : τ * vs.re = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hvs.ne'
  rw [hτ0, Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [h, hτ0, norm_zero, add_zero] at hpos
  exact lt_irrefl _ hpos

/-- Both sums of a difference of uncentered comparison matrices with Ward data at the horizon. -/
lemma diff_sums {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ}
    (hS : (cplx S)ᵀ = cplx S) (hS1 : cplx S *ᵥ 1 = 1) (hQ1 : 𝒬 *ᵥ 1 = 1) (hQT : 𝒬ᵀ = 𝒬) {τ : ℝ} {Δ vs : ℂ}
    (hd : Δ + τ * vs ≠ 0) {v₁ v₂ : n → ℂ} {Y₁ Y₂ : Matrix n n ℂ} (hW₁ : WardPair S τ Δ v₁ Y₁)
    (hW₂ : WardPair S τ Δ v₂ Y₂) :
    (centredC S τ Y₂ (transformT 𝒬 τ Δ vs v₂) - centredC S τ Y₁ (transformT 𝒬 τ Δ vs v₁)) *ᵥ (fun _ => 1) =
        (alphaTau τ Δ vs * τ / (Δ + τ * vs)) • (𝒬 *ᵥ (v₂ - v₁)) ∧
      (centredC S τ Y₂ (transformT 𝒬 τ Δ vs v₂) - centredC S τ Y₁ (transformT 𝒬 τ Δ vs v₁))ᵀ *ᵥ (fun _ => 1) =
        (alphaTau τ Δ vs * τ / (Δ + τ * vs)) • (𝒬 *ᵥ (v₂ - v₁)) := by
  obtain ⟨r₁, c₁⟩ := QD.Lib.TransferSums.sums_centredC hS hS1 hQ1 hd hW₁
  obtain ⟨r₂, c₂⟩ := QD.Lib.TransferSums.sums_centredC hS hS1 hQ1 hd hW₂
  have hT : alphaTau τ Δ vs • ((transformT 𝒬 τ Δ vs v₂)ᵀ *ᵥ (fun _ => 1) -
      (transformT 𝒬 τ Δ vs v₁)ᵀ *ᵥ (fun _ => 1)) = (alphaTau τ Δ vs * τ / (Δ + τ * vs)) • (𝒬 *ᵥ (v₂ - v₁)) := by
    rw [QD.Lib.OrbDiagSolve.transformT_transpose_mulVec_one hQT,
      QD.Lib.OrbDiagSolve.transformT_transpose_mulVec_one hQT, add_sub_add_left_eq_sub, ← smul_sub,
      ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, smul_smul, mul_div_assoc]
  have e : (1 : n → ℂ) = fun _ => 1 := rfl
  rw [e] at r₁ c₁ r₂ c₂
  constructor
  · rw [Matrix.sub_mulVec, r₁, r₂, ← smul_sub, hT]
  · rw [Matrix.transpose_sub, Matrix.sub_mulVec, c₁, c₂, ← smul_sub, hT]

end QD.M2UncenteredClaim
