module

public import QD.Proofs.Continuation.Spectral
public import QD.Lib.Walk

/-!
# Stability of the continuation for equal signs (proof of Proposition 5.9, Step 4)

`(1 - (s' - s)K_s S)⁻¹ = (λ - s'S)⁻¹(λ - sS)` is bounded by `2/c` since `Re(s'/λ) ≤ 1 - c` ((5.9)); a perturbation with
`(s' - s)‖X - K_s‖ ≤ R₀` keeps the inverse bounded, and
`𝒴 - 𝒴' = (1 - (s' - s)XS)⁻¹ (X - X') (1 - (s' - s)SX')⁻¹`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- `|1 - zμ| ≥ c` for `0 ≤ μ ≤ 1` and `Re z ≤ 1 - c`, `c ≤ 1`. -/
lemma le_norm_one_sub_mul {z : ℂ} {c μ : ℝ} (hc1 : c ≤ 1) (hz : z.re ≤ 1 - c) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    c ≤ ‖1 - z * μ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases le_or_gt z.re 0 with h | h
  · nlinarith
  · nlinarith

/-- Existence and the Lipschitz bound of the continuation for equal signs. -/
theorem same_step {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hS : cplx S = fc U fun k => (μ k : ℂ)) (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1)
    (hM1 : ∀ (δ : ℝ) (X : Matrix n n ℂ), IsUnit (1 - (δ : ℂ) • (X * cplx S)) →
      IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹)
    {m₁ m₂ : ℂ} {c η s s' R₀ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) (hs0 : 0 ≤ s) (hss' : s ≤ s')
    (hs'1 : s' ≤ 1) (hpos : 0 < η + (1 - s')) (hlamn : 1 + η ≤ ‖walkLambda m₁ m₂‖)
    (hre : ((s' : ℂ) / walkLambda m₁ m₂).re ≤ 1 - c) (hR : R₀ ≤ c / 4) :
    (∀ X : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R₀ →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
    (∀ X X' : Matrix n n ℂ, distSame (1 - s) η X (walkKernel S s m₁ m₂) ≤ R₀ →
      distSame (1 - s) η X' (walkKernel S s m₁ m₂) ≤ R₀ →
      distSame (1 - s') η (continuation S (s' - s) X) (continuation S (s' - s) X') ≤
        16 / c ^ 2 * (((1 - s') + η) / ((1 - s) + η)) * distSame (1 - s) η X X') := by
  set lam := walkLambda m₁ m₂ with hlam
  have hlam1 : 1 ≤ ‖lam‖ := by linarith
  have hlam0 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hlam1; linarith
  have hτη : 0 < (1 - s) + η := by linarith
  set δ : ℝ := s' - s with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδτ : δ ≤ (1 - s) + η := by rw [hδ]; linarith
  -- the scalar bounds
  have hne : ∀ k, lam - s * μ k ≠ 0 := fun k => by
    intro h
    have h1 : ‖lam‖ ≤ s * μ k := by
      rw [sub_eq_zero] at h
      rw [h, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0,
        Real.norm_of_nonneg (hμ k).1]
    nlinarith [(hμ k).1, (hμ k).2]
  have hlow : ∀ k, c * ‖lam‖ ≤ ‖lam - s' * μ k‖ := fun k => by
    have h1 := le_norm_one_sub_mul hc1 hre (hμ k).1 (hμ k).2
    have e : lam - s' * μ k = lam * (1 - (s' : ℂ) / lam * μ k) := by field_simp
    rw [e, norm_mul]
    nlinarith [norm_nonneg lam]
  have hne' : ∀ k, lam - s' * μ k ≠ 0 := fun k h => by
    have := hlow k
    rw [h, norm_zero] at this
    nlinarith
  have hK := walkKernel_fc hU1 hU2 hS hne
  simp only [← hlam] at hK
  set K := walkKernel S s m₁ m₂ with hKdef
  -- `B = 1 - (s' - s) K S` and its inverse
  have hB : 1 - (δ : ℂ) • (K * cplx S) = fc U fun k => (lam - s' * μ k) / (lam - s * μ k) := by
    rw [hK, hS, fc_mul hU1, fc_smul, ← fc_one hU2, fc_sub]
    congr 1
    funext k
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hδ]
    field_simp [hne k]
    push_cast
    ring
  have hB' : 1 - (δ : ℂ) • (cplx S * K) = 1 - (δ : ℂ) • (K * cplx S) := by
    rw [hK, hS, fc_mul hU1, fc_mul hU1, mul_comm]
  have hBne : ∀ k, (lam - s' * μ k) / (lam - s * μ k) ≠ 0 := fun k => div_ne_zero (hne' k) (hne k)
  have hBu : IsUnit (1 - (δ : ℂ) • (K * cplx S)) := by rw [hB]; exact isUnit_fc hU1 hU2 hBne
  have hBinv : ‖(1 - (δ : ℂ) • (K * cplx S))⁻¹‖ ≤ 2 / c := by
    rw [hB, fc_inv hU1 hU2 hBne]
    refine norm_fc_le hU2 (by positivity) fun k => ?_
    simp only [Pi.inv_apply, inv_div, norm_div]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (hlow k)) hc]
    have h1 : ‖lam - s * μ k‖ ≤ 2 * ‖lam‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (hμ k).1]
      nlinarith [(hμ k).1, (hμ k).2]
    nlinarith [hlow k]
  have hSn : ‖cplx S‖ ≤ 1 := by
    rw [hS]
    refine norm_fc_le hU2 zero_le_one fun k => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hμ k).1]
    exact (hμ k).2
  have hmn : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  -- the perturbation
  have hpert : ∀ X : Matrix n n ℂ, distSame (1 - s) η X K ≤ R₀ →
      IsUnit (1 - (δ : ℂ) • (X * cplx S)) ∧ ‖(1 - (δ : ℂ) • (X * cplx S))⁻¹‖ ≤ 4 / c ∧
      IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ ‖(1 - (δ : ℂ) • (cplx S * X))⁻¹‖ ≤ 4 / c := by
    intro X hX
    rw [distSame, hmn] at hX
    have hXK : ‖(δ : ℂ)‖ * ‖X - K‖ ≤ R₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hδ0]
      nlinarith [norm_nonneg (X - K)]
    set Bi := (1 - (δ : ℂ) • (K * cplx S))⁻¹
    have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hBu
    have hA : ‖Bi * ((δ : ℂ) • ((X - K) * cplx S))‖ ≤ 1 / 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_smul]
      have h1 : ‖(X - K) * cplx S‖ ≤ ‖X - K‖ := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (X - K)])
      have h2 : ‖(δ : ℂ)‖ * ‖(X - K) * cplx S‖ ≤ R₀ :=
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans hXK
      calc ‖Bi‖ * (‖(δ : ℂ)‖ * ‖(X - K) * cplx S‖) ≤ 2 / c * R₀ :=
            mul_le_mul hBinv h2 (by positivity) (by positivity)
        _ ≤ 2 / c * (c / 4) := mul_le_mul_of_nonneg_left hR (by positivity)
        _ = 1 / 2 := by field_simp; ring
    have hA' : ‖((δ : ℂ) • (cplx S * (X - K))) * Bi‖ ≤ 1 / 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_smul]
      have h1 : ‖cplx S * (X - K)‖ ≤ ‖X - K‖ := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (X - K)])
      have h2 : ‖(δ : ℂ)‖ * ‖cplx S * (X - K)‖ ≤ R₀ :=
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans hXK
      calc ‖(δ : ℂ)‖ * ‖cplx S * (X - K)‖ * ‖Bi‖ ≤ R₀ * (2 / c) :=
            mul_le_mul h2 hBinv (norm_nonneg _) (le_trans (by positivity) h2)
        _ ≤ c / 4 * (2 / c) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = 1 / 2 := by field_simp; ring
    have hq : (1 / 2 : ℝ) < ‖(1 : ℂ)‖ := by rw [norm_one]; norm_num
    obtain ⟨hu, hi⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hA hq
    obtain ⟨hu', hi'⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hA' hq
    rw [one_smul] at hu hi hu' hi'
    rw [norm_one] at hi hi'
    have e1 : 1 - (δ : ℂ) • (X * cplx S) = (1 - (δ : ℂ) • (K * cplx S)) * (1 - Bi * ((δ : ℂ) • ((X - K) * cplx S))) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mul,
        Matrix.sub_mul, smul_sub]
      abel
    have e2 : 1 - (δ : ℂ) • (cplx S * X) = (1 - ((δ : ℂ) • (cplx S * (X - K))) * Bi) * (1 - (δ : ℂ) • (K * cplx S)) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBd, Matrix.mul_one,
        Matrix.mul_sub, smul_sub, ← hB']
      abel
    have hud := (Matrix.isUnit_iff_isUnit_det _).1 hu
    have hud' := (Matrix.isUnit_iff_isUnit_det _).1 hu'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hBu.mul hu
    · rw [e1, Matrix.mul_inv_rev]
      calc _ ≤ ‖(1 - Bi * ((δ : ℂ) • ((X - K) * cplx S)))⁻¹‖ * ‖Bi‖ := norm_mul_le _ _
        _ ≤ (1 - 1 / 2)⁻¹ * (2 / c) := mul_le_mul hi hBinv (norm_nonneg _) (by norm_num)
        _ = 4 / c := by ring
    · rw [e2]; exact hu'.mul hBu
    · rw [e2, Matrix.mul_inv_rev]
      calc _ ≤ ‖Bi‖ * ‖(1 - ((δ : ℂ) • (cplx S * (X - K))) * Bi)⁻¹‖ := norm_mul_le _ _
        _ ≤ 2 / c * (1 - 1 / 2)⁻¹ := mul_le_mul hBinv hi' (norm_nonneg _) (by positivity)
        _ = 4 / c := by ring
  refine ⟨fun X hX => (hpert X hX).1, fun X X' hX hX' => ?_⟩
  obtain ⟨hu, hi, -, -⟩ := hpert X hX
  obtain ⟨hu', -, hu'', hi''⟩ := hpert X' hX'
  have hY' := (hM1 δ X' hu').2
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hd'' := (Matrix.isUnit_iff_isUnit_det _).1 hu''
  have hdiff : continuation S δ X - continuation S δ X' =
      (1 - (δ : ℂ) • (X * cplx S))⁻¹ * (X - X') * (1 - (δ : ℂ) • (cplx S * X'))⁻¹ := by
    rw [hY', continuation]
    have e : X - X' = X * (1 - (δ : ℂ) • (cplx S * X')) - (1 - (δ : ℂ) • (X * cplx S)) * X' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
      abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hd'', Matrix.mul_one, ← Matrix.mul_assoc (1 - (δ : ℂ) • (X * cplx S))⁻¹,
      Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  have hnorm : ‖continuation S δ X - continuation S δ X'‖ ≤ 16 / c ^ 2 * ‖X - X'‖ := by
    rw [hdiff]
    calc _ ≤ ‖(1 - (δ : ℂ) • (X * cplx S))⁻¹‖ * ‖X - X'‖ * ‖(1 - (δ : ℂ) • (cplx S * X'))⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 4 / c * ‖X - X'‖ * (4 / c) := by gcongr
      _ = 16 / c ^ 2 * ‖X - X'‖ := by ring
  rw [distSame, distSame, hmn, hmn]
  have hτ'η : 0 ≤ (1 - s') + η := by linarith
  calc ((1 - s') + η) * ‖continuation S δ X - continuation S δ X'‖ ≤ ((1 - s') + η) * (16 / c ^ 2 * ‖X - X'‖) :=
        mul_le_mul_of_nonneg_left hnorm hτ'η
    _ = 16 / c ^ 2 * (((1 - s') + η) / ((1 - s) + η)) * (((1 - s) + η) * ‖X - X'‖) := by
        field_simp
