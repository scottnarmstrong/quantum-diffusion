module

public import QD.Statements.M7.M7aInversesClaim
public import QD.Proofs.FContinuation.APieces
public import QD.Proofs.FContinuation.Closed
public import QD.Lib.FContinuationShared

/-!
# Proposition 11.5, part (b): the continuation inverses

Source: ("The distance bounds give (11.8) with `2ε₂` and the gap in
(11.9)") and `M7aInversesClaim` (c), (d). On a doubling interval `[s_a, s_b]`, at `s_a ≤ s₁ ≤ s₂ ≤ s_b`, the
distances at `s₁` bound `h^{-2}‖X - K_{s₁}‖` for the conjugate and the equal-sign pair (`small_of_distFromWalk`,
`small_of_distSame`), so the continuation inverses `1 - (s₂ - s₁)XS` exist and, at a real parameter, so does the transfer of the
continued data (`b_units`). These are the side conditions of clause (b) of the statement.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The gap of a conjugate pair with a common imaginary part `η` has modulus at least `η`. -/
lemma le_norm_specGap_conj {z₁ z₂ : ℂ} {η : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) : η ≤ ‖specGap z₁ (conj z₂)‖ := by
  have hre : (specGap z₁ (conj z₂)).re = η := by
    simp only [specGap, Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply, h₁, h₂]
    norm_num
    ring
  rw [← hre]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- The opposite-sign distance bounds `(τ + η)‖X - K‖`. -/
lemma small_of_distFromWalk {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {s η ε : ℝ} {z₁ z₂ m₁ m₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    {X : Matrix Λ Λ ℂ} (hε : 0 ≤ ε) (h₁ : z₁.im = η) (h₂ : z₂.im = η)
    (hd : distFromWalk S 𝒬 s z₁ (conj z₂) m₁ m₂ g₁ g₂ X ≤ ENNReal.ofReal ε) :
    (1 - s + η) * matOpNorm (X - walkKernel S s m₁ m₂) ≤ ε := by
  have h2 : ENNReal.ofReal ((1 - s + ‖specGap z₁ (conj z₂)‖) * matOpNorm (X - walkKernel S s m₁ m₂)) ≤
      ENNReal.ofReal ε := by
    refine le_trans ?_ hd
    rw [distFromWalk, distOpp]
    exact le_add_right (le_add_left le_rfl)
  rw [ENNReal.ofReal_le_ofReal_iff hε] at h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (matOpNorm_nonneg _)) h2
  linarith [le_norm_specGap_conj h₁ h₂]

/-- **The continuation inverses of clause (b).** -/
theorem b_units (hinv : QD.M7aInversesClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → η ≤ 1 → z₁.im = η → z₂.im = η → z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    ∀ sa s₁ s₂ : ℝ, 0 ≤ sa → sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 → 0 < 1 - s₂ + η →
      heightLength (1 - s₂) η ≤ 2 * heightLength (1 - sa) η →
    ∀ Xo Xs : Matrix Λ Λ ℂ,
      (1 - s₁ + η) * matOpNorm (Xo - walkKernel (walkMatrix cf Λ) s₁ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ →
      distSame (1 - s₁) η Xs (walkKernel (walkMatrix cf Λ) s₁ (mscF z₁) (mscF z₂)) ≤ ε₂ →
      IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xo * cplx (walkMatrix cf Λ))) ∧
      IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xs * cplx (walkMatrix cf Λ))) ∧
      (η = 0 → z₁ = z₂ → IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) •
        (continuation (walkMatrix cf Λ) (s₂ - s₁) Xo * (1 - cplx (walkMatrix cf Λ))))) := by
  obtain ⟨_, _, ε₂₀, _, -, -, hε₂₀, -, hI⟩ := hinv cstar hc0 hc1 a b ha hab hb
  refine ⟨ε₂₀, hε₂₀, fun ε₂ hε0 hε n Λ hΛ cf hc hdeg η z₁ z₂ hη0 hη1 h₁ h₂ hr₁ hr₂ sa s₁ s₂ hsa h1 h2 h2' hpos hh
    Xo Xs ho hs => ?_⟩
  obtain ⟨-, hJ⟩ := hI ε₂ hε0 hε n Λ hΛ cf hc hdeg η z₁ z₂ hη0 hη1 h₁ h₂ hr₁ hr₂
  obtain ⟨-, -, -, -, -, hC, -, hD⟩ := hJ sa s₁ s₂ hsa h1 h2 h2' hpos hh
  have hpos₁ : 0 < 1 - s₁ + η := by linarith
  have hsq := QD.Lib.FContinuationShared.heightLength_sq_inv (τ := 1 - s₁) (η := η) hpos₁
  have ho' : (heightLength (1 - s₁) η ^ 2)⁻¹ *
      matOpNorm (Xo - walkKernel (walkMatrix cf Λ) s₁ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ := by
    rw [hsq]; exact ho
  have hs' : (heightLength (1 - s₁) η ^ 2)⁻¹ *
      matOpNorm (Xs - walkKernel (walkMatrix cf Λ) s₁ (mscF z₁) (mscF z₂)) ≤ ε₂ := by
    rw [hsq]; exact hs
  refine ⟨(hC Xo (Or.inl ho')).1, (hC Xs (Or.inr hs')).1, fun h0 he => ?_⟩
  exact (hD h0 he Xo ho').2.2.1

end QD.FContinuation
