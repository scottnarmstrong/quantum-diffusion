module

public import QD.Proofs.FContinuation.BFeedRad

/-!
# Proposition 11.5, part (b): the good event of `feed_mesh` from clause (a) and `M7aInversesClaim`

proof of Proposition 11.5 ("the inverses of Lemma 11.3, Step 2, stay bounded"; "Its relative change is
at most `C‖𝒬(v_{s_2} - v_{s_1})‖_∞`"). `FeedGood` (`BFeedPt.lean`) is clause (a) for both parameters and, at a real parameter,
the transfer inverses of the continued data and `τ'𝒴₂`: by `M7aInversesClaim` (d) at `s₀ = s_a`, `s = s₁, s₂`, with (b) at `s'`
(`‖τ'K⁺_{s'}‖ ≤ τ' h(s')² = 1`), all at most `K_F = C + 1` (`feedGood_of`). Clause (f) with `τ' = 2|Δ|/c + 1` gives
`|v_*| ≥ c/2` (`vStar_ge`).
-/

@[expose] public section

open Set
open scoped NNReal Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.FContinuation

/-- From clause (f): `|v_*| ≥ c/2`. -/
lemma vStar_ge {cf : ℝ} (hcf : 0 < cf) {Δ v : ℂ} (hf : ∀ τ : ℝ, 0 ≤ τ → cf * (‖Δ‖ + τ) ≤ ‖Δ + τ * v‖) :
    cf / 2 ≤ ‖v‖ := by
  set τ : ℝ := 2 * ‖Δ‖ / cf + 1 with hτ
  have hτ0 : 0 < τ := by positivity
  have hcτ : cf * τ = 2 * ‖Δ‖ + cf := by rw [hτ]; field_simp
  have h1 := (hf τ hτ0.le).trans (norm_add_le _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le] at h1
  have h2 : cf / 2 * τ ≤ ‖v‖ * τ := by nlinarith [norm_nonneg Δ]
  exact le_of_mul_le_mul_right h2 hτ0

/-- **The good event of one path at a real parameter**: the transfer inverses of the continued data from `M7aInversesClaim` (d).
-/
theorem feedGood_of (hinv : QD.M7aInversesClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ cf KF ε₂₀ : ℝ, 0 < cf ∧ 1 ≤ KF ∧ 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → η ≤ 1 → z₁.im = η → z₂.im = η → z₁.re ∈ Icc a b → z₂.re ∈ Icc a b →
      (η = 0 → z₁ = z₂) →
      cf / 2 ≤ ‖vStarPair (mscF z₁) (mscLowF z₂)‖ ∧
      ∀ (M : ℕ) (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa s₁ s₂ s' : ℝ≥0) (d : ℝ),
        sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s' → (s' : ℝ) ≤ 1 → (η = 0 → (s' : ℝ) < 1) →
        heightLength (1 - (s' : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η →
        (η = 0 → (1 - (s₁ : ℝ) + η) * matOpNorm (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ -
          walkKernel (walkMatrix c Λ) s₁ (mscF z₁) (mscLowF z₂)) ≤ ε₂) →
        (η = 0 → (1 - (s₂ : ℝ) + η) * matOpNorm (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ -
          walkKernel (walkMatrix c Λ) s₂ (mscF z₁) (mscLowF z₂)) ≤ ε₂) →
        (∀ x, matOpNorm (block (G z₁ s₂ - G z₁ s₁) x x) ≤ d) → (∀ x, matOpNorm (block (G z₂ s₂ - G z₂ s₁) x x) ≤ d) →
        FeedGood (walkMatrix c Λ) η z₁ z₂ G s₁ s₂ s' d KF := by
  obtain ⟨cf, C, ε₂₀, _, hcf, hC, hε₂₀, -, hI⟩ := hinv cstar hc0 hc1 a b ha hab hb
  refine ⟨cf, C + 1, min ε₂₀ 1, hcf, by linarith, lt_min hε₂₀ one_pos, ?_⟩
  intro ε₂ hε0 hε n Λ hΛ c hc hdeg η z₁ z₂ hη0 hη1 h₁ h₂ hr₁ hr₂ hz
  obtain ⟨hf, hJ⟩ := hI ε₂ hε0 (hε.trans (min_le_left _ _)) n Λ hΛ c hc hdeg η z₁ z₂ hη0 hη1 h₁ h₂ hr₁ hr₂
  have hlow : mscLowF z₂ = conj (mscF z₂) := by
    have e : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl h₂.symm
    have := mscLowF_eq (E := z₂.re) hη0
    rwa [e] at this
  refine ⟨vStar_ge hcf fun τ hτ => by rw [hlow]; exact hf τ hτ, ?_⟩
  intro M G sa s₁ s₂ s' d g1 g2 g3 g4 g5 hhh hs₁ hs₂ hd₁ hd₂
  refine ⟨hd₁, hd₂, fun h0 => ?_⟩
  have e := hz h0
  have hε1 : ε₂ ≤ 1 := hε.trans (min_le_right _ _)
  have hs'1 : (s' : ℝ) < 1 := g5 h0
  have hpos : 0 < 1 - (s' : ℝ) + η := by linarith
  have t1 : (sa : ℝ) ≤ s₁ := NNReal.coe_le_coe.2 g1
  have t2 : (s₁ : ℝ) ≤ s₂ := NNReal.coe_le_coe.2 g2
  have t3 : (s₂ : ℝ) ≤ s' := NNReal.coe_le_coe.2 g3
  have small : ∀ s : ℝ≥0, (s : ℝ) ≤ s' → (1 - (s : ℝ) + η) * matOpNorm (twoRes (G z₁ s) (G z₂ s)ᴴ -
      walkKernel (walkMatrix c Λ) s (mscF z₁) (mscLowF z₂)) ≤ ε₂ →
      (heightLength (1 - (s : ℝ)) η ^ 2)⁻¹ * matOpNorm (twoRes (G z₁ s) (G z₂ s)ᴴ -
        walkKernel (walkMatrix c Λ) s (mscF z₁) (conj (mscF z₂))) ≤ ε₂ := fun s hs h => by
    rw [QD.Lib.FContinuationShared.heightLength_sq_inv (by linarith), ← hlow]; exact h
  have D₁ := (hJ sa s₁ s' sa.2 t1 (t2.trans t3) g4 hpos hhh).2.2.2.2.2.2.2 h0 e _ (small s₁ (t2.trans t3) (hs₁ h0))
  have D₂ := (hJ sa s₂ s' sa.2 (t1.trans t2) t3 g4 hpos hhh).2.2.2.2.2.2.2 h0 e _ (small s₂ t3 (hs₂ h0))
  have B' := (hJ sa s' s' sa.2 ((t1.trans t2).trans t3) le_rfl g4 hpos hhh).2.2.1
  obtain ⟨y₂, -, u₂, -, n₂, -⟩ := D₂
  obtain ⟨-, -, u₁, -, n₁, -⟩ := D₁
  refine ⟨u₂, u₁, n₂.trans (by linarith), n₁.trans (by linarith), ?_⟩
  -- `‖τ'𝒴₂‖ ≤ τ'‖𝒴₂ - K⁺_{s'}‖ + τ'‖K⁺_{s'}‖ ≤ Cε₂ + 1`
  have hτ : 0 < 1 - (s' : ℝ) := by linarith
  have hK : (1 - (s' : ℝ)) * matOpNorm (walkKernel (walkMatrix c Λ) s' (mscF z₁) (conj (mscF z₂))) ≤ 1 := by
    have hsq := QD.Lib.FContinuationShared.heightLength_sq_inv (τ := 1 - (s' : ℝ)) (η := η) hpos
    have hh0 : 0 < heightLength (1 - (s' : ℝ)) η ^ 2 := by
      have := inv_pos.1 (hsq ▸ hpos)
      exact this
    have := mul_le_mul_of_nonneg_left B' hτ.le
    calc _ ≤ (1 - (s' : ℝ)) * heightLength (1 - (s' : ℝ)) η ^ 2 := this
      _ ≤ (1 - (s' : ℝ) + η) * heightLength (1 - (s' : ℝ)) η ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hh0.le
      _ = 1 := by rw [← hsq, inv_mul_cancel₀ hh0.ne']
  set Y := continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ)
  set Kp := walkKernel (walkMatrix c Λ) s' (mscF z₁) (conj (mscF z₂))
  have hn : ‖Y‖ ≤ ‖Y - Kp‖ + ‖Kp‖ := by
    have := norm_add_le (Y - Kp) Kp
    rwa [sub_add_cancel] at this
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have y₂' : (1 - (s' : ℝ)) * ‖Y - Kp‖ ≤ C * ε₂ := y₂
  have hK' : (1 - (s' : ℝ)) * ‖Kp‖ ≤ 1 := hK
  nlinarith

end QD.FContinuation
