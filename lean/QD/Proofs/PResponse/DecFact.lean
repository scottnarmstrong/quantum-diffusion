module

public import QD.Proofs.PResponse.ContinuumLip

/-!
# Proposition 17.1, Step 5: the solution map of Proposition 16.2 (proof of Proposition 17.1)

"The decaying solution `ū` exists and is unique (Proposition 16.2), and `|∂_ζ ū| ≤ P_1(1+|x|)^{-10}`." `dec_fact`: for a
symmetric positive definite `a`, `ρ > 0` and a test `f₁` within `K`, the solution map `ζ ↦ ū(ζ)` on `{Re ζ ≥ m}` exists, is
unique, and is Lipschitz on `{Re ζ ≥ m, |ζ| ≤ R}` with constant `C₁ Λ^{N₁}`.
-/

@[expose] public section

namespace QD.PResponse

/-- **The solution map of Proposition 16.2** with its Lipschitz bound. -/
theorem dec_fact (hdec : QD.PDecay.Stmt) : ∃ (C₁ : ℝ) (N₁ : ℕ), 0 ≤ C₁ ∧
    ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ m R K : ℝ), A.IsSymm → A.PosDef → 0 < ρ → 0 < m → 0 ≤ R → 0 ≤ K →
    ∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin K f₁ → ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, m ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, m ≤ ζ.re → IsDecayingSolution A ρ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, m ≤ ζ.re → ‖ζ‖ ≤ R → m ≤ ζ'.re → ‖ζ'‖ ≤ R →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤
          C₁ * (1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)) ^ N₁ * ‖ζ' - ζ‖ := by
  obtain ⟨C₁, N₁, hL⟩ := norm_sub_le_of_pdecay hdec
  obtain ⟨_, _, h0⟩ := hdec 0
  refine ⟨max C₁ 0, N₁, le_max_right _ _, fun A ρ m R K hs hpd hρ hm hR hK f₁ hf => ?_⟩
  have hex : ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm ∧ a'.PosDef ∧ 0 < ζ.re →
      ∃ u, IsDecayingSolution a' ρ ζ f₁ u := fun a' ζ h => ((h0 a' ρ K h.1 h.2.1 hρ f₁ hf).1 ζ h.2.2).exists
  classical
  let U : Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ := fun a' ζ =>
    if h : a'.IsSymm ∧ a'.PosDef ∧ 0 < ζ.re then (hex a' ζ h).choose else 0
  have hU : ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
      IsDecayingSolution a' ρ ζ f₁ (U a' ζ) := by
    intro a' ζ h1 h2 h3
    have h : a'.IsSymm ∧ a'.PosDef ∧ 0 < ζ.re := ⟨h1, h2, h3⟩
    have e : U a' ζ = (hex a' ζ h).choose := dite_eq_left_of_eq_true (eq_true h)
    rw [e]
    exact (hex a' ζ h).choose_spec
  refine ⟨U A, fun ζ hζ => hU A ζ hs hpd (hm.trans_le hζ), fun ζ ubar hζ hu => ?_, fun ζ ζ' h1 h2 h3 h4 y => ?_⟩
  · exact ((h0 A ρ K hs hpd hρ f₁ hf).1 ζ (hm.trans_le hζ)).unique hu (hU A ζ hs hpd (hm.trans_le hζ))
  · have hb := hL A ρ K hs hpd hρ f₁ hf U hU m R hm ζ ζ' h1 h2 h3 h4 y
    set Q := 1 + K + (1 + R + m⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)
    have hQ : 0 ≤ Q := by
      have : 0 ≤ matOpNorm A := norm_nonneg _
      have : 0 ≤ matOpNorm A⁻¹ := norm_nonneg _
      have : 0 ≤ m⁻¹ := inv_nonneg.2 hm.le
      have : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ.le
      positivity
    have hw0 : 0 ≤ (1 + ‖y‖) ^ (-10 : ℤ) := zpow_nonneg (by positivity) _
    have hw1 : (1 + ‖y‖) ^ (-10 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by simp) (by norm_num)
    have hd : 0 ≤ ‖ζ' - ζ‖ := norm_nonneg _
    have hQN : 0 ≤ Q ^ N₁ := pow_nonneg hQ _
    calc ‖U A ζ' y - U A ζ y‖ ≤ C₁ * Q ^ N₁ * (1 + ‖y‖) ^ (-10 : ℤ) * ‖ζ' - ζ‖ := hb
      _ ≤ max C₁ 0 * Q ^ N₁ * (1 + ‖y‖) ^ (-10 : ℤ) * ‖ζ' - ζ‖ := by gcongr; exact le_max_left _ _
      _ ≤ max C₁ 0 * Q ^ N₁ * 1 * ‖ζ' - ζ‖ := by
          have : 0 ≤ max C₁ 0 * Q ^ N₁ := mul_nonneg (le_max_right _ _) hQN
          gcongr
      _ = max C₁ 0 * Q ^ N₁ * ‖ζ' - ζ‖ := by ring

end QD.PResponse
