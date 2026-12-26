module

public import QD.Proofs.Critical.Realization
public import QD.Proofs.Critical.Scales
public import QD.Statements.M14.Shells
public import QD.Lib.RestrictNorm
public import QD.Lib.EntryOpNorm
public import QD.Lib.BallCount

/-!
# Proposition 22.2: the shell facts of one realization and the error of Step 3 at the level of `r`

proof of Proposition 22.2: on the event of Corollary 19.5 the shell bounds hold with constant `K`; Proposition 19.3 (a)
decomposes `ψ`,
`Y₀ = Y(E)` is positive semidefinite with entries at most `K`, and the coefficients satisfy `δ ∑|w_k|² ≤ r^{β/10⁶} Z_H` (for
`l = 0` the coefficient is the restriction of `ψ`, of norm at most one). The error of Step 3 is `levelError` at the level of `r`.
-/

@[expose] public section

open MeasureTheory Real UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexOrder

namespace QD.Critical

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ}

lemma spread_weight_le {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) (hδ : 0 < δ) {ρ Z : ℝ}
    (h : max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤ ρ * Z) :
    δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (spreadCoeff H x₀ l E δ ψ k) ^ 2 ≤ ρ * Z := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hs : ∑ k ∈ Finset.range (0 + 2), vecNorm2 (spreadCoeff H x₀ 0 E δ ψ k) ^ 2 =
        vecNorm2 (restrictToCube (shellBall x₀ (0 + 1)) ψ) ^ 2 := by
      simp [Finset.sum_range_succ, spreadCoeff, vecNorm2]
    rw [hs]
    have h1 := QD.Lib.RestrictNorm.vecNorm2_restrict_le (shellBall x₀ (0 + 1)) ψ
    rw [hψ.1] at h1
    have h0 := QD.Lib.L1Shells.vecNorm2_nonneg (restrictToCube (shellBall x₀ (0 + 1)) ψ)
    have hsq : vecNorm2 (restrictToCube (shellBall x₀ (0 + 1)) ψ) ^ 2 ≤ 1 := by nlinarith
    have h2 : δ * vecNorm2 (restrictToCube (shellBall x₀ (0 + 1)) ψ) ^ 2 ≤ δ ^ (2 * 0 + 1) := by
      rw [show 2 * 0 + 1 = 1 by rfl, pow_one]
      nlinarith
    exact h2.trans ((le_max_left _ _).trans h)
  · have hs : ∀ k, spreadCoeff H x₀ l E δ ψ k = shellCoeff H x₀ l E δ ψ k := fun k => by
      simp [spreadCoeff, hl.ne']
    simp only [hs]
    exact (le_max_right _ _).trans h

/-- **The shell facts** of one realization. -/
lemma shell_facts (hShells : QD.Shells.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ) (hH : IsShellSetting H)
    {j₁ j₂ K : ℝ} (hj₁ : -3 ≤ j₁) (hj₂ : j₂ ≤ 3) (hK1 : 1 ≤ K)
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hSB : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂)
    {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) {ρ Z : ℝ}
    (hmass : max (δ ^ (2 * l + 1)) (δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (shellCoeff H x₀ l E δ ψ k) ^ 2) ≤ ρ * Z) :
    (1 ≤ l → ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)))) ∧
      (Y E).PosSemidef ∧ (∀ p q, ‖Y E p q‖ ≤ K) ∧
      δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (spreadCoeff H x₀ l E δ ψ k) ^ 2 ≤ ρ * Z ∧
      IsUnit (ballMatrix H x₀ l (E : ℂ)) := by
  have hE : E ∈ Set.Icc j₁ j₂ := ⟨by linarith, by linarith⟩
  obtain ⟨hpsd, hnorm⟩ := hSB.2.1.2.1 E hE
  exact ⟨fun _ => (hShells.1 M H Φ hH hΦ x₀ l E δ K j₁ j₂ hδ hδ1 hK1 hj₁ h₁ h₂ hj₂ Y hSB ψ hψ).1, hpsd,
    fun p q => (QD.Lib.EntryOpNorm.norm_entry_le _ p q).trans hnorm, spread_weight_le hψ hδ hmass, (hSB.1.2.2 E hE).1⟩

/-- The error of Step 3 at the level `J` is `levelError`. -/
lemma stepError_eq (M : ℕ) (x₀ : Site) (l : ℕ) (σ β A Cg J r K : ℝ) :
    stepError M x₀ l (J ^ (-(150 * σ))) A (Cg * (J ^ (σ / 2)) ^ 12) K (r ^ (β / 10 ^ 6)) r =
      levelError σ β A Cg (Fintype.card (shellBall x₀ (l + 1) × Fin M)) l J r K := by
  unfold stepError levelError
  ring

/-- The number of sites and orbitals of the ball, uniformly in the centre. -/
lemma card_le (M : ℕ) (x₀ : Site) (l : ℕ) :
    (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) ≤ (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 3 * M := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (QD.Lib.BallCount.card_ball_le_cube x₀ (l + 1)) (Nat.cast_nonneg M)

end QD.Critical
