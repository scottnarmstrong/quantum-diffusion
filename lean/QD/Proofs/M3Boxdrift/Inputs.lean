module

public import QD.Statements.M3.M3Residual
public import QD.Statements.M3.M3Ward
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The two inputs of Lemma 7.9 at one time

`QD.M3Residual.Stmt` at `w₁ = w₂ = z`, `up = (true, false)`, all roots and all directions (the residual and the noise box
estimates, (7.31) and the last claim of Lemma 7.7, Lemma 7.8), and `QD.M3Ward.Stmt`
(the row and column sums of `|X⁺|` are at most `R⁴h²`, (7.6); `IsUnit (1 - τ 𝒳(G^*, G^*) S)`, (7.7)).
-/

public section

open scoped Matrix

namespace QD.M3Boxdrift

/-- `R = L^{ν₀} ≥ 1`. -/
lemma one_le_lengthR {L ν₀ : ℝ} (hL : 1 ≤ L) (hν : 0 ≤ ν₀) : 1 ≤ M3.lengthR L ν₀ :=
  Real.one_le_rpow hL hν

/-- **The residual and noise box estimates** (`QD.M3Residual.Stmt` at the conjugate pair). -/
theorem res_box (hRes : QD.M3Residual.Stmt) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ CV L₀ ε₂₀ : ℝ, 0 < CV ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ (g : Λ → ℂ) (υ : ℝ), 0 < υ → υ ≤ 1 →
    M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
    M3.FourthPowerHyp υ (heightLength (1 - s) η) (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) →
    M3.DataBounds (walkMatrix c Λ) s η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n L (M3.lengthR L ν₀) ε₂
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) g →
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) * cplx (walkMatrix c Λ))) ∧
    ∀ 𝒜 : Finset (Fin 3 → ℤ),
      √(M3.euclidNormSq (M3.residualDrift (walkMatrix c Λ) s (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
          (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ Finset.univ *ᵥ indicator 𝒜)) +
        √(M3.euclidNormSq ((M3.residualDrift (walkMatrix c Λ) s (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
          (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ Finset.univ)ᵀ *ᵥ indicator 𝒜)) ≤
        CV * M3.lengthR L ν₀ ^ 154 * υ * heightLength (1 - s) η ^ 3 *
          √(M3.boxMass (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
              (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ) (indicator 𝒜) +
            M3.boxQ (heightLength (1 - s) η) (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
              (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ) (indicator 𝒜)) ∧
      ∑ ι, (M3.euclidNormSq (pairNoise (walkMatrix c Λ) s (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
          (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ ι *ᵥ indicator 𝒜) +
        M3.euclidNormSq ((pairNoise (walkMatrix c Λ) s (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
          (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ ι)ᵀ *ᵥ indicator 𝒜)) ≤
        CV * M3.lengthR L ν₀ ^ 8 * υ * heightLength (1 - s) η ^ 4 *
          (M3.boxMass (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
              (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ) (indicator 𝒜) +
            M3.boxQ (heightLength (1 - s) η) (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
              (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ) (indicator 𝒜)) := by
  obtain ⟨CV, C, L₀, ε₂₀, hCV, -, hL₀, hε₂₀, h⟩ := hRes a b ha hab hb cstar hc0 hc1
  refine ⟨CV, L₀, ε₂₀, hCV, hL₀, hε₂₀, ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' n Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 E η hE hη0 hη1 g υ hυ0 hυ1 hbr h4 hdata
  have hmem : ∀ w ∈ ({(⟨E, η⟩ : ℂ), ⟨E, η⟩} : Set ℂ), w = ⟨E, η⟩ := by
    rintro w (rfl | rfl) <;> rfl
  have key := h ν₀ hν0 hν1 L hL ε₂ hε2 hε2' n Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 E E η hE hE hη0 hη1 true false
    (fun h => absurd h (by decide)) (fun _ => g) υ hυ0 hυ1
    (fun w hw => by obtain rfl := hmem w hw; exact hbr) (fun w hw => by obtain rfl := hmem w hw; exact ⟨h4, hdata⟩)
  obtain ⟨hunit, -, hbox⟩ := key
  refine ⟨hunit _ (Set.mem_insert _ _), fun 𝒜 => ?_⟩
  obtain ⟨hr, hn⟩ := hbox rfl rfl rfl 𝒜
  exact ⟨hr Finset.univ, hn Finset.univ⟩

/-- **The row and column sums of `|X⁺|` and the solve at `G^*`** (`QD.M3Ward.Stmt`). -/
theorem ward_box (hWard : QD.M3Ward.Stmt) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {cstar : ℝ}
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ L₀ ε₂₀ : ℝ, 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ g : Λ → ℂ,
    M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
    M3.DataBounds (walkMatrix c Λ) s η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n L (M3.lengthR L ν₀) ε₂
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) g →
    (∀ y, ∑ x, ‖twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
        (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ x y‖ ≤ M3.lengthR L ν₀ ^ 4 * heightLength (1 - s) η ^ 2) ∧
    (∀ x, ∑ y, ‖twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
        (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ x y‖ ≤ M3.lengthR L ν₀ ^ 4 * heightLength (1 - s) η ^ 2) ∧
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)ᴴ * cplx (walkMatrix c Λ))) := by
  obtain ⟨C, L₀, ε₂₀, -, hL₀, hε₂₀, h⟩ := hWard cstar hc0 hc1 a b ha hab hb
  refine ⟨L₀, ε₂₀, hL₀, hε₂₀, ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε2 hε2' n Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 E η hE hη0 hη1 g hbr hdata
  obtain ⟨h1, h2, -⟩ := h ν₀ hν0 hν1 L hL ε₂ hε2 hε2' n Λ hΛ c hc hdeg M hM H' hH s hs0 hs1 E η hE hη0 hη1 g hbr
  have hR : 1 ≤ M3.lengthR L ν₀ := one_le_lengthR (by linarith) hν0.le
  obtain ⟨-, hG⟩ := h1 (M3.lengthR L ν₀) hR hdata.2.2.1 hdata.2.2.2.1
  obtain ⟨-, -, hrow, hcol⟩ := hG _ (Set.mem_insert _ _)
  exact ⟨hcol, hrow, (h2 hdata _ (Set.mem_insert_of_mem _ rfl)).1⟩

end QD.M3Boxdrift
