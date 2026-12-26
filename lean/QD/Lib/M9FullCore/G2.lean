module

public import QD.Lib.M9FullCore.Boxes

/-!
# Lemma 14.20: (G2) on the cube from (G2) on subcubes

"Divide each product box in (G2) exactly into products of intervals with lengths in
`[ℓ_J, 2ℓ_J]`. Each product lies in the region of agreement of a single subcube. Adding the corresponding powers of the empirical
norms with weights equal to the volume fractions keeps the coefficient of `𝖺_{j-1}` in (14.33) equal to one." On each
small box the cube's trace and diagonal blocks are within `ξ` of a subcube's, whose root mean square and excesses are at most
`a₀`; the norms are `1`-Lipschitz (`QD.Lib.ExcessLipschitz`), and a mean norm over the box is at most the largest over the parts.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ₁ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The functions agreeing with `f₁` on `Q` and with `f₂` elsewhere. -/
noncomputable def glue {Λ₂ : Finset (Fin 3 → ℤ)} {α : Type*} (h : Λ₂ ⊆ Λ₁) (Q : Finset (Fin 3 → ℤ)) (f₁ : Λ₁ → α)
    (f₂ : Λ₂ → α) : Λ₂ → α :=
  fun x => if x.1 ∈ Q then f₁ ⟨x.1, h x.2⟩ else f₂ x

/-- **(G2) on a box of the cube** from (G2) on small boxes in subcubes and the closeness of the traces and blocks there. -/
theorem g2_of_local {Q : Finset (Fin 3 → ℤ)} {ℓ : ℕ} (hℓ : 0 < ℓ) (hbox : IsBoxWithSidesAtLeast (ℓ : ℝ) Q) (m : ℂ)
    {Cemp a₀ ξ : ℝ} (ha₀ : 0 ≤ a₀) (hξ : 0 ≤ ξ) (g₁ : Λ₁ → ℂ) (G₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ)
    (hloc : ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → box lo hi ⊆ Q → (∀ i, (ℓ : ℤ) ≤ boxSide lo hi i ∧ boxSide lo hi i ≤ 2 * ℓ) →
      ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (g₂ : Λ₂ → ℂ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
        box lo hi ⊆ Λ₂ ∧ rmsDeviation (box lo hi) g₂ m ≤ a₀ ∧ ExcessesAtMost Cemp a₀ (box lo hi) G₂ g₂ ∧
        ∀ x : Λ₂, x.1 ∈ box lo hi → ‖g₁ ⟨x.1, h x.2⟩ - g₂ x‖ ≤ ξ ∧
          |matOpNorm (block G₁ ⟨x.1, h x.2⟩ ⟨x.1, h x.2⟩) - matOpNorm (block G₂ x x)| ≤ ξ ∧
          |((g₁ ⟨x.1, h x.2⟩).im)⁻¹ - ((g₂ x).im)⁻¹| ≤ ξ) :
    rmsDeviation Q g₁ m ≤ a₀ + ξ ∧ ExcessesAtMost Cemp (a₀ + ξ) Q G₁ g₁ := by
  obtain ⟨lo, hi, -, rfl, hside⟩ := hbox
  have hside' : ∀ i, (ℓ : ℤ) ≤ boxSide lo hi i := fun i => by exact_mod_cast hside i
  obtain ⟨Pt, hPt⟩ := exists_small_boxes hℓ hside'
  have ha : 0 ≤ a₀ + ξ := add_nonneg ha₀ hξ
  have key : ∀ Q' ∈ Pt.parts, rmsDeviation Q' g₁ m ≤ a₀ + ξ ∧
      excessNorm Q' Cemp (fun x => matOpNorm (block G₁ x x)) ≤ a₀ + ξ ∧
      excessNorm Q' Cemp (fun x => ((g₁ x).im)⁻¹) ≤ a₀ + ξ := by
    intro Q' hQ'
    obtain ⟨lo', hi', hle, rfl, hs⟩ := hPt Q' hQ'
    obtain ⟨Λ₂, h, g₂, G₂, hsub, hrms, ⟨hex1, hex2⟩, hclose⟩ := hloc lo' hi' hle (Pt.le hQ') hs
    set Q' := box lo' hi'
    refine ⟨?_, ?_, ?_⟩
    · rw [rmsDeviation_restrict h hsub g₁ (glue h Q' g₁ g₂) m fun x hx => by simp [glue, hx]]
      have := QD.Lib.ExcessLipschitz.abs_rmsDeviation_sub_le (g := g₂) (g' := glue h Q' g₁ g₂) Q' m hξ fun x => by
        by_cases hx : x.1 ∈ Q'
        · simpa [glue, hx] using (hclose x hx).1
        · simp [glue, hx, hξ]
      linarith [(abs_le.1 this).2]
    · rw [excessNorm_restrict h hsub Cemp (fun x => matOpNorm (block G₁ x x))
        (glue h Q' (fun x => matOpNorm (block G₁ x x)) fun x => matOpNorm (block G₂ x x)) fun x hx => by
          simp [glue, hx]]
      have := QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le (f := fun x => matOpNorm (block G₂ x x))
        (f' := glue h Q' (fun x => matOpNorm (block G₁ x x)) fun x => matOpNorm (block G₂ x x)) Q' Cemp hξ fun x => by
          by_cases hx : x.1 ∈ Q'
          · simpa [glue, hx] using (hclose x hx).2.1
          · simp [glue, hx, hξ]
      linarith [(abs_le.1 this).2]
    · rw [excessNorm_restrict h hsub Cemp (fun x => ((g₁ x).im)⁻¹)
        (glue h Q' (fun x => ((g₁ x).im)⁻¹) fun x => ((g₂ x).im)⁻¹) fun x hx => by simp [glue, hx]]
      have := QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le (f := fun x => ((g₂ x).im)⁻¹)
        (f' := glue h Q' (fun x => ((g₁ x).im)⁻¹) fun x => ((g₂ x).im)⁻¹) Q' Cemp hξ fun x => by
          by_cases hx : x.1 ∈ Q'
          · simpa [glue, hx] using (hclose x hx).2.2
          · simp [glue, hx, hξ]
      linarith [(abs_le.1 this).2]
  exact ⟨rmsDeviation_le_of_parts Pt g₁ m ha fun Q' hQ' => (key Q' hQ').1,
    excessNorm_le_of_parts Pt Cemp _ ha fun Q' hQ' => (key Q' hQ').2.1,
    excessNorm_le_of_parts Pt Cemp _ ha fun Q' hQ' => (key Q' hQ').2.2⟩

end QD.Lib.M9FullCore
