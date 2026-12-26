module

public import QD.Proofs.Persist.FourthGood
public import QD.Proofs.Persist.ColumnGood
public import QD.Proofs.Persist.BlockGood
public import QD.Proofs.Persist.SchattenGood

/-!
# Persistence: the orbital tests as the four parts

Proposition 8.11, Definition 8.5 and. The tests at one time
(`QD.M4.OrbitalTestsAt`) are the conjunction of the fourth-power part `QD.Persist.FourthAll`, and, for every tested pair
`(γ, k)`, the column part `QD.Persist.ColumnK`, the block part `QD.Persist.BlockK` and the Schatten part `QD.Persist.SchattenK`
on every box (`orbitalTestsAt_iff`). The tested pairs of the two systems are those of the families `F` with the denominators
`QD.Persist.famGamma` (`mem_continuationTested`, `mem_jumpTested`).
-/

public section

open scoped Matrix

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The tests are the four parts.** -/
lemma orbitalTestsAt_iff {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {h b f : ℝ} {w : ℝ → ℝ} {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))} :
    M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦 ↔
      FourthAll θ w G₀ G ∧ (∀ p ∈ 𝒯, ColumnK θ h S g₀ p.1 p.2 G₀ G) ∧ (∀ p ∈ 𝒯, BlockK θ b p.1 p.2 G) ∧
        ∀ p ∈ 𝒯, ∀ Λ' ∈ 𝒦, SchattenK θ f h qpol S g₀ p.1 p.2 G Λ' := by
  constructor
  · intro hT
    refine ⟨fun G' hG' x₀ ψ hψ => ((hT G' hG').1 x₀ ψ hψ).1,
      fun p hp G' hG' x₀ ψ hψ => ((hT G' hG').1 x₀ ψ hψ).2 p hp,
      fun p hp G' hG' => ((hT G' hG').2 p hp).1, fun p hp Λ' hΛ' G' hG' => ((hT G' hG').2 p hp).2 Λ' hΛ'⟩
  · rintro ⟨h1, h2, h3, h4⟩ G' hG'
    exact ⟨fun x₀ ψ hψ => ⟨h1 G' hG' x₀ ψ hψ, fun p hp => h2 p hp G' hG' x₀ ψ hψ⟩,
      fun p hp => ⟨h3 p hp G' hG', fun Λ' hΛ' => h4 p hp Λ' hΛ' G' hG'⟩⟩

/-- The thresholds of the fourth-power test of the continuation are `fourthThr true`. -/
lemma fourthThr_true (L hd h : ℝ) : fourthThr true L hd h = fun U => M4.wCont hd U := by
  funext U
  simp [fourthThr]

/-- The thresholds of the fourth-power test with jumps are `fourthThr false`. -/
lemma fourthThr_false (L hd h : ℝ) : fourthThr false L hd h = fun _ => M4.wJump L h := by
  funext U
  simp [fourthThr]

/-- **The tested pairs of the continuation** are those of the base family (`F = none`) and the further families. -/
lemma mem_continuationTested {L J Cd η : ℝ} {qstar : ℕ} {further : List (ℕ × ℝ)} {t : ℝ}
    {p : (ℕ → ℝ) × (Fin 3 → ℕ)} :
    p ∈ M4.continuationTested J (heightLength (1 - t) η) (heightLength (1 - timeOf J) η) qstar Cd further ↔
      ∃ F : Option (ℕ × ℝ), (F = none ∨ ∃ F' ∈ further, F = some F') ∧
        p.1 = famGamma true L J Cd η qstar F t ∧ multiIndexAbs p.2 = famOrd qstar F := by
  unfold M4.continuationTested
  constructor
  · rintro (⟨h1, h2⟩ | ⟨F', hF', h1, h2⟩)
    · exact ⟨none, Or.inl rfl, by simpa [famGamma] using h1, h2⟩
    · exact ⟨some F', Or.inr ⟨F', hF', rfl⟩, by simpa [famGamma] using h1, h2⟩
  · rintro ⟨F, hF | ⟨F', hF', rfl⟩, h1, h2⟩
    · subst hF
      exact Or.inl ⟨by simpa [famGamma] using h1, h2⟩
    · exact Or.inr ⟨F', hF', by simpa [famGamma] using h1, h2⟩

/-- **The tested pairs with jumps** are those of the one family. -/
lemma mem_jumpTested {L J Cd η : ℝ} {qstar qm : ℕ} {t : ℝ} {p : (ℕ → ℝ) × (Fin 3 → ℕ)} :
    p ∈ M4.jumpTested L (heightLength (1 - t) 0) qstar qm ↔
      p.1 = famGamma false L J Cd η qstar none t ∧ qstar ≤ multiIndexAbs p.2 ∧ multiIndexAbs p.2 ≤ qm := by
  unfold M4.jumpTested
  simp [famGamma]

end QD.Persist
