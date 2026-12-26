module

public import QD.Statements.M13.RowsWalkClaim
public import QD.Statements.M1.M1Walk

/-!
# Claim `RowsWalkClaim` ((18.4), §18.1): the proof

(5.11) of Lemma 5.5 on the cube (a box of aspect ratio `1`), with `C₀ = 1` (`h ≤ n`). The statement reads
`K_s(z₂, z₁)`, so the two parameters and signs of Lemma 5.5 are given in the swapped order.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.RowsWalkClaim

/-- **Claim `RowsWalkClaim`** from Lemma 5.5. -/
theorem proof : QD.M1Walk.Stmt → QD.RowsWalkClaim.Stmt := by
  intro walk cstar hc0 hc1 a b ha hab hb
  obtain ⟨C, c, hC, hc, Cm, hwalk⟩ := walk cstar hc0 hc1 a b ha hab hb 1 le_rfl 1 one_pos
  refine ⟨C, c, hC, hc, fun n Λ hΛ cf hcf hdeg s η hs0 hs1 hη0 hη1 hsum hhn z₁ z₂ hz₁ hz₂ him₁ him₂ up₁ up₂ => ?_⟩
  obtain ⟨o, hcube⟩ := hΛ
  have hn : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hsum _).trans_le hhn
    exact_mod_cast h0
  have hside : ∀ i, boxSide (fun i => o i + 1) (fun i => o i + n) i = n := fun i => by
    simp only [boxSide]
    ring
  have hle : (fun i => o i + 1) ≤ fun i => o i + (n : ℤ) := fun i => by
    change o i + 1 ≤ o i + (n : ℤ)
    omega
  obtain ⟨-, -, -, -, hK⟩ := hwalk Λ _ _ n hle hcube (fun i => (hside i).le)
    (fun i => by rw [hside i, one_mul, Int.cast_natCast]) cf hcf hdeg
  have hm : ∀ (up : Bool) (z : ℂ), z.im = η → M13.signedMsc up z =
      if 0 < η then scStieltjes ⟨z.re, if up then η else -η⟩
      else if up then mscBoundary z.re else conj (mscBoundary z.re) := by
    intro up z hz
    subst hz
    cases up
    · exact rfl
    · exact rfl
  obtain ⟨hunit, hker, -⟩ := hK z₂.re z₁.re η hz₂ hz₁ hη0 hη1 up₂ up₁ s hs0 hs1 hsum (by rwa [one_mul])
  rw [← hm up₂ z₂ him₂, ← hm up₁ z₁ him₁] at hunit hker
  exact ⟨hunit, hker⟩

end QD.RowsWalkClaim
