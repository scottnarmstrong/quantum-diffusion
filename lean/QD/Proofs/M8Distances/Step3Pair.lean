module

public import QD.Proofs.M8Distances.Step3Large
public import QD.Proofs.M8Distances.Step3Data

/-!
# Lemma 13.8, Step 3 (Step 3): the per-time hypothesis of Proposition 7.1 at one parameter

Step 3 (proof of Lemma 13.8) applies Proposition 7.1 at one parameter `ζ = z_j = E' + iη_j` (`η_j > 0`), to the repeated pair
(`up₁ = up₂ = true`) and to the conjugate pair (`up₁ = true`, `up₂ = false`), "for the conjugate pair the difference of the
parameters divided by `2i` is `η_j`". With `ζ₁ = ζ₂ = ζ` and the fourth-power parameter `υ = υ_* = ℓ_in^{-0.04}`, the clause of
`QD.Increments.Stmt` at a live time is exactly what `QD.M8Distances.paramClauses_of_stop` gives there (`liveClause_of_param`).
`realPair` is vacuous since `η > 0`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The live clause of Proposition 7.1** at one time, for the pair `(ζ, ζ)` with `up₁ = true`, from the conclusions of
`paramClauses_of_stop` at `ζ = ⟨E, η⟩`, `η > 0`. The trace field read at `ζ` is `gf ζ = g`; the fourth-power parameter is
`υ = υ_* = L^{-0.04}`. The statement is the clause of `QD.Increments.Stmt` with its `let`s unfolded. -/
theorem liveClause_of_param {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E η t ε₂ L R : ℝ} {n : ℕ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {gf : ℂ → Λ → ℂ} (hη : 0 < η) (hL : 0 < L)
    (hgf : gf ⟨E, η⟩ = g) {up₁ up₂ : Bool} (hup₁ : up₁ = true)
    (hP : M4.IsStabilityBranch H S t ⟨E, η⟩ g ∧
      M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) (heightLength (1 - t) η) (shiftedResolvent H S t ⟨E, η⟩ g) ∧
      M3.DataBounds S t η (scStieltjes ⟨E, η⟩) n L R ε₂ (shiftedResolvent H S t ⟨E, η⟩ g) g ∧
      distFromWalk S 𝒬 t ⟨E, η⟩ (conj ⟨E, η⟩) (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩)) g (fun x => conj (g x))
        (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      distSame (1 - t) η (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g))
        (walkKernel S t (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩)) ≤ ε₂) :
    let ζ₁ : ℂ := ⟨E, η⟩
    let ζ₂ : ℂ := ⟨E, η⟩
    let mζ : ℂ → ℂ := fun ζ => if 0 < η then scStieltjes ζ else mscBoundary ζ.re
    let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ζ => shiftedResolvent H S t ζ (gf ζ)
    let G₁ := if up₁ then Gf ζ₁ else (Gf ζ₁)ᴴ
    let G₂ := if up₂ then Gf ζ₂ else (Gf ζ₂)ᴴ
    let z₁ : ℂ := if up₁ then ζ₁ else starRingEnd ℂ ζ₁
    let z₂ : ℂ := if up₂ then ζ₂ else starRingEnd ℂ ζ₂
    let m₁ : ℂ := if up₁ then mζ ζ₁ else starRingEnd ℂ (mζ ζ₁)
    let m₂ : ℂ := if up₂ then mζ ζ₂ else starRingEnd ℂ (mζ ζ₂)
    let g₁ : Λ → ℂ := fun x => if up₁ then gf ζ₁ x else starRingEnd ℂ (gf ζ₁ x)
    let g₂ : Λ → ℂ := fun x => if up₂ then gf ζ₂ x else starRingEnd ℂ (gf ζ₂ x)
    let X := twoRes G₁ G₂
    (0 < L ^ (-(4 / 100 : ℝ)) ∧ L ^ (-(4 / 100 : ℝ)) ≤ L ^ (-(4 / 100 : ℝ))) ∧
      (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), M4.IsStabilityBranch H S t ζ (gf ζ) ∧
        M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) (heightLength (1 - t) η) (Gf ζ) ∧
        M3.DataBounds S t η (mζ ζ) n L R ε₂ (Gf ζ) (gf ζ) ∧
        distFromWalk S 𝒬 t ζ (starRingEnd ℂ ζ) (mζ ζ) (starRingEnd ℂ (mζ ζ)) (gf ζ)
          (fun x => starRingEnd ℂ (gf ζ x)) (twoRes (Gf ζ) (Gf ζ)ᴴ) ≤ ENNReal.ofReal ε₂) ∧
      (up₁ = up₂ → distSame (1 - t) η X (walkKernel S t m₁ m₂) ≤ ε₂) ∧
      (up₁ ≠ up₂ → distFromWalk S 𝒬 t z₁ z₂ m₁ m₂ g₁ g₂ X ≤ ENNReal.ofReal ε₂) := by
  intro ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ g₁ g₂ X
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  have hm : mζ ⟨E, η⟩ = scStieltjes ⟨E, η⟩ := ite_eq_left hη
  have hG : Gf ⟨E, η⟩ = shiftedResolvent H S t ⟨E, η⟩ g := by simp only [Gf, hgf]
  subst hup₁
  refine ⟨⟨Real.rpow_pos_of_pos hL _, le_rfl⟩, fun ζ hζ => ?_, fun h => ?_, fun h => ?_⟩
  · have e : ζ = ⟨E, η⟩ := by rcases hζ with h | h <;> exact h
    subst e
    rw [hm, hG, hgf]
    exact ⟨h1, h2, h3, h4⟩
  · subst h
    simp only [X, G₁, G₂, m₁, m₂, ζ₁, ζ₂, ite_true, hG, hm]
    exact h5
  · have hu : up₂ = false := by cases up₂ <;> simp_all
    subst hu
    simp only [X, G₁, G₂, z₁, z₂, m₁, m₂, g₁, g₂, ζ₁, ζ₂, ite_true, Bool.false_eq_true, ite_false, hG, hm, hgf]
    exact h4

end QD.M8Distances
