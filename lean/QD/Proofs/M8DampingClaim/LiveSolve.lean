module

public import QD.Lib.PersistShared
public import QD.Lib.M8GoodSet.Set
public import QD.Proofs.M8DampingClaim.FarCoeff

/-!
# (13.21) (D): `‖𝓘‖ ≤ 2` at the live states

proof of Lemma 13.7 ("`‖τX⁺⁺S‖ ≤ μ + Cτ ≤ 1/2`"). At a state of the good set the bound `‖X⁺⁺ - K⁺⁺‖ ≤ μh²` of the
evolution is `dist_τ ≤ μ` (`distSame_le_of_evolutionCore`), so the bulk bound `norm_traceSolve_le_two_bulk` gives the field
`solve` of `FarCoeffData` at every time of the stopped interval (`norm_traceSolve_le_two_of_liveAt`).
-/

@[expose] public section

open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`‖𝓘‖ ≤ 2` at a live state** (the field `solve` of `FarCoeffData`). -/
theorem norm_traceSolve_le_two_of_liveAt {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {A E' η ℓin μ R : ℝ} (hA : A < 2) (hre : |E'| ≤ A) (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : 1024 / (4 - A ^ 2) ≤ ℓin) (hμ : μ ≤ 1 / 4) {n : ℕ}
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {u : ℝ}
    (hs : M8.startTime ℓin ≤ u) (hu1 : u ≤ 1) {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hlive : LiveAt c E' η n R μ Q u H H₀ g) :
    ‖traceSolve (walkMatrix c Λ) u (shiftedResolvent H (walkMatrix c Λ) u ⟨E', η⟩ g)‖ ≤ 2 :=
  norm_traceSolve_le_two_bulk (z := ⟨E', η⟩) hA hre hη hη1 hc hdeg hL hs hu1 hμ
    (distSame_le_of_evolutionCore (by linarith) hlive.2.1)

end QD.M8DampingClaim
