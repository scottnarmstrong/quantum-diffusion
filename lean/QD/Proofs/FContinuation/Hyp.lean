module

public import QD.Proofs.FContinuation.Ok

/-!
# Proposition 11.5: the hypotheses on the event give the condition of the stop

Source: ("`σ ≤ s_ex` ... a common stop up to which the distances ... are at most `ε₂`"). On the
event `B`, at a time `t` up to `σ`, the statement gives the conditions of Definition 8.10 and the distance bounds for its trace
fields
`gP`, which are on the branch of Proposition 5.1; the branch is unique, so they are the selected trace fields, and the
conditions read on the selected trace fields hold (`okFC_of_hyp`). The tests of the statement (final time `s_fin`) are those
read with the final time `s_b` where the doubling intervals of the boxes agree.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The hypotheses at a time give the condition of the stop.** `g z`, `g₀ z` are trace fields on the branch at `t` and at
`s_J`, with the conditions of the statement at `t` (tests read with `s_fin`) and the branch and evolution at `s_J`. -/
theorem okFC_of_hyp (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J R ε₂ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sb sF : ℝ} {qStar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {t : ℝ} (hsJ : 0 ≤ sJ) (hsJ1 : sJ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hH₀ : H₀.IsHermitian) {g g₀ : ℂ → Λ → ℂ}
    (hdbl : M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sF) η) (heightLength (1 - t) η) =
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - t) η))
    (h₀ : ∀ z ∈ U, M4.IsStabilityBranch H₀ (walkMatrix c Λ) sJ z (g₀ z) ∧
      M4.EvolutionCore (walkMatrix c Λ) sJ η (mscF z) n R ε₂ (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z)) (g₀ z))
    (h : ∀ z ∈ U,
      M4.IsStabilityBranch H (walkMatrix c Λ) t z (g z) ∧
      M4.BasicBounds n J R (heightLength (1 - t) η) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
        (shiftedResolvent H (walkMatrix c Λ) t z (g z)) ∧ M4.OffDiagonalBound R H ∧
      M4.EvolutionCore (walkMatrix c Λ) t η (mscF z) n R ε₂ (shiftedResolvent H (walkMatrix c Λ) t z (g z)) (g z) ∧
      M4.ContinuationTests 1 (walkMatrix c Λ) (g₀ z) (shiftedResolvent H₀ (walkMatrix c Λ) sJ z (g₀ z))
        (shiftedResolvent H (walkMatrix c Λ) t z (g z)) n J η t sJ sF qStar Cd further ∧
      (∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z₂) (mscF z) (mscLowF z₂) (g z) (fun x => conj (g z₂ x))
            (twoRes (shiftedResolvent H (walkMatrix c Λ) t z (g z))
              (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        distSame (1 - t) η (twoRes (shiftedResolvent H (walkMatrix c Λ) t z (g z))
            (shiftedResolvent H (walkMatrix c Λ) t z₂ (g z₂))) (walkKernel (walkMatrix c Λ) t (mscF z) (mscF z₂)) ≤ ε₂) ∧
      (η = 0 →
        relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t z.re (g z))
            (twoRes (shiftedResolvent H (walkMatrix c Λ) t z (g z)) (shiftedResolvent H (walkMatrix c Λ) t z (g z))ᴴ) ≤
          ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(g z x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)) :
    okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further t H H₀ := by
  have hsel : ∀ z ∈ U, selF c t z H = g z := fun z hz =>
    branchSel_eq hstab hc0 hc1 hbox hc hdeg hM hH ht0 ht1 (h z hz).1
  have hsel₀ : ∀ z ∈ U, selF c sJ z H₀ = g₀ z := fun z hz =>
    branchSel_eq hstab hc0 hc1 hbox hc hdeg hM hH₀ hsJ hsJ1 (h₀ z hz).1
  refine ⟨hH, hH₀, fun z hz => ⟨?_, fun z₂ hz₂ => ?_⟩⟩
  · obtain ⟨hb, hB, hO, hE, hT, -, hR⟩ := h z hz
    unfold okZ selR
    rw [hsel z hz, hsel₀ z hz]
    refine ⟨⟨_, (h₀ z hz).1⟩, (h₀ z hz).2, ⟨_, hb⟩, hB, hO, hE, ?_, hR⟩
    unfold M4.ContinuationTests at hT ⊢
    rwa [← hdbl]
  · unfold okPair selR
    rw [hsel z hz, hsel z₂ hz₂]
    exact (h z hz).2.2.2.2.2.1 z₂ hz₂

end QD.FContinuation
