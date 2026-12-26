module

public import QD.Statements.M4.Orbitalbounds
public import QD.Defs.M3.Data
public import QD.Defs.M3.Columns

/-!
# Proposition 11.5, Step 1: the hypotheses of Proposition 7.1 at one time

proof of Proposition 11.5: "The distance bounds give (11.8) ... Proposition 8.8 gives
(8.7) in both orientations without the empirical hypothesis." At a time of the stopped interval the conditions of the stop
(basic bounds, conditions of the evolution, tests for the continuation) give the data bounds (7.2) (`dataBounds_of`) and,
through Proposition 8.8 for the base family, the fourth-power hypothesis (7.1) with `υ = R² h_d^{1/2} h⁻¹`
(`fourthPowerHyp_of_orbital`).
-/

@[expose] public section

open scoped Matrix

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The basic bounds and the conditions of the evolution give the data bounds of Proposition 7.1. -/
lemma dataBounds_of {S : Matrix Λ Λ ℝ} {s η : ℝ} {m : ℂ} {n : ℕ} {L R ε₂ : ℝ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hB : M4.BasicBounds n L R (heightLength (1 - s) η) G₀ G)
    (hE : M4.EvolutionCore S s η m n R ε₂ G g) : M3.DataBounds S s η m n L R ε₂ G g :=
  ⟨hB.1, hB.2.1, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1⟩

/-- **(8.7) gives (7.1)** (Proposition 8.8 for the base family of the continuation, `k = 0`). -/
theorem fourthPowerHyp_of_orbital (hob : QD.Orbitalbounds.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) :
    ∃ L₀ : ℝ, ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ J ^ ν₀ →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ sJ sF s : ℝ, 1 / 2 ≤ sJ → timeOf J ≤ sJ → sJ < sF → sF ≤ 1 → (η = 0 → sF < 1) → sJ ≤ s → s ≤ sF →
    ∀ (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) sJ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H (walkMatrix c Λ) s ⟨E, η⟩ g →
    IsRangeOne H → 1 ≤ qStar → 1 ≤ Cd → (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) →
    M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - s) η) (shiftedResolvent H₀ (walkMatrix c Λ) sJ ⟨E, η⟩ g₀)
      (shiftedResolvent H (walkMatrix c Λ) s ⟨E, η⟩ g) →
    M4.OffDiagonalBound (J ^ ν₀) H →
    M4.ContinuationTests 1 (walkMatrix c Λ) g₀ (shiftedResolvent H₀ (walkMatrix c Λ) sJ ⟨E, η⟩ g₀)
      (shiftedResolvent H (walkMatrix c Λ) s ⟨E, η⟩ g) n J η s sJ sF qStar Cd further →
    M3.FourthPowerHyp
      (M4.upsilonCont (J ^ ν₀) (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η)
        (heightLength (1 - timeOf J) η)) (heightLength (1 - s) η))
      (heightLength (1 - s) η) (shiftedResolvent H (walkMatrix c Λ) s ⟨E, η⟩ g) := by
  obtain ⟨L₀, -, hL⟩ := hob cstar hc0 hc1 a b ha hab hb (10 ^ 9) qStar Cd further.unzip.1
  refine ⟨L₀, fun ν₀ hν0 hν1 J hJ n Λ hΛ c hc hdeg M hM hMJ E η hE hη0 hη1 sJ sF s hsJ hJs hJF hF1 hF0 hs1 hs2
    H₀ H g₀ g hH₀ hH hb₀ hbr hr1 hq hCd hfur hbasic hoff htests => ?_⟩
  have hzip : further.unzip.1.zip further.unzip.2 = further := List.zip_unzip further
  have hlen : further.unzip.2.length = further.unzip.1.length := by simp
  have h := hL ν₀ hν0 hν1 J hJ n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 sJ sJ sF s hsJ le_rfl hJF hF1 hF0 hs1 hs2
    H₀ H g₀ g hH₀ hH hb₀ hbr true J further.unzip.2 0 hlen
    (fun _ => ⟨rfl, hJs, hMJ, rfl, hr1, hq, hCd, by rw [hzip]; exact hfur⟩) (fun h => absurd h (by decide))
    ⟨hbasic, fun _ => hoff⟩ (by simp only [ite_true, hzip]; exact htests)
  intro G' hG' x₀ ψ hψ
  have h1 := (h.1 none (Or.inl rfl) G' hG' x₀ ψ hψ 0 (by simp [multiIndexAbs])).2.1
  simpa [M3.lengthR] using h1

end QD.FContinuation
