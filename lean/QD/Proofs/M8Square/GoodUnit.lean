module

public import QD.Lib.M8GoodSet.Clauses
public import QD.Lib.BulkHalf
public import QD.Lib.MomentKernel

/-!
# Lemma 13.10, Step 1 setting: `1 - τX⁺⁺S` is invertible on the good set

  applies Itô's formula to `b + C_f Q_f` on each stretch up to the stop; the Itô setting
`QD.Lib.M8Stretch.ItoSetup` of the stop on the closed good set `QD.Lib.M8GoodSet.goodSet` (`itoSetup_of_goodSet`) asks for
`IsUnit (1 - τX⁺⁺S)` at the states of the good set. On the bulk (`|Re z| ≤ A < 2`, `0 < Im z ≤ 1`, `ℓ_in ≥ 1024/(4 - A²)`,
`t ≥ s₀`) and for `ε₂ ≤ 1/4` it follows from the bound `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²` of the evolution (`‖τX⁺⁺S‖ ≤ 1/2`, proof of Lemma
13.7).

**Names.** `isUnit_of_evolutionCore`, `isUnit_of_goodSet`.
-/

@[expose] public section

open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace QD.M8Square

open QD.Lib.M8GoodSet QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `IsUnit (1 - τX⁺⁺S)` from the bound `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²` of the evolution, on the bulk. -/
theorem isUnit_of_evolutionCore {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {A' E' η ℓin ε₂ R u : ℝ}
    {n : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1) (hL : 1024 / (4 - A' ^ 2) ≤ ℓin)
    (hε : ε₂ ≤ 1 / 4) (hs : M8.startTime ℓin ≤ u) (hu1 : u ≤ 1) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hev : M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n R ε₂ G g) :
    IsUnit (1 - ((1 - u : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) := by
  have hhalf := QD.Lib.BulkHalf.tau_twoRes_le_half (QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) hc hdeg)
    (by linarith : (0 : ℝ) ≤ 1 - u) hη.le (distSame_le_of_evolutionCore (by linarith) hev)
    (QD.Lib.BulkHalf.tau_walkKernel_le (z := ⟨E', η⟩) hA hre hη hη1 hc hdeg hL hs hu1) hε
  have hunit := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := (1 : ℂ)) hhalf (by norm_num)).1
  rwa [one_smul] at hunit

/-- **`IsUnit (1 - τX⁺⁺S)` at every state of the good set** (the hypothesis `hunit` of `itoSetup_of_goodSet`), on the bulk. -/
theorem isUnit_of_goodSet (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {A' E' η ℓin ε₂ R : ℝ} {n : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : 1024 / (4 - A' ^ 2) ≤ ℓin) (hε : ε₂ ≤ 1 / 4) {sa sb : ℝ≥0} (hs : M8.startTime ℓin ≤ sa) (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} :
    ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q →
      IsUnit (1 - ((1 - u : ℝ) : ℂ) • (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) * cplx (walkMatrix c Λ))) := fun u A A₀ hp => by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, hev, -⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp
  exact isUnit_of_evolutionCore hc' hdeg hA hre hη hη1 hL hε (hs.trans hp.1.1) (hp.1.2.trans hb1) hev

end QD.M8Square
