module

public import QD.Lib.M8GoodSet.Set
public import QD.Lib.BranchRegularity.Closed

/-!
# Lemma 13.10, Step 1 setting: the closed condition `squareQ` of the good set

The hypotheses of `QD.M4DriftClaim.Stmt`, `QD.Ward.Stmt` (the basic bounds `M4.BasicBounds` against the initial resolvent) and of
`QD.M3Residual.Stmt`, `QD.M4DriftClaim.Stmt` (the fourth-power hypothesis `M3.FourthPowerHyp`) at the states of the stop
(proof of Lemma 13.10: "The hypotheses at order zero follow from (8.9), the fourth-power test and (8.7) at `k' = 0` with
displacement factor one, by the Ward identity") are put into the condition `Q` of `QD.Lib.M8GoodSet.goodSet`. The initial
resolvent is computed from the frozen matrix `A₀` of the state and a stability branch `g₀` at `s₀` with the bounds needed to pass
to limits (`QD.Lib.BranchRegularity.exists_branch_limit`). `qClosed_squareQ`: `squareQ` is closed (`QClosed`).

**Names.** `squareQ`, `qClosed_squareQ`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace QD.M8Square

open QD.Lib.M8GoodSet QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The condition `Q` of the good set of Step 1**: `A₀` is Hermitian and has a stability branch `g₀` at `s₀` whose resolvent
`G₀` has diagonal blocks `≤ R²` and `Im g₀ ≥ R⁻²`, the basic bounds `M4.BasicBounds n L Rb h G₀ G` hold, and the fourth-power
hypothesis `M3.FourthPowerHyp υ h G`, with `h = h(u)` and `G` the resolvent of the state. -/
def squareQ (c : Cond) (E' η L Rb R υ s₀ : ℝ) (n : ℕ) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
  fun u A A₀ g => A₀.IsHermitian ∧ ∃ g₀ : Λ → ℂ, M4.IsStabilityBranch A₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀ ∧
    (∀ x, matOpNorm (block (shiftedResolvent A₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀) x x) ≤ R ^ 2) ∧
    (∀ x, (R ^ 2)⁻¹ ≤ (g₀ x).im) ∧
    M4.BasicBounds n L Rb (heightLength (1 - u) η) (shiftedResolvent A₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀)
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) ∧
    M3.FourthPowerHyp υ (heightLength (1 - u) η) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)

/-- The fourth-power hypothesis passes to limits. -/
lemma fourthPowerHyp_of_tendsto {υ h : ℝ} {hk : ℕ → ℝ} {Gk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hh : Tendsto hk atTop (𝓝 h)) (hG : Tendsto Gk atTop (𝓝 G))
    (hF : ∀ k, M3.FourthPowerHyp υ (hk k) (Gk k)) : M3.FourthPowerHyp υ h G := by
  intro G' hG' x₀ ψ hψ
  obtain ⟨Gk', hGk', hmem⟩ : ∃ Gk' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Tendsto Gk' atTop (𝓝 G') ∧
      ∀ k, Gk' k ∈ ({Gk k, (Gk k)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hG' with h1 | h1
    · exact ⟨Gk, h1 ▸ hG, fun k => Or.inl rfl⟩
    · rw [Set.mem_singleton_iff] at h1
      exact ⟨fun k => (Gk k)ᴴ, h1 ▸ ((continuous_id.matrix_conjTranspose.tendsto G).comp hG), fun k => Or.inr rfl⟩
  refine le_of_tendsto_of_tendsto' ?_ (hh.const_mul υ) fun k => hF k (Gk' k) (hmem k) x₀ ψ hψ
  refine (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun x _ => ?_)
  exact (((continuous_columnWeight x₀ ψ x).tendsto G').comp hGk').pow 2

/-- **`squareQ` is closed.** -/
theorem qClosed_squareQ {cstar : ℝ} (hc0 : 0 < cstar) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E' η δ L Rb R υ s₀ : ℝ} (hR : 0 < R) (hη : 0 < η)
    (hE : E' ^ 2 ≤ 4) (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖)
    (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1) (n : ℕ) : QClosed c E' η (squareQ (Λ := Λ) (M := M) c E' η L Rb R υ s₀ n) := by
  intro uk Ak A₀k gk u A A₀ g hu _ hA₀ _ hG hu0 hu1 hQ
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hH : A₀.IsHermitian :=
    isClosed_isHermitian.mem_of_tendsto hA₀ (Eventually.of_forall fun k => (hQ k).1)
  choose g₀k hbr hblk him hbb hfour using fun k => (hQ k).2
  obtain ⟨g₀, hbr₀, him₀, φ, hφ, -, hG₀φ⟩ := exists_branch_limit (ε₂ := 0) (q := fun _ => s₀) hc' hdeg hM hR hη.le hE hδ
    hlam (by linarith) tendsto_const_nhds (fun _ => hs₀) (fun h => absurd h hη.ne') hA₀ hH hbr hblk him
    (fun h => absurd h hη.ne')
  have hpos : 0 < 1 - u + η := by linarith
  have hh : Tendsto (fun k => heightLength (1 - uk (φ k)) η) atTop (𝓝 (heightLength (1 - u) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp (hu.comp hφ.tendsto_atTop)
  have hGφ := hG.comp hφ.tendsto_atTop
  refine ⟨hH, g₀, hbr₀, fun x => ?_, him₀, basicBounds_of_tendsto hh hG₀φ hGφ fun k => hbb (φ k),
    fourthPowerHyp_of_tendsto hh hGφ fun k => hfour (φ k)⟩
  exact le_of_tendsto' ((continuous_matOpNorm.comp (continuous_block x x)).tendsto _ |>.comp hG₀φ)
    fun k => hblk (φ k) x

end QD.M8Square
