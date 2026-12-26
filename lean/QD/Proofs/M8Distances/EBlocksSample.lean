module

public import QD.Proofs.M8Distances.ESplit
public import QD.Proofs.M8Distances.RightBlock

/-!
# Lemma 13.8, the strict-bounds step, blocks at one sample

`blocksLt_of_sample`: at a sample outside the events of Step 3 (`CSample`), at a reached right side `t⁺` with the earlier sides
good, the blocks of `G_{t⁺}(z_j) - G_{s₀}(z_j)` are `< ℓ_in^{-0.02}` once the jumps at the correction times `≤ t` are `≤ ε <
ℓ_in^{-0.02}/(2K_corr)` (`hJ`). This is `block_right_lt`: `h₀` from `comparisonPathLeft_startTime` and the uniqueness of the upper
solution (`g₀ j` is the initial one), the upper solutions from the stopping clauses of the reached sides, and the interval bound
from `CSample` at the horizon `c'` (a correction time, so a mesh horizon), with `RL t'` and `EarlierGood t'` restricted from `t`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The strict block bounds at `t⁺` for one sample.** -/
theorem blocksLt_of_sample (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin K ε : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar Cm : ℕ}
    {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hz : ∀ j, 0 < (M8.param E ℓ j).im) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hHc : Continuous Hh)
    (hHh : ∀ u, (Hh u).IsHermitian) (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Yt s).IsHermitian)
    (hs0 : 0 ≤ M8.startTime ℓin) (hF1 : M8.finTime ℓ ≤ 1) (hεδ : ε < ℓin ^ (-0.02 : ℝ) / (2 * kCorr ℓ ℓin))
    (hCS : CSample (walkMatrix c Λ) 𝒬 E ℓ ℓin K Cm
      (M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀)
      (M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀) Hh Yt
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)))
    {t : ℝ} (ht0 : M8.startTime ℓin ≤ t) (htF : t ≤ M8.finTime ℓ)
    (hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t)
    (hEG : EarlierGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
      (M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀)
      (M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀) Hh Yt
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) t)
    (hJ : ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ s, M8.IsCorrectionTime ℓ ℓin s → s ≤ t →
      ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl →
      ∀ gr, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gr -
          shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt s) (walkMatrix c Λ) s (M8.param E ℓ j) gl) x y) ≤ ε) :
    BlocksLt (walkMatrix c Λ) E ℓ ℓin
      (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      (M8.comparisonPath ℓ ℓin Hh Yt t) t := by
  intro j hj g hg x y
  have hs1 : M8.startTime ℓin ≤ 1 := ht0.trans (htF.trans hF1)
  refine block_right_lt hM hc hdeg (hz j) hL hLℓ hHc hHh hY hs0 ht0 htF hF1 (Real.rpow_nonneg (by linarith) _) hεδ
    (fun g' hg' => ?_) (fun u hu0 hut => ?_) (fun u hu0 hut => ?_) (hJ j hj) ?_ hg x y
  · rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL hLℓ] at hg' ⊢
    rw [QD.Lib.UpperUniqueHermitian.upperSolution_unique hM (hHh _) hc hdeg hs0 hs1 hg' (hRR.1.2.1 j hj)]
  · rcases hut.lt_or_eq with h | h
    · obtain ⟨g', hg', -⟩ := (hRR.1.2.2 u hu0 h).1 j hj
      exact ⟨g', hg'⟩
    · subst h
      obtain ⟨g', hg', -⟩ := hRR.2 j hj
      exact ⟨g', hg'⟩
  · obtain ⟨g', hg', -⟩ := (hRR.1.2.2 u hu0 hut).2 j hj
    exact ⟨g', hg'⟩
  · intro c' c'' hcc t' ht1 ht2 ht' g' hg' g'' hg'' x' y'
    have hmem : c' ∈ meshHorizons ℓ ℓin Cm := Or.inr hcc.1
    exact (hCS c' c'' hcc j hj c' hmem le_rfl t' ht1 ht2 (QD.Lib.M8DistShared.isReachedLeft_anti ht' hRR.1)
      (fun u hu0 hut => hEG u hu0 (hut.trans_le ht')) g' hg' g'' hg'').1 x' y'

end QD.M8Distances
