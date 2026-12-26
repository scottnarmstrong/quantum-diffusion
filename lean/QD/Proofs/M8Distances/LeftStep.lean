module

public import QD.Proofs.M8Distances.LeftGood

/-!
# Lemma 13.8, the assembly: the left side in the first-failure step (§13.2)

In the step `hstep` of `all_sides_good`, the left side `t⁻` of a reached time is good once every reached side of `[s₀, t)` is: at
`t = s₀` by Step 0 (`good_startLeft`), at `t > s₀` by the left-limit step (`good_leftSide`), whose hypothesis comes from the earlier left sides
(reached, since reaching `t⁻` reaches every earlier time, `QD.Lib.M8DistShared.isReachedLeft_anti`; their upper solutions exist by the stopping clauses).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The left side.** If `t⁻` is reached (`s₀ ≤ t < 1`) and every reached left side of `[s₀, t)` satisfies the bounds at every
`j ≤ j_fin` and upper solution, then so does `t⁻`. -/
theorem good_left_step (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin K : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hz : ∀ j, 0 < (M8.param E ℓ j).im) (hre : ∀ j, |(M8.param E ℓ j).re| < 2) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin) (hK : μ₀ ≤ K)
    {t : ℝ} (hst : M8.startTime ℓin ≤ t) (ht1 : t < 1)
    (hRL : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t)
    (hbefore : ∀ u, M8.startTime ℓin ≤ u → u < t →
      M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ u →
      ∀ j ≤ M8.jFin ℓ ℓin, ∀ g : Λ → ℂ,
        IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u (M8.param E ℓ j) g →
        Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
          (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) u j g) :
    ∀ j ≤ M8.jFin ℓ ℓin, ∀ g : Λ → ℂ,
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) g →
      Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
        (shiftedResolvent (Hhat (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
        (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) t j g := by
  intro j hj g hg
  rcases hst.lt_or_eq with hlt | heq
  · refine good_leftSide hM hc hdeg (hz j) (hre j) hL hHc hHh hY (hs0.trans hst) ht1 ?_ hg
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hlt), self_mem_nhdsWithin] with u hu0 hut
    have hut' : u < t := hut
    obtain ⟨g', hg', -⟩ := (hRL.2.2 u hu0.le hut').1 j hj
    exact ⟨g', hg', hbefore u hu0.le hut' (QD.Lib.M8DistShared.isReachedLeft_anti hut'.le hRL) j hj g' hg'⟩
  · subst heq
    exact good_startLeft hM hc hdeg hL hLℓ (hHh _) hs0 ht1.le hRL.1 hK hj hg (hRL.2.1 j hj)

end QD.M8Distances
