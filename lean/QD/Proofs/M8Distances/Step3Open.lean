module

public import QD.Proofs.M8Distances.Step3Sample

/-!
# Lemma 13.8, Step 3, Step 3: the event of `CIntervalBound` lives on `t ∈ (c', c'')`

`event_subset_open`: at `t = c'` the conclusion `IntervalConcl` holds (`intervalConcl_self`, one upper solution at `c'` by
`branch_unique`), so the event of `CIntervalBound` (whatever the clause `Good` at the earlier sides) lies in the set of samples
with a reached left side `t ∈ (c', c'')` failing `IntervalConcl`: the left side of `event_le_of_tails` with `s_a = c'`,
`s_b = c''`.
-/

@[expose] public section

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The event lives on `t ∈ (c', c'')`**. See the module docstring. -/
lemma event_subset_open {Ω : Type} (RL Good : Ω → ℝ → Prop) (Hc : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {ℓin Kc : ℝ} {z : ℂ} {c' c'' s' : ℝ} (hℓ : 0 ≤ ℓin) (hK : 0 ≤ Kc)
    (hu : ∀ ω g₁ g₂, IsUpperSolution (Hc ω c') S c' z g₁ → IsUpperSolution (Hc ω c') S c' z g₂ → g₁ = g₂) :
    {ω | ∃ t : ℝ, c' ≤ t ∧ t < c'' ∧ RL ω t ∧ Good ω t ∧
        ¬ IntervalConcl S 𝒬 ℓin Kc z c' t s' (Hc ω c') (Hc ω t)} ⊆
      {ω | ∃ t : ℝ, c' < t ∧ t < c'' ∧ RL ω t ∧ ¬ IntervalConcl S 𝒬 ℓin Kc z c' t s' (Hc ω c') (Hc ω t)} := by
  rintro ω ⟨t, h1, h2, hR, -, hn⟩
  rcases h1.lt_or_eq with h | rfl
  · exact ⟨t, h, h2, hR, hn⟩
  · exact absurd (intervalConcl_self hℓ hK (hu ω)) hn

end QD.M8Distances
