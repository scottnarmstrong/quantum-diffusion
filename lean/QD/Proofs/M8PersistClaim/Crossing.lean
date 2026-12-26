module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The first-crossing argument (§13.5)

"By continuity on each open interval these improvements preclude a first crossing, and the estimates include both sides of a
correction." Here is the order-theoretic core. Suppose every reached left side is unstopped, every reached right side is
unstopped, and both sides being unstopped on `[s₀, t]` gives a right neighbourhood of `t` where both sides are unstopped.
Then both sides are unstopped on all of `[s₀, s_fin]`.
-/

@[expose] public section

namespace QD.M8PersistClaim

/-- No first crossing: with the three properties above, both sides are unstopped on `[s₀, s_fin]`. -/
theorem all_unstopped {s₀ sF : ℝ} {UL UR : ℝ → Prop}
    (hL : ∀ t, s₀ ≤ t → t ≤ sF → (∀ u, s₀ ≤ u → u < t → UL u ∧ UR u) → UL t)
    (hR : ∀ t, s₀ ≤ t → t ≤ sF → (∀ u, s₀ ≤ u → u < t → UL u ∧ UR u) → UL t → UR t)
    (hopen : ∀ t, s₀ ≤ t → t < sF → (∀ u, s₀ ≤ u → u ≤ t → UL u ∧ UR u) →
      ∃ δ > 0, ∀ u, t < u → u < t + δ → UL u ∧ UR u) :
    ∀ u, s₀ ≤ u → u ≤ sF → UL u ∧ UR u := by
  by_contra hne
  push Not at hne
  set B : Set ℝ := {u | s₀ ≤ u ∧ u ≤ sF ∧ ¬ (UL u ∧ UR u)} with hB
  have hBne : B.Nonempty := by
    obtain ⟨u, h1, h2, h3⟩ := hne
    exact ⟨u, h1, h2, fun h => h3 h.1 h.2⟩
  have hBbdd : BddBelow B := ⟨s₀, fun u hu => hu.1⟩
  set t := sInf B with ht
  have hs₀t : s₀ ≤ t := le_csInf hBne fun u hu => hu.1
  have htF : t ≤ sF := by
    obtain ⟨u, hu⟩ := hBne
    exact (csInf_le hBbdd hu).trans hu.2.1
  have hbelow : ∀ u, s₀ ≤ u → u < t → UL u ∧ UR u := by
    intro u h1 h2
    by_contra h3
    exact (not_le.2 h2) (csInf_le hBbdd ⟨h1, h2.le.trans htF, h3⟩)
  have hLt := hL t hs₀t htF hbelow
  have hRt := hR t hs₀t htF hbelow hLt
  have hupto : ∀ u, s₀ ≤ u → u ≤ t → UL u ∧ UR u := by
    intro u h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · exact hbelow u h1 h2
    · exact h2 ▸ ⟨hLt, hRt⟩
  rcases htF.lt_or_eq with htF' | htF'
  · obtain ⟨δ, hδ, hδu⟩ := hopen t hs₀t htF' hupto
    have : t + δ ≤ t := by
      refine le_csInf hBne fun u hu => ?_
      by_contra h
      push Not at h
      rcases le_or_gt u t with h' | h'
      · exact hu.2.2 (hupto u hu.1 h')
      · exact hu.2.2 (hδu u h' h)
    linarith
  · obtain ⟨u, hu⟩ := hBne
    exact hu.2.2 (hupto u hu.1 (htF' ▸ hu.2.1))

end QD.M8PersistClaim
