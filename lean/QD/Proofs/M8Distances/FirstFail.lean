module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lemma 13.8, the assembly: the first failure (§13.4)

"For a bound at a reached time we estimate the probability of reaching that time and violating the bound there":
outside the bad events, the bounds hold at every reached time-side. The deterministic form is a real induction over
`[s₀, s_fin]` with the infimum of the failing times.

At a time `t` the left side `t⁻` and the right side `t⁺` are reached (`RL t`, `RR t`) and good (`GLt t`, `GR t`); `GRs t` is a strict
form of `GR t`. The steps:
* (`hstep`) if every reached side of `[s₀, t)` is good, then `t⁻` is good and `t⁺` strictly good (the assembly: the left limit by the
  left-limit step,
  the right value by parts C and D, the corrections and the damping);
* (`hopen`) strict goodness at `t⁺` persists on a right neighbourhood of `t` (the path is right-continuous, the strict bounds open).

`all_sides_good` concludes that every reached side of `[s₀, s_fin]` is good: at the infimum `t*` of the failing times both sides are
good by `hstep`, and `hopen` pushes the infimum to the right.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The first failure.** Under `hstep`, `hstr` and `hopen`, every reached side of `[s₀, s_fin]` is good. -/
theorem all_sides_good {s₀ sF : ℝ} {RL RR GLt GR GRs : ℝ → Prop}
    (hstep : ∀ t, s₀ ≤ t → t ≤ sF → (∀ u, s₀ ≤ u → u < t → (RL u → GLt u) ∧ (RR u → GR u)) →
      (RL t → GLt t) ∧ (RR t → GRs t))
    (hstr : ∀ t, GRs t → GR t)
    (hopen : ∀ t, s₀ ≤ t → t < sF → (RR t → GRs t) →
      ∃ δ > 0, ∀ u, t < u → u < t + δ → (RL u → GLt u) ∧ (RR u → GR u)) :
    ∀ t, s₀ ≤ t → t ≤ sF → (RL t → GLt t) ∧ (RR t → GR t) := by
  intro t₁ ht₁0 ht₁1
  by_contra hbad
  set B : Set ℝ := {t | s₀ ≤ t ∧ t ≤ sF ∧ ¬ ((RL t → GLt t) ∧ (RR t → GR t))} with hB
  have hmem : t₁ ∈ B := ⟨ht₁0, ht₁1, hbad⟩
  have hbdd : BddBelow B := ⟨s₀, fun t ht => ht.1⟩
  set ts := sInf B with hts
  have hle : ∀ b ∈ B, ts ≤ b := fun b hb => csInf_le hbdd hb
  have h0 : s₀ ≤ ts := le_csInf ⟨t₁, hmem⟩ fun t ht => ht.1
  have h1 : ts ≤ sF := (hle t₁ hmem).trans ht₁1
  have hbefore : ∀ u, s₀ ≤ u → u < ts → (RL u → GLt u) ∧ (RR u → GR u) := by
    intro u hu0 hu
    by_contra h
    exact absurd (hle u ⟨hu0, hu.le.trans h1, h⟩) (not_le.2 hu)
  obtain ⟨hL, hR⟩ := hstep ts h0 h1 hbefore
  have hgood : (RL ts → GLt ts) ∧ (RR ts → GR ts) := ⟨hL, fun h => hstr ts (hR h)⟩
  have hnot : ts ∉ B := fun h => h.2.2 hgood
  rcases h1.lt_or_eq with hlt | heq
  · obtain ⟨δ, hδ, hδu⟩ := hopen ts h0 hlt hR
    have hlb : ts + δ ≤ ts := by
      refine le_csInf ⟨t₁, hmem⟩ fun b hb => ?_
      by_contra hbδ
      push Not at hbδ
      rcases (hle b hb).lt_or_eq with hb' | hb'
      · exact hb.2.2 (hδu b hb' hbδ)
      · exact hnot (hb' ▸ hb)
    linarith
  · have e : t₁ = ts := le_antisymm (ht₁1.trans heq.ge) (hle t₁ hmem)
    exact hnot (e ▸ hmem)

end QD.M8Distances
