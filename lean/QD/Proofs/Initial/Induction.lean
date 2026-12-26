module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Proposition 10.3: the continuity argument on an interval of times

"All the bounds defining the stopping time are strict, including at a possible first equality. Continuity excludes this
equality." The order-theoretic form: a condition `Q` on `[0, T]` which holds at `t` whenever it holds on `[0, t)` (the
bounds pass to the limit and the solution continues up to and including the first equality), and which, once it holds on
`[0, t]` with `t < T`, holds on a right neighbourhood of `t` (the strict bounds persist), holds on all of `[0, T]`.
-/

@[expose] public section

open Set

namespace QD.Initial

/-- **Continuous induction on `[0, T]`.** -/
theorem forall_Icc_of_closed_open {T : ℝ} (hT : 0 ≤ T) {Q : ℝ → Prop}
    (hclosed : ∀ t ∈ Icc 0 T, (∀ u ∈ Ico 0 t, Q u) → Q t)
    (hopen : ∀ t ∈ Ico 0 T, (∀ u ∈ Icc 0 t, Q u) → ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), Q u) :
    ∀ t ∈ Icc 0 T, Q t := by
  set A : Set ℝ := {t | t ∈ Icc 0 T ∧ ∀ u ∈ Icc 0 t, Q u} with hA
  have hQ0 : Q 0 := hclosed 0 ⟨le_rfl, hT⟩ fun u hu => absurd hu.2 (not_lt.2 hu.1)
  have h0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun u hu => by rwa [le_antisymm hu.2 hu.1]⟩
  have hbdd : BddAbove A := ⟨T, fun t ht => ht.1.2⟩
  set c := sSup A with hc
  have hc0 : 0 ≤ c := le_csSup hbdd h0
  have hcT : c ≤ T := csSup_le ⟨0, h0⟩ fun t ht => ht.1.2
  -- `Q` holds on `[0, c)`
  have hbelow : ∀ u ∈ Ico 0 c, Q u := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hu.2
    exact ht.2 u ⟨hu.1, hut.le⟩
  have hQc : Q c := hclosed c ⟨hc0, hcT⟩ hbelow
  have hcA : ∀ u ∈ Icc 0 c, Q u := by
    intro u hu
    rcases hu.2.lt_or_eq with h | h
    · exact hbelow u ⟨hu.1, h⟩
    · rw [h]
      exact hQc
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀, hnt₀⟩ := hne
  have hcT' : c < T := by
    refine lt_of_le_of_ne hcT fun hEq => hnt₀ ?_
    exact hcA t₀ ⟨ht₀.1, hEq ▸ ht₀.2⟩
  obtain ⟨δ, hδ, hQδ⟩ := hopen c ⟨hc0, hcT'⟩ hcA
  set t := min (c + δ / 2) T with ht
  have htc : c < t := lt_min (by linarith) hcT'
  have htA : t ∈ A := by
    refine ⟨⟨hc0.trans htc.le, min_le_right _ _⟩, fun u hu => ?_⟩
    rcases le_or_gt u c with h | h
    · exact hcA u ⟨hu.1, h⟩
    · exact hQδ u ⟨h, lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  exact absurd (le_csSup hbdd htA) (not_le.2 htc)

end QD.Initial
