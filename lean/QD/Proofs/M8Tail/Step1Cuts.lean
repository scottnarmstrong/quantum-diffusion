module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

/-!
# The cut times between `s₁` and `s'` (proof of Lemma 13.9)

"Along the continuous stretches ... taking left limits at the corrections." The finitely many correction times strictly between
`s₁` and `s'` cut `[s₁, s']` into stretches: `exists_cuts` gives `s₁ = c₀ < c₁ < … < c_k = s'` whose inner points are exactly
those times (each `cᵢ`, `0 < i < k`, is one of them, and no one lies strictly inside a stretch).
-/

@[expose] public section

namespace QD.M8Tail

/-- **The cut times of a finite set of inner points.** -/
theorem exists_cuts {a b : ℝ} (hab : a < b) (T : Finset ℝ) (hT : ∀ x ∈ T, a < x ∧ x < b) :
    ∃ (k : ℕ) (c : ℕ → ℝ), 0 < k ∧ c 0 = a ∧ c k = b ∧ (∀ i < k, c i < c (i + 1)) ∧
      (∀ i < k, ∀ x ∈ T, ¬ (c i < x ∧ x < c (i + 1))) ∧ (∀ i, 0 < i → i < k → c i ∈ T) := by
  classical
  induction T using Finset.induction_on_max with
  | empty =>
    refine ⟨1, fun i => if i = 0 then a else b, Nat.one_pos, by simp, by simp, fun i hi => ?_, fun i _ x hx => ?_,
      fun i h1 h2 => ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using hab
    · simp at hx
    · omega
  | insert m s hms ih =>
    obtain ⟨k, c, hk, h0, hkb, hmono, hgap, hmem⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hm := hT m (Finset.mem_insert_self m s)
    -- every cut before the last is `< m`
    have hlt : ∀ i < k, c i < m := fun i hi => by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, h0]; exact hm.1
      · exact hms _ (hmem i h hi)
    refine ⟨k + 1, fun i => if i < k then c i else if i = k then m else b, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hk, h0]
    · simp
    · intro i hi
      by_cases h1 : i + 1 < k
      · simp only [show i < k by omega, h1, ↓reduceIte]
        exact hmono i (by omega)
      · by_cases h2 : i + 1 = k
        · simp only [show i < k by omega, h2, lt_irrefl, ↓reduceIte]
          exact hlt i (by omega)
        · have hik : i = k := by omega
          simp only [hik, lt_irrefl, ↓reduceIte, show ¬ k + 1 < k by omega, show k + 1 ≠ k by omega]
          exact hm.2
    · intro i hi x hx hxi
      rcases Finset.mem_insert.1 hx with rfl | hxs
      · -- `x = m`
        by_cases h1 : i + 1 < k
        · simp only [show i < k by omega, h1, ↓reduceIte] at hxi
          exact absurd (hms _ (hmem (i + 1) (by omega) h1)) (not_lt.2 hxi.2.le)
        · by_cases h2 : i + 1 = k
          · simp only [show i < k by omega, h2, lt_irrefl, ↓reduceIte] at hxi
            exact hxi.2.elim
          · have hik : i = k := by omega
            simp only [hik, lt_irrefl, ↓reduceIte] at hxi
            exact hxi.1.elim
      · have hxm := hms x hxs
        by_cases h1 : i + 1 < k
        · simp only [show i < k by omega, h1, ↓reduceIte] at hxi
          exact hgap i (by omega) x hxs hxi
        · by_cases h2 : i + 1 = k
          · simp only [show i < k by omega, h2, lt_irrefl, ↓reduceIte] at hxi
            refine hgap i (by omega) x hxs ⟨hxi.1, ?_⟩
            rw [h2, hkb]
            exact (hT x (Finset.mem_insert_of_mem hxs)).2
          · have hik : i = k := by omega
            simp only [hik, lt_irrefl, ↓reduceIte] at hxi
            exact lt_asymm hxm hxi.1
    · intro i h1 h2
      by_cases h3 : i < k
      · simp only [h3, ↓reduceIte]
        exact Finset.mem_insert_of_mem (hmem i h1 h3)
      · have hik : i = k := by omega
        simp only [hik, lt_irrefl, ↓reduceIte]
        exact Finset.mem_insert_self m s

end QD.M8Tail
