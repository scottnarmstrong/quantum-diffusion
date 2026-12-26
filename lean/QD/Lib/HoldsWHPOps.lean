module

public import QD.Defs.M13.Level

/-!
# Library: intersections and consequences of assertions holding with high probability

Definition 18.1 and every "We take the intersection of the events …" (e.g. proof of Proposition 22.2): if two
assertions hold with high probability, so does their conjunction (the exceptional probabilities add), and an assertion implied
by one holding with high probability, for every large `M` and every large `r`, holds with high probability.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.HoldsWHPOps

variable {Model : ∀ M : ℕ, ∀ (Ω : Type), [MeasurableSpace Ω] → Measure Ω → (Ω → Cond) → (Ω → Mat M) → Prop}

/-- The conjunction of two assertions holding with high probability holds with high probability. -/
theorem holdsWHP_and {A B : ∀ M : ℕ, ℕ → Cond → Mat M → Prop} (hA : HoldsWHP Model A) (hB : HoldsWHP Model B) :
    HoldsWHP Model fun M r c H => A M r c H ∧ B M r c H := by
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨MB, hMB⟩ := hB
  refine ⟨max MA MB, fun M hM => ?_⟩
  obtain ⟨CA, hCA⟩ := hMA M ((le_max_left _ _).trans hM)
  obtain ⟨CB, hCB⟩ := hMB M ((le_max_right _ _).trans hM)
  refine ⟨max CA 0 + max CB 0, fun Ω _ P c H hmod r hr => ?_⟩
  have hrA : CA ≤ r := (le_max_left CA 0).trans ((le_add_of_nonneg_right (le_max_right CB 0)).trans hr)
  have hrB : CB ≤ r := (le_max_left CB 0).trans ((le_add_of_nonneg_left (le_max_right CA 0)).trans hr)
  have hpow : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hsub : {ω | ¬ (A M r (c ω) (H ω) ∧ B M r (c ω) (H ω))} ⊆
      {ω | ¬ A M r (c ω) (H ω)} ∪ {ω | ¬ B M r (c ω) (H ω)} := by
    intro ω hω
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at k hω
    exact hω k
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hCA Ω P c H hmod r hrA)
    (hCB Ω P c H hmod r hrB)).trans ?_))
  calc ENNReal.ofReal (CA * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (CB * (r : ℝ) ^ (-3 : ℝ))
      ≤ ENNReal.ofReal (max CA 0 * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (max CB 0 * (r : ℝ) ^ (-3 : ℝ)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
    _ = ENNReal.ofReal ((max CA 0 + max CB 0) * (r : ℝ) ^ (-3 : ℝ)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hpow) (mul_nonneg (le_max_right _ _) hpow), add_mul]

/-- An assertion implied, for every large `M` and every large `r`, by one holding with high probability holds with high
probability. -/
theorem holdsWHP_mono {A B : ∀ M : ℕ, ℕ → Cond → Mat M → Prop} (hA : HoldsWHP Model A)
    (himp : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ R : ℝ, ∀ r : ℕ, R ≤ r → ∀ c H, A M r c H → B M r c H) :
    HoldsWHP Model B := by
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨M₁, hM₁⟩ := himp
  refine ⟨max MA M₁, fun M hM => ?_⟩
  obtain ⟨CA, hCA⟩ := hMA M ((le_max_left _ _).trans hM)
  obtain ⟨R, hR⟩ := hM₁ M ((le_max_right _ _).trans hM)
  refine ⟨max CA R, fun Ω _ P c H hmod r hr => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans ((hCA Ω P c H hmod r ((le_max_left _ _).trans hr)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg r) _))))
  exact fun k => hω (hR r ((le_max_right _ _).trans hr) _ _ k)

end QD.Lib.HoldsWHPOps
