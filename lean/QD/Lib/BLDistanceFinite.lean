module

public import QD.Defs.Observables.Laws

/-!
# Library: the bounded-Lipschitz distance between finite measures

For finite measures the supremum defining `QD.dBL` is bounded by the sum of the masses, so every test bounded by one with
Lipschitz constant one is controlled by `d_BL`, and `d_BL` satisfies the triangle inequality. Used for Proposition 3.8,
  where the law `π_t` of the position is a finite measure whose total mass is not
computed.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.BLDistanceFinite

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
/-- The integral of a test bounded by one against a finite measure is at most the mass. -/
lemma abs_integral_le_real_univ (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hf x)
  rwa [Real.norm_eq_abs, one_mul] at h

/-- For finite measures, a test bounded by one with Lipschitz constant one is controlled by `d_BL`. -/
lemma le_dBL_of_isFiniteMeasure {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hL : LipschitzWith 1 f) : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ dBL μ ν := by
  have hb : BddAbove (Set.range fun g : {g : X → ℝ // (∀ x, |g x| ≤ 1) ∧ LipschitzWith 1 g} =>
      |∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ν|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (abs_integral_le_real_univ μ g.2.1) (abs_integral_le_real_univ ν g.2.1))
  exact le_ciSup hb (⟨f, hf, hL⟩ : {g : X → ℝ // (∀ x, |g x| ≤ 1) ∧ LipschitzWith 1 g})

/-- **The triangle inequality** for `d_BL` between finite measures. -/
lemma dBL_triangle_of_isFiniteMeasure (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] : dBL μ ρ ≤ dBL μ ν + dBL ν ρ := by
  have : Nonempty {g : X → ℝ // (∀ x, |g x| ≤ 1) ∧ LipschitzWith 1 g} :=
    ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
  refine ciSup_le fun g => ?_
  have h1 := le_dBL_of_isFiniteMeasure (μ := μ) (ν := ν) g.2.1 g.2.2
  have h2 := le_dBL_of_isFiniteMeasure (μ := ν) (ν := ρ) g.2.1 g.2.2
  have h3 := abs_sub_le (∫ x, g.1 x ∂μ) (∫ x, g.1 x ∂ν) (∫ x, g.1 x ∂ρ)
  linarith

end QD.Lib.BLDistanceFinite
