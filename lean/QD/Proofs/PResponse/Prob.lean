module

public import QD.Proofs.PResponse.Union
public import QD.Defs.Model.Conductance
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Proposition 17.1, Step 1: the total failure probability

* `prob_total`: the union bound of `Union.lean` with numerical bounds on each failure.
* `prob_not_elliptic`: the random field is elliptic almost surely ((C3)).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.PResponse

/-- **The total failure** `≤ x + #𝒯 (y + z)`. -/
theorem prob_total {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝒯 : Finset ι) (A C : Ω → Prop)
    (Gd Ct : ι → Ω → Prop) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hA : P {ω | ¬ A ω} ≤ ENNReal.ofReal x) (hC : P {ω | ¬ C ω} = 0)
    (hGd : ∀ t ∈ 𝒯, P {ω | ¬ Gd t ω} ≤ ENNReal.ofReal y)
    (hCt : ∀ t ∈ 𝒯, P {ω | Gd t ω ∧ ¬ Ct t ω} ≤ ENNReal.ofReal z) :
    P {ω | ¬ (A ω ∧ C ω ∧ C ω ∧ ∀ t ∈ 𝒯, Gd t ω ∧ Ct t ω)} ≤ ENNReal.ofReal (x + 𝒯.card * (y + z)) := by
  refine (prob_not_event_le P 𝒯 A C C Gd Ct).trans ?_
  rw [hC, add_zero, add_zero]
  have hs : ∑ t ∈ 𝒯, (P {ω | ¬ Gd t ω} + P {ω | Gd t ω ∧ ¬ Ct t ω}) ≤ ∑ _t ∈ 𝒯, ENNReal.ofReal (y + z) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [ENNReal.ofReal_add hy hz]
    exact add_le_add (hGd t ht) (hCt t ht)
  refine (add_le_add hA hs).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add hx (by positivity)]

/-- **The random field is elliptic almost surely.** -/
lemma prob_not_elliptic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure Cond} {cstar : ℝ}
    {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep) {cr : Ω → Cond} (hcr : AEMeasurable cr P) (hlaw : P.map cr = μ) :
    P {ω | ¬ ((∀ x j, cstar ≤ cr ω x j) ∧ ∀ x, (cr ω).degree x ≤ 1 / 2)} = 0 := by
  have h : ∀ᵐ ω ∂P, (∀ x j, cstar ≤ cr ω x j) ∧ ∀ x, (cr ω).degree x ≤ 1 / 2 := by
    have h0 : ∀ᵐ c ∂(P.map cr), (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2 := by
      rw [hlaw]
      exact hμ.2.2.2.2.2.2
    exact ae_of_ae_map (p := fun c : Cond => (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2) hcr h0
  exact ae_iff.1 h

end QD.PResponse
