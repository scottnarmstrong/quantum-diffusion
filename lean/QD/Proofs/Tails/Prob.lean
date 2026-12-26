module

public import QD.Proofs.Tails.Mesh
public import QD.Lib.ResponseWeight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 20.1: Markov's inequality and the sites `|x₀| ≤ C₀ r`

Markov's inequality in the forms used below, and the `O(r³)` sites of norm at most `C₀ r`
(proof of Proposition 20.1, "Markov's inequality at the `O(r³)` sites").
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Tails

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Markov's inequality for a nonnegative integrable function. -/
lemma markov {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfi : Integrable f P) {a : ℝ}
    (ha : 0 < a) : P {w | a ≤ f w} ≤ ENNReal.ofReal ((∫ w, f w ∂P) / a) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi a
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ha, mul_comm]
  exact h

/-- Markov's inequality on a measurable event. -/
lemma markov_on {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S)
    (hf0 : ∀ w, 0 ≤ f w) (hfi : IntegrableOn f S P) {a : ℝ} (ha : 0 < a) :
    P (S ∩ {w | a ≤ f w}) ≤ ENNReal.ofReal ((∫ w in S, f w ∂P) / a) := by
  have h := markov (P := P.restrict S) hf0 hfi ha
  rwa [Measure.restrict_apply' hS, Set.inter_comm] at h

/-- The sites with all coordinates at most `⌈ρ⌉` in absolute value. -/
noncomputable def siteBox (ρ : ℝ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-⌈ρ⌉) ⌈ρ⌉

lemma mem_siteBox {ρ : ℝ} {x : Site} (hx : Site.norm x ≤ ρ) : x ∈ siteBox ρ := by
  rw [siteBox, Fintype.mem_piFinset]
  intro i
  have h := (QD.Lib.ResponseWeight.abs_coord_le_norm x i).trans hx
  have h' := abs_le.1 (h.trans (Int.le_ceil ρ))
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast h'.1
  · exact_mod_cast h'.2

lemma card_siteBox_le {ρ : ℝ} (hρ : 0 ≤ ρ) : ((siteBox ρ).card : ℝ) ≤ (2 * ρ + 3) ^ 3 := by
  rw [siteBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
  rw [Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌈ρ⌉ := Int.ceil_nonneg hρ
  have e : ((⌈ρ⌉ + 1 - -⌈ρ⌉).toNat : ℝ) = ((⌈ρ⌉ + 1 - -⌈ρ⌉ : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ ⌈ρ⌉ + 1 - -⌈ρ⌉ := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  rw [e]
  push_cast
  linarith [Int.ceil_lt_add_one ρ]

end QD.Tails
