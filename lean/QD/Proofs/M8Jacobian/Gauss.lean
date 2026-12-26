module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lemma 13.12: conditioning on the diagonal variables

"Condition on the rows and all entries except `u_b` for `b ∈ 𝓔`", with the density bound
from (H).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QD.M8Jacobian

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The density of a standard Gaussian is at most one. -/
lemma gauss_le_lebesgue : gaussianReal 0 1 ≤ volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  conv_rhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  rw [gaussianPDF, Pi.one_apply, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, mul_one]
    exact Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  rw [gaussianPDFReal]
  refine (mul_le_mul (inv_le_one_of_one_le₀ h1) (Real.exp_le_one_iff.2 ?_) (Real.exp_nonneg _) zero_le_one).trans_eq
    (one_mul 1)
  rw [neg_div]
  exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (by positivity))

lemma pi_gauss_le_lebesgue (N : ℕ) : Measure.pi (fun _ : Fin N => gaussianReal 0 1) ≤ volume := by
  induction N with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ N ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussianReal 0 1) 0).symm
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0).symm
    refine Measure.le_iff.2 fun s _ => ?_
    rw [← h1.measure_preimage_equiv s, ← h2.measure_preimage_equiv s, Measure.volume_eq_prod]
    exact (Measure.prod_mono gauss_le_lebesgue ih) _

/-- A set of Gaussian variables whose sections in the variables `κ` have volume at most `c` has probability at most `c`. -/
lemma pi_gauss_le_of_sections (κ : Fin N → α) (hκ : Function.Injective κ) (T : Set (α → ℝ)) (hT : MeasurableSet T) (c : ℝ≥0∞)
    (h : ∀ x : α → ℝ, volume {t : Fin N → ℝ | Function.extend κ t x ∈ T} ≤ c) :
    Measure.pi (fun _ : α => gaussianReal 0 1) T ≤ c := by
  set μ := Measure.pi (fun _ : α => gaussianReal 0 1) with hμ
  set ν := Measure.pi (fun _ : Fin N => gaussianReal 0 1) with hν
  set Φ : (α → ℝ) × (Fin N → ℝ) → (α → ℝ) := fun p => Function.extend κ p.2 p.1 with hΦ
  have hmeas : Measurable Φ := by
    refine Measurable.of_eval fun a => ?_
    by_cases ha : ∃ k, κ k = a
    · obtain ⟨k, rfl⟩ := ha
      simp only [hΦ, hκ.extend_apply]
      exact (measurable_pi_apply k).comp measurable_snd
    · simp only [hΦ, Function.extend_apply' _ _ _ ha]
      exact (measurable_pi_apply a).comp measurable_fst
  have hmap : (μ.prod ν).map Φ = μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm.trans hμ.symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    set I := Finset.univ.image κ with hI
    have hpre : Φ ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun a => if a ∈ I then Set.univ else s a) ×ˢ Set.univ.pi fun k => s (κ k) := by
      ext ⟨x, t⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, hΦ]
      constructor
      · intro hx
        refine ⟨fun a => ?_, fun k => ?_⟩
        · split_ifs with ha
          · exact Set.mem_univ _
          · have ha' : ¬ ∃ k, κ k = a := by simpa [hI] using ha
            have := hx a
            rwa [Function.extend_apply' _ _ _ ha'] at this
        · have := hx (κ k)
          rwa [hκ.extend_apply] at this
      · rintro ⟨h1, h2⟩ a
        by_cases ha : ∃ k, κ k = a
        · obtain ⟨k, rfl⟩ := ha
          rw [hκ.extend_apply]
          exact h2 k
        · rw [Function.extend_apply' _ _ _ ha]
          have := h1 a
          rwa [ite_eq_right_of_eq_false] at this
          simpa [hI] using ha
    rw [hpre, Measure.prod_prod, hμ, hν, Measure.pi_pi, Measure.pi_pi]
    have h1 : ∏ k, gaussianReal 0 1 (s (κ k)) = ∏ a ∈ I, gaussianReal 0 1 (s a) := by
      rw [hI, Finset.prod_image hκ.injOn]
    have h2 : ∏ a, gaussianReal 0 1 (if a ∈ I then Set.univ else s a) = ∏ a ∈ Iᶜ, gaussianReal 0 1 (s a) := by
      rw [← Finset.prod_compl_mul_prod I, Finset.prod_eq_one (s := I), mul_one]
      · refine Finset.prod_congr rfl fun a ha => ?_
        rw [ite_eq_right_of_eq_false]
        simpa using Finset.mem_compl.1 ha
      · intro a ha
        simp [ha]
    rw [h1, h2, Finset.prod_compl_mul_prod]
  rw [← hmap, Measure.map_apply hmeas hT, Measure.prod_apply (hmeas hT)]
  refine (lintegral_mono fun x => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact (pi_gauss_le_lebesgue N _).trans (h x)

end QD.M8Jacobian
