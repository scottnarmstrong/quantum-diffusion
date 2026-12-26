module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lemma 13.12: change of variables with a multiplicity bound

"cover that part by countably many open sets of injectivity and partition into disjoint
measurable pieces".
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QD.M8Jacobian

variable {N K : ℕ}

/-- If every value is taken at no more than `K` regular points, then a set on which `|det F'| ≥ λ` and whose image lies in `B`
has volume at most `K |B| / λ`. -/
lemma mul_volume_le_of_multiplicity (F : (Fin N → ℝ) → (Fin N → ℝ)) (D : Set (Fin N → ℝ)) (hD : IsOpen D)
    (F' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (hF : ∀ u ∈ D, HasStrictFDerivAt F (F' u) u)
    (hK : ∀ y, ∀ Z : Finset (Fin N → ℝ), (∀ u ∈ Z, u ∈ D ∧ (F' u).det ≠ 0 ∧ F u = y) → Z.card ≤ K)
    (S B : Set (Fin N → ℝ)) (hS : MeasurableSet S) (hB : MeasurableSet B) (hSD : S ⊆ D) {lam : ℝ} (hlam : 0 < lam)
    (hdet : ∀ u ∈ S, lam ≤ |(F' u).det|) (hSB : MapsTo F S B) :
    ENNReal.ofReal lam * volume S ≤ K * volume B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hU : ∀ u ∈ S, ∃ U : Set (Fin N → ℝ), IsOpen U ∧ u ∈ U ∧ InjOn F U := by
    intro u hu
    have h0 : (F' u).det ≠ 0 := abs_pos.1 (hlam.trans_le (hdet u hu))
    have h : HasStrictFDerivAt F
        (((F' u).toContinuousLinearEquivOfDetNeZero h0 : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) :
          (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) u := hF u (hSD hu)
    exact ⟨(h.toOpenPartialHomeomorph F).source, (h.toOpenPartialHomeomorph F).open_source,
      h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph F).injOn⟩
  choose! U hUo hUm hUi using hU
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := S)
    fun u hu => mem_nhdsWithin_of_mem_nhds ((hUo u hu).mem_nhds (hUm u hu))
  have htne : t.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 (hcov hu)
    exact ⟨v, hv⟩
  obtain ⟨e, he⟩ := htc.exists_eq_range htne
  have heS : ∀ n, e n ∈ S := fun n => htS (he ▸ mem_range_self n)
  set A : ℕ → Set (Fin N → ℝ) := fun n => disjointed (fun n => U (e n) ∩ D) n ∩ S with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (MeasurableSet.disjointed (fun k => (hUo _ (heS k)).measurableSet.inter hD.measurableSet) n).inter hS
  have hAsub : ∀ n, A n ⊆ U (e n) := fun n x hx => (disjointed_subset _ n hx.1).1
  have hAS : ∀ n, A n ⊆ S := fun n x hx => hx.2
  have hAd : Pairwise (Function.onFun Disjoint A) := fun a b hab =>
    (disjoint_disjointed _ hab).mono inter_subset_left inter_subset_left
  have hAcov : S ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (hcov hx)
    rw [he] at hv
    obtain ⟨n, rfl⟩ := hv
    have : x ∈ ⋃ n, disjointed (fun n => U (e n) ∩ D) n := by
      rw [iUnion_disjointed]
      exact mem_iUnion.2 ⟨n, hxv, hSD hx⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨m, hm, hx⟩
  have hFA : ∀ n, ∀ x ∈ A n, HasFDerivWithinAt F (F' x) (A n) x := fun n x hx =>
    (hF x (hSD (hAS n hx))).hasFDerivAt.hasFDerivWithinAt
  have hinj : ∀ n, InjOn F (A n) := fun n => (hUi _ (heS n)).mono (hAsub n)
  have hIm : ∀ n, MeasurableSet (F '' A n) := fun n => measurable_image_of_fderivWithin (hAm n) (hFA n) (hinj n)
  have h1 : ∀ n, ENNReal.ofReal lam * volume (A n) ≤ volume (F '' A n) := by
    intro n
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (hAm n) (hFA n) (hinj n), ← setLIntegral_const]
    exact setLIntegral_mono' (hAm n) fun x hx => ENNReal.ofReal_le_ofReal (hdet x (hAS n hx))
  have h2 : ∑' n, volume (F '' A n) ≤ K * volume B := by
    have e1 : ∑' n, volume (F '' A n) = ∫⁻ y, ∑' n, (F '' A n).indicator 1 y := by
      rw [lintegral_tsum fun n => (measurable_one.indicator (hIm n)).aemeasurable]
      exact tsum_congr fun n => (lintegral_indicator_one (hIm n)).symm
    rw [e1, ← lintegral_indicator_const hB]
    refine lintegral_mono fun y => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    set s' := s.filter fun n => y ∈ F '' A n with hs'
    have hsum : ∑ n ∈ s, (F '' A n).indicator (1 : (Fin N → ℝ) → ℝ≥0∞) y = s'.card := by
      simp only [indicator_apply, Pi.one_apply, hs', Finset.sum_boole]
    rw [hsum]
    rcases s'.eq_empty_or_nonempty with h | ⟨n0, hn0⟩
    · simp [h]
    have hyB : y ∈ B := by
      obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.1 hn0).2
      exact hSB (hAS _ hx)
    rw [indicator_of_mem hyB]
    have hpre : ∀ n ∈ s', ∃ x ∈ A n, F x = y := fun n hn => (Finset.mem_filter.1 hn).2
    choose! g hgA hgy using hpre
    have hg : InjOn g s' := by
      intro a ha b hb hab
      by_contra hne
      exact Set.disjoint_left.1 (hAd hne) (hgA a ha) (hab ▸ hgA b hb)
    have := hK y (s'.image g) fun u hu => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hu
      have hS' := hAS n (hgA n hn)
      exact ⟨hSD hS', abs_pos.1 (hlam.trans_le (hdet _ hS')), hgy n hn⟩
    rw [Finset.card_image_of_injOn hg] at this
    exact_mod_cast this
  calc ENNReal.ofReal lam * volume S ≤ ENNReal.ofReal lam * ∑' n, volume (A n) :=
        mul_le_mul_right ((measure_mono hAcov).trans (measure_iUnion_le _)) _
    _ = ∑' n, ENNReal.ofReal lam * volume (A n) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, volume (F '' A n) := ENNReal.tsum_le_tsum h1
    _ ≤ K * volume B := h2

end QD.M8Jacobian
