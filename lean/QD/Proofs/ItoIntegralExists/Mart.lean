module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Elementary facts on continuous-time martingales

* `martingale_of_setIntegral_eq`: an adapted integrable process with `∫_A f t = ∫_A f s` (`s ≤ t`, `A ∈ ℱ s`) is a martingale.
* `integral_mul_eq_of_martingale`: `𝔼[Z M_t] = 𝔼[Z M_s]` for `ℱ s`-measurable `Z` with `Z M_t` integrable.
* `martingale_mul_incr`: `ξ (M_t - M_{t ∧ a})` is a martingale for square-integrable `M` and `ξ ∈ L²(ℱ a)`.
* `martingale_of_tendsto_L1`: an adapted `L¹` limit of martingales is a martingale.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem martingale_of_setIntegral_eq [IsFiniteMeasure P] {f : ℝ≥0 → Ω → ℝ} (hadp : StronglyAdapted ℱ f)
    (hint : ∀ t, Integrable (f t) P)
    (hf : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A → ∫ ω in A, f t ω ∂P = ∫ ω in A, f s ω ∂P) :
    Martingale f ℱ P := by
  refine martingale_iff.mpr ⟨?_, submartingale_of_setIntegral_le hadp hint fun s t hst A hA ↦
    (hf s t hst A hA).ge⟩
  have hsub : Submartingale (-f) ℱ P := submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg)
    fun s t hst A hA ↦ by
      simp only [Pi.neg_apply, integral_neg, hf s t hst A hA, le_refl]
  simpa using hsub.neg

theorem integral_mul_eq_of_martingale [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} (hZ : @StronglyMeasurable Ω ℝ _ (ℱ s) Z)
    (hZt : Integrable (fun ω ↦ Z ω * M t ω) P) :
    ∫ ω, Z ω * M t ω ∂P = ∫ ω, Z ω * M s ω ∂P := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ hZt (hM.integrable t)
  have h2 := hM.condExp_ae_eq hst
  calc ∫ ω, Z ω * M t ω ∂P = ∫ ω, (condExp (ℱ s) P (Z * M t)) ω ∂P :=
        (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, Z ω * M s ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with ω h1ω h2ω
      simp only [Pi.mul_apply] at h1ω
      rw [h1ω, h2ω]

/-- `ξ (M_t - M_{t ∧ a})` is a martingale when `M` is a square-integrable martingale and `ξ ∈ L²(ℱ a)`. -/
theorem martingale_mul_incr [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) {a : ℝ≥0} {ξ : Ω → ℝ} (hξ : @StronglyMeasurable Ω ℝ _ (ℱ a) ξ) (hξ2 : MemLp ξ 2 P) :
    Martingale (fun t ω ↦ ξ ω * (M t ω - M (min t a) ω)) ℱ P := by
  have hint : ∀ t, Integrable (fun ω ↦ ξ ω * (M t ω - M (min t a) ω)) P := fun t ↦
    hξ2.integrable_mul ((hM2 t).sub (hM2 _))
  refine martingale_of_setIntegral_eq (fun t ↦ ?_) hint fun s t hst A hA ↦ ?_
  · by_cases hta : t ≤ a
    · have : (fun ω ↦ ξ ω * (M t ω - M (min t a) ω)) = fun _ ↦ 0 := by
        funext ω; simp [min_eq_left hta]
      rw [this]
      exact stronglyMeasurable_const
    · have hat : a ≤ t := le_of_not_ge hta
      exact (hξ.mono (ℱ.mono hat)).mul ((hM.stronglyAdapted t).sub
        ((hM.stronglyAdapted _).mono (ℱ.mono (min_le_left t a))))
  · -- reduce to `𝔼[Z (M_t - M_u)] = 0` with `Z = 1_A ξ` measurable at the relevant time
    have key : ∀ u v : ℝ≥0, u ≤ v → ∀ Z : Ω → ℝ, @StronglyMeasurable Ω ℝ _ (ℱ u) Z → MemLp Z 2 P →
        ∫ ω, Z ω * (M v ω - M u ω) ∂P = 0 := by
      intro u v huv Z hZ hZ2
      have hv := integral_mul_eq_of_martingale hM huv hZ (hZ2.integrable_mul (hM2 v))
      simp only [mul_sub]
      rw [integral_sub (f := fun ω ↦ Z ω * M v ω) (g := fun ω ↦ Z ω * M u ω)
        (hZ2.integrable_mul (hM2 v)) (hZ2.integrable_mul (hM2 u)), hv, sub_self]
    have hAξ : ∀ u, s ≤ u → a ≤ u → @StronglyMeasurable Ω ℝ _ (ℱ u) (A.indicator ξ) := fun u hsu hau ↦
      (hξ.mono (ℱ.mono hau)).indicator (ℱ.mono hsu _ hA)
    have hAξ2 : MemLp (A.indicator ξ) 2 P := hξ2.indicator ((ℱ.le s) _ hA)
    have hrw : ∀ u, ∫ ω in A, ξ ω * (M u ω - M (min u a) ω) ∂P =
        ∫ ω, A.indicator ξ ω * (M u ω - M (min u a) ω) ∂P := by
      intro u
      rw [← integral_indicator ((ℱ.le s) _ hA)]
      congr 1
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hrw, hrw]
    rcases le_total a s with has | hsa
    · -- both sides start at `a`
      have ht : min t a = a := min_eq_right (has.trans hst)
      have hs : min s a = a := min_eq_right has
      rw [ht, hs]
      have h := key s t hst _ (hAξ s le_rfl has) hAξ2
      have hsplit : ∀ ω, A.indicator ξ ω * (M t ω - M a ω) =
          A.indicator ξ ω * (M t ω - M s ω) + A.indicator ξ ω * (M s ω - M a ω) := fun ω ↦ by ring
      simp only [hsplit]
      rw [integral_add (f := fun ω ↦ A.indicator ξ ω * (M t ω - M s ω))
        (g := fun ω ↦ A.indicator ξ ω * (M s ω - M a ω)) (hAξ2.integrable_mul ((hM2 t).sub (hM2 s)))
        (hAξ2.integrable_mul ((hM2 s).sub (hM2 a))), h, zero_add]
    · have hs : min s a = s := min_eq_left hsa
      rw [hs]
      simp only [sub_self, mul_zero, integral_zero]
      rcases le_total t a with hta | hat
      · simp [min_eq_left hta]
      · rw [min_eq_right hat]
        exact key a t hat _ (hAξ a hsa le_rfl) hAξ2

/-- An adapted process which is, at every time, the `L¹` limit of martingales is a martingale. -/
theorem martingale_of_tendsto_L1 [IsFiniteMeasure P] {X : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, Martingale (X n) ℱ P) (hY : StronglyAdapted ℱ Y)
    (hlim : ∀ t, Tendsto (fun n ↦ ∫⁻ ω, ‖X n t ω - Y t ω‖ₑ ∂P) atTop (𝓝 0)) : Martingale Y ℱ P := by
  have hYm : ∀ t, AEStronglyMeasurable (Y t) P := fun t ↦ ((hY t).mono (ℱ.le t)).aestronglyMeasurable
  have hint : ∀ t, Integrable (Y t) P := by
    intro t
    obtain ⟨n, hn⟩ := ((hlim t).eventually (gt_mem_nhds zero_lt_one)).exists
    have hd : Integrable (fun ω ↦ X n t ω - Y t ω) P :=
      ⟨((hX n).integrable t).1.sub (hYm t), hn.trans ENNReal.one_lt_top⟩
    refine (((hX n).integrable t).sub hd).congr (Eventually.of_forall fun ω ↦ ?_)
    simp
  refine martingale_of_setIntegral_eq hY hint fun s t hst A hA ↦ ?_
  have hlt := tendsto_setIntegral_of_L1 (Y t) (hYm t) (Eventually.of_forall fun n ↦ (hX n).integrable t)
    (hlim t) A
  have hls := tendsto_setIntegral_of_L1 (Y s) (hYm s) (Eventually.of_forall fun n ↦ (hX n).integrable s)
    (hlim s) A
  have heq : ∀ n, ∫ ω in A, X n t ω ∂P = ∫ ω in A, X n s ω ∂P := fun n ↦
    (hX n).setIntegral_eq hst hA |>.symm
  exact tendsto_nhds_unique (hlt.congr heq) hls

end QD.ItoIntegralExists
