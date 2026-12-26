module

public import QD.Defs.M2.ItoIntegral
public import QD.Lib.Augmented
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Library: the Itô integral for the right-continuous null-set augmentation

Let `ℱᴺ_t = ℱ_t ⊔ σ{N ∈ mΩ : P N = 0}` and `ℱ₂ = (ℱᴺ)₊`. If `I` is the Itô integral of `B` against `W` for `ℱ`
(`QD.IsItoIntegral`), then it is also the Itô integral of `B` against any `W'` with `W' = W` almost surely (jointly in the index
and the time) for `ℱ₂` (`isItoIntegral_augment_rightCont`), and for `ℱᴺ` (`isItoIntegral_augment`). `P` is finite.

* A martingale for `ℱ` is one for `ℱᴺ`: every set of `ℱᴺ_s` is a.e. equal to a set of `ℱ_s` (`QD.Lib.Augmented`).
* A martingale for `G` with almost surely continuous paths is one for `G₊`: for `A ∈ G_{s+}` and `s < t`,
  `∫_A M_t = ∫_A M_{s_n}` with `s_n ↓ s`; the `M_{s_n}` are a.e. conditional expectations of `M_t`, hence uniformly integrable,
  and converge a.s. to `M_s`, so in `L¹` (Vitali).
* Localizing sequences pass to a larger filtration; the stopped processes of an a.s. continuous process are a.s. continuous.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace QD.Lib.ItoTransfer

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A stopping time stays one for a larger filtration. -/
theorem isStoppingTime_of_le {ι : Type*} [Preorder ι] {ℱ ℱ₂ : Filtration ι mΩ} (hle : ℱ ≤ ℱ₂)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) : IsStoppingTime ℱ₂ τ :=
  fun i => hle i _ (hτ i)

/-- A localizing sequence stays one for a larger filtration. -/
theorem isLocalizingSequence_of_le {ℱ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ ℱ₂) {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence ℱ τ P) : IsLocalizingSequence ℱ₂ τ P where
  isStoppingTime n := isStoppingTime_of_le hle (hτ.isStoppingTime n)
  tendsto_top := hτ.tendsto_top
  mono := hτ.mono

/-- A process with the set integrals of a martingale is a martingale (finite measure). -/
theorem martingale_of_setIntegral_eq [IsFiniteMeasure P] {G : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : StronglyAdapted G M) (hint : ∀ t, Integrable (M t) P)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[G s] A → ∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P) :
    Martingale M G P :=
  ⟨hM, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hint t) (fun _ _ _ => (hint s).integrableOn)
    (fun A hA _ => (h s t hst A hA).symm) (hM s).aestronglyMeasurable).symm⟩

/-- A martingale for `ℱ` is a martingale for the null-set augmentation `ℱᴺ` of `ℱ`. -/
theorem martingale_augment [IsFiniteMeasure P] {ℱ ℱN : Filtration ℝ≥0 mΩ}
    (hN : ∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0})
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) : Martingale M ℱN P := by
  refine martingale_of_setIntegral_eq (fun t => (hM.1 t).mono ?_) hM.integrable fun s t hst A hA => ?_
  · rw [hN t]
    exact le_sup_left
  rw [hN s] at hA
  obtain ⟨A₀, hA₀, hAA₀⟩ := QD.Lib.Augmented.exists_ae_eq_of_measurableSet_sup (ℱ s) hA
  rw [setIntegral_congr_set hAA₀, setIntegral_congr_set hAA₀]
  exact (hM.setIntegral_eq hst hA₀).symm

/-- A martingale for `G` with almost surely continuous paths is a martingale for `G₊`. -/
theorem martingale_rightCont [IsFiniteMeasure P] {G : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M G P) (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) : Martingale M G.rightCont P := by
  refine martingale_of_setIntegral_eq (fun t => (hM.1 t).mono (G.le_rightCont t)) hM.integrable
    fun s t hst A hA => ?_
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  set ε : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1) with hεdef
  set u : ℕ → ℝ≥0 := fun n => s + (t - s) * ε n with hudef
  have hts : 0 < t - s := tsub_pos_of_lt hlt
  have hsu : ∀ n, s < u n := fun n => lt_add_of_pos_right s (mul_pos hts (by positivity))
  have hut : ∀ n, u n ≤ t := fun n => by
    have hε1 : ε n ≤ 1 := by
      simp only [hεdef]
      rw [div_le_one (by positivity)]
      exact le_add_self
    calc u n ≤ s + (t - s) * 1 := add_le_add_right (mul_le_mul_right hε1 _) s
      _ = t := by rw [mul_one, add_tsub_cancel_of_le hst]
  have hu : Tendsto u atTop (𝓝 s) := by
    have h := (tendsto_const_nhds (x := s)).add
      ((tendsto_const_nhds (x := t - s)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
    rwa [mul_zero, add_zero] at h
  have hAn : ∀ n, MeasurableSet[G (u n)] A := fun n => by
    have hle : G.rightCont s ≤ G (u n) := by
      rw [G.rightCont_eq s]
      exact iInf₂_le (u n) (hsu n)
    exact hle _ hA
  -- `∫_A M_t = ∫_A M_{u_n}` for every `n`
  have hconst : ∀ n, ∫ ω in A, M t ω ∂P = ∫ ω in A, M (u n) ω ∂P := fun n =>
    (hM.setIntegral_eq (hut n) (hAn n)).symm
  -- `M_{u_n} → M_s` in `L¹`
  have hui : UnifIntegrable (fun n => M (u n)) 1 P :=
    (((hM.integrable t).uniformIntegrable_condExp (ℱ := fun n => G (u n)) fun n => G.le _).ae_eq
      fun n => hM.condExp_ae_eq (hut n)).unifIntegrable
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => M (u n) ω) atTop (𝓝 (M s ω)) := by
    filter_upwards [hc] with ω hω
    exact (hω.tendsto s).comp hu
  have hL1 : Tendsto (fun n => eLpNorm (M (u n) - M s) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hM.integrable _).aestronglyMeasurable) (memLp_one_iff_integrable.2 (hM.integrable s)) hui hae
  have hlim := tendsto_setIntegral_of_L1' (M s) (Eventually.of_forall fun n => hM.integrable (u n)) hL1 A
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hlim

/-- The ℱᴺ filtration contains `ℱ`. -/
theorem le_augment {ℱ ℱN : Filtration ℝ≥0 mΩ}
    (hN : ∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0}) : ℱ ≤ ℱN := by
  intro t
  rw [hN t]
  exact le_sup_left

/-- A path of a process stopped at `τ` (and set to `0` where `τ = ⊥`, as in `Locally`) is continuous if the path of the
process is. -/
theorem continuous_stoppedProcess_indicator {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : Continuous fun t => Y t ω) :
    Continuous fun t => stoppedProcess (fun i => {ω' | ⊥ < τ ω'}.indicator (Y i)) τ t ω := by
  have hZ : Continuous fun t => {ω' | ⊥ < τ ω'}.indicator (Y t) ω := by
    by_cases hω : ω ∈ {ω' | ⊥ < τ ω'}
    · simpa only [Set.indicator_of_mem hω] using h
    · simpa only [Set.indicator_of_notMem hω] using continuous_const
  simp only [stoppedProcess]
  rcases eq_or_ne (τ ω) ⊤ with hτ | hτ
  · simp only [hτ, le_top, min_eq_left]
    exact hZ
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hτ
    have e : ∀ t : ℝ≥0, (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min t c := fun t => by
      rw [← WithTop.coe_min]
      rfl
    simp only [← hc, e]
    exact hZ.comp (continuous_id.min continuous_const)

/-- The local martingale property passes to a larger filtration `ℱ₂` for an a.s. continuous process, if every martingale for
`ℱ` with a.s. continuous paths is one for `ℱ₂`. -/
theorem locally_martingale_of_le {ℱ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ ℱ₂)
    (hmart : ∀ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P → (∀ᵐ ω ∂P, Continuous fun t => M t ω) → Martingale M ℱ₂ P)
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) (h : Locally (fun Y => Martingale Y ℱ P) ℱ Y P) :
    Locally (fun Y => Martingale Y ℱ₂ P) ℱ₂ Y P := by
  obtain ⟨τ, hτ, hτm⟩ := h
  refine ⟨τ, isLocalizingSequence_of_le hle hτ, fun n => hmart _ (hτm n) ?_⟩
  filter_upwards [hY] with ω hω using continuous_stoppedProcess_indicator hω

/-- A continuous local martingale for `ℱ` is one for `ℱ₂` (under the hypothesis of `locally_martingale_of_le`), and so is any
process indistinguishable from it. -/
theorem isContLocalMartingale_of_le {ℱ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ ℱ₂)
    (hmart : ∀ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P → (∀ᵐ ω ∂P, Continuous fun t => M t ω) → Martingale M ℱ₂ P)
    {X X' : ℝ≥0 → Ω → ℝ} (hXX' : ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) (hX : QD.IsContLocalMartingale P ℱ X) :
    QD.IsContLocalMartingale P ℱ₂ X' := by
  obtain ⟨hc, Y, hXY, hY⟩ := hX
  have hc' : ∀ᵐ ω ∂P, Continuous fun t => X' t ω := by
    filter_upwards [hc, hXX'] with ω h1 h2
    have e : (fun t => X' t ω) = fun t => X t ω := funext h2
    rw [e]
    exact h1
  have hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := by
    filter_upwards [hc, hXY] with ω h1 h2
    have e : (fun t => Y t ω) = fun t => X t ω := funext fun t => (h2 t).symm
    rw [e]
    exact h1
  refine ⟨hc', Y, ?_, locally_martingale_of_le hle hmart hYc hY⟩
  filter_upwards [hXX', hXY] with ω h1 h2 t
  rw [h1, h2]

variable {κ E : Type*}

/-- The real Itô integral for `ℱ` is the real Itô integral for `ℱ₂` (under the hypothesis of `locally_martingale_of_le`), against
any family `W'` almost surely equal to `W`. -/
theorem isItoIntegralReal_of_le [Fintype κ] {ℱ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ ℱ₂)
    (hmart : ∀ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P → (∀ᵐ ω ∂P, Continuous fun t => M t ω) → Martingale M ℱ₂ P)
    {W W' : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) {b : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : QD.IsItoIntegralReal P ℱ W b I) : QD.IsItoIntegralReal P ℱ₂ W' b I := by
  obtain ⟨hb, hbi, hI, hI0, h1, h2, h3⟩ := h
  refine ⟨fun i t => (hb i t).mono ?_, hbi, fun t => (hI t).mono (hle t), hI0,
    isContLocalMartingale_of_le hle hmart (ae_of_all _ fun _ _ => rfl) h1,
    isContLocalMartingale_of_le hle hmart (ae_of_all _ fun _ _ => rfl) h2,
    fun i => isContLocalMartingale_of_le hle hmart ?_ (h3 i)⟩
  · exact sup_le_sup_left (MeasurableSpace.comap_mono (hle t)) _
  · filter_upwards [hW] with ω h t
    rw [h]

/-- The Itô integral for `ℱ` is the Itô integral for `ℱ₂` (under the hypothesis of `locally_martingale_of_le`), against any
family `W'` almost surely equal to `W`. -/
theorem isItoIntegral_of_le [Fintype κ] [AddCommGroup E] [Module ℝ E] {ℱ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ ≤ ℱ₂)
    (hmart : ∀ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P → (∀ᵐ ω ∂P, Continuous fun t => M t ω) → Martingale M ℱ₂ P)
    {W W' : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : QD.IsItoIntegral P ℱ W B I) : QD.IsItoIntegral P ℱ₂ W' B I :=
  fun ℓ => isItoIntegralReal_of_le hle hmart hW (h ℓ)

/-- **Transfer to the null-set augmentation.** With `ℱN t = ℱ t ⊔ σ{P-null measurable sets}`, the Itô integral for `ℱ` against
`W` is the Itô integral for `ℱN` against any `W'` almost surely equal to `W` (`P` finite). -/
theorem isItoIntegral_augment [IsFiniteMeasure P] [Fintype κ] [AddCommGroup E] [Module ℝ E] {ℱ ℱN : Filtration ℝ≥0 mΩ}
    (hN : ∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0})
    {W W' : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : QD.IsItoIntegral P ℱ W B I) : QD.IsItoIntegral P ℱN W' B I :=
  isItoIntegral_of_le (le_augment hN) (fun _ hM _ => martingale_augment hN hM) hW h

/-- **Transfer to the right-continuation.** The Itô integral for `G` against `W` is the Itô integral for `G₊` against any `W'`
almost surely equal to `W` (`P` finite). -/
theorem isItoIntegral_rightCont [IsFiniteMeasure P] [Fintype κ] [AddCommGroup E] [Module ℝ E] {G : Filtration ℝ≥0 mΩ}
    {W W' : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : QD.IsItoIntegral P G W B I) : QD.IsItoIntegral P G.rightCont W' B I :=
  isItoIntegral_of_le G.le_rightCont (fun _ hM hc => martingale_rightCont hM hc) hW h

/-- **Transfer to the right-continuous null-set augmentation** `(ℱN)₊`, `ℱN t = ℱ t ⊔ σ{P-null measurable sets}`: the Itô
integral for `ℱ` against `W` is the Itô integral for `(ℱN)₊` against any `W'` almost surely equal to `W` (`P` finite). -/
theorem isItoIntegral_augment_rightCont [IsFiniteMeasure P] [Fintype κ] [AddCommGroup E] [Module ℝ E]
    {ℱ ℱN : Filtration ℝ≥0 mΩ}
    (hN : ∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0})
    {W W' : κ → ℝ≥0 → Ω → ℝ} (hW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : QD.IsItoIntegral P ℱ W B I) : QD.IsItoIntegral P ℱN.rightCont W' B I :=
  isItoIntegral_rightCont (ae_of_all _ fun _ _ _ => rfl) (isItoIntegral_augment hN hW h)

end QD.Lib.ItoTransfer
