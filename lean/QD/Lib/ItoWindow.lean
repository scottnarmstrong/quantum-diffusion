module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.ItoTools
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Library: Itô integrals on a stopped window

Tools for the increments up to a stopping time `σ` from a deterministic start `s_in` (`QD.M3.IsGroupIncrement`, §7.1, 545:
"Extend the integrands by zero after the stopping time"):

* **Versions.** An adapted process indistinguishable from an Itô integral is one (`isItoIntegral_of_indistinguishable`); the
  integrand may be changed at a Lebesgue-null set of times on almost every path (`isItoIntegral_congr_ae_time`).
* **The two cuts.** The cuts `s_in < t ≤ σ` and `s_in ≤ t ≤ σ` differ only at the time `s_in` (`isItoIntegral_open_cut`).
* **The window integral.** `∫_{s_in}^t 1_{u ≤ σ} f = ∫_{s_in}^{t ∧ σ} f` (`timeIntegral_window`).
* **The progressive cut.** An adapted process, continuous on `[s_in, σ]`, is progressive once cut to that interval
  (`isStronglyProgressive_cut`), and so is a measurable function of it (`isStronglyProgressive_cut_comp`); the time integral of a
  progressive process is adapted (`measurable_intervalIntegral`).
* **Constant after the stop.** The Itô integral of an integrand vanishing after a stopping time `τ` is the stopped integral, by the
  stopping and uniqueness clauses of `ItoIntegralExists` (`ae_eq_stoppedProcess`, `ae_eq_min`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace QD.Lib.ItoWindow

/-! ### Versions -/

section Versions

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- A continuous local martingale changed on a null set of paths is one. -/
lemma isContLocalMartingale_of_ae {X X' : ℝ≥0 → Ω → ℝ} (h : IsContLocalMartingale P ℱ X)
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) : IsContLocalMartingale P ℱ X' := by
  obtain ⟨hc, Y, hY, hm⟩ := h
  refine ⟨?_, Y, ?_, hm⟩
  · filter_upwards [hc, hX] with ω h1 h2
    exact (funext h2 : (fun t => X t ω) = fun t => X' t ω) ▸ h1
  · filter_upwards [hY, hX] with ω h1 h2 t
    rw [← h2 t, h1 t]

/-- **Changing an Itô integral on a null set.** An adapted process indistinguishable from an Itô integral is an Itô integral of
the same integrand. -/
lemma isItoIntegral_of_indistinguishable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : κ → ℝ≥0 → Ω → E} {I I' : ℝ≥0 → Ω → E} (h : IsItoIntegral P ℱ W B I) (had : StronglyAdapted ℱ I')
    (hI : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω) : IsItoIntegral P ℱ W B I' := by
  intro ℓ
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h ℓ
  have hℓ : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  refine ⟨h1, h2, fun t => hℓ.comp_stronglyMeasurable (had t), ?_, isContLocalMartingale_of_ae h5 ?_,
    isContLocalMartingale_of_ae h6 ?_, fun i => isContLocalMartingale_of_ae (h7 i) ?_⟩
  · filter_upwards [h4, hI] with ω h0 hω
    simpa only [hω 0] using h0
  all_goals
    filter_upwards [hI] with ω hω t
    simp only [hω t]

/-- Two time integrals from `0` agree if the integrands agree at almost every positive time. -/
lemma timeIntegral_zero_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ≥0 → F}
    (h : ∀ᵐ s : ℝ, 0 ≤ s → f s.toNNReal = f' s.toNNReal) (t : ℝ≥0) : timeIntegral f 0 t = timeIntegral f' 0 t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h] with s hs hmem
  rw [Set.uIoc_of_le (by simp)] at hmem
  exact hs (by simpa using hmem.1.le)

/-- **The integrand at a null set of times.** An Itô integral of `B` is one of every progressive integrand which agrees with `B`,
on almost every path, at almost every time. -/
lemma isItoIntegral_congr_ae_time [AddCommGroup E] [Module ℝ E] {B B' : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E}
    (h : IsItoIntegral P ℱ W B I) (hprog : ∀ (ℓ : Module.Dual ℝ E) i, IsStronglyProgressive ℱ fun t ω => ℓ (B' i t ω))
    (heq : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ, 0 ≤ s → B i s.toNNReal ω = B' i s.toNNReal ω) : IsItoIntegral P ℱ W B' I := by
  intro ℓ
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := h ℓ
  have hall : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, 0 ≤ s → ∀ i, B i s.toNNReal ω = B' i s.toNNReal ω := by
    filter_upwards [heq] with ω hω
    filter_upwards [ae_all_iff.2 hω] with s hs h0 i
    exact hs i h0
  refine ⟨hprog ℓ, ?_, h3, h4, h5, isContLocalMartingale_of_ae h6 ?_, fun i => isContLocalMartingale_of_ae (h7 i) ?_⟩
  · filter_upwards [h2, heq] with ω h1 hω i t
    refine (intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 (h1 i t)).congr_fun_ae ?_))
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [hω i] with s hs hmem
    rw [Set.uIoc_of_le (by simp)] at hmem
    simp only [hs (by simpa using hmem.1.le)]
  · filter_upwards [hall] with ω hω t
    rw [timeIntegral_zero_congr (f' := fun s => ∑ i, ℓ (B' i s ω) ^ 2) ?_ t]
    filter_upwards [hω] with s hs h0
    simp only [hs h0]
  · filter_upwards [hall] with ω hω t
    rw [timeIntegral_zero_congr (f' := fun s => ℓ (B' i s ω)) ?_ t]
    filter_upwards [hω] with s hs h0
    simp only [hs h0 i]

end Versions

/-! ### The window integral -/

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_a^t 1_{s ≤ c} f = ∫_a^{t ∧ c} f` for `a ≤ c` and `a ≤ t` (no integrability needed). -/
lemma intervalIntegral_window {a c t : ℝ} (hac : a ≤ c) (hat : a ≤ t) (f : ℝ → E) :
    ∫ s in a..t, (if s ≤ c then f s else 0) = ∫ s in a..min t c, f s := by
  have e : (fun s => if s ≤ c then f s else 0) = (Set.Iic c).indicator f := by
    funext s
    simp only [Set.indicator, Set.mem_Iic]
  rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le (le_min hat hac), e,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm,
    Set.Ioc_inter_Iic]

/-- **The window integral.** `∫_a^t 1_{u ≤ c} f(u) du = ∫_a^{t ∧ c} f(u) du` for times `a ≤ c`, `a ≤ t` in `ℝ≥0`. -/
lemma timeIntegral_window {a c t : ℝ≥0} (hac : a ≤ c) (hat : a ≤ t) (f : ℝ≥0 → E) :
    timeIntegral (fun u => if u ≤ c then f u else 0) a t = timeIntegral f a (min t c) := by
  unfold timeIntegral
  rw [NNReal.coe_min, ← intervalIntegral_window (NNReal.coe_le_coe.2 hac) (NNReal.coe_le_coe.2 hat)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hat)] at hs
  have h0 : 0 ≤ s := a.coe_nonneg.trans hs.1
  simp only [Real.toNNReal_le_iff_le_coe]

omit [NormedSpace ℝ E] in
/-- A function continuous on `[s_in, T]` and cut to `(s_in, T]` is integrable on every `[0, t]`. -/
lemma intervalIntegrable_cut {sIn T : ℝ≥0} {f : ℝ≥0 → E} (hf : ContinuousOn f (Set.Icc sIn T)) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => if sIn < s.toNNReal ∧ s.toNNReal ≤ T then f s.toNNReal else 0) volume 0 t := by
  have hc : ContinuousOn (fun s : ℝ => f s.toNNReal) (Set.Icc (sIn : ℝ) T) :=
    hf.comp continuous_real_toNNReal.continuousOn fun s hs =>
      ⟨NNReal.le_toNNReal_of_coe_le hs.1, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
  have hi : Integrable ((Set.Icc (sIn : ℝ) T).indicator fun s => f s.toNNReal) :=
    (integrable_indicator_iff measurableSet_Icc).2 (hc.integrableOn_compact isCompact_Icc)
  refine intervalIntegrable_iff.2 (hi.integrableOn.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_))
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (sIn : ℝ))] with s hs hmem
  rw [Set.uIoc_of_le (by simp)] at hmem
  have h0 : 0 ≤ s := hmem.1.le
  have hne : (sIn : ℝ) ≠ s := fun h => hs (h ▸ rfl)
  have hiff : s ∈ Set.Icc (sIn : ℝ) T ↔ sIn < s.toNNReal ∧ s.toNNReal ≤ T := by
    rw [Set.mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal s h0, hne.le_iff_lt]
  by_cases h : s ∈ Set.Icc (sIn : ℝ) T
  · rw [Set.indicator_of_mem h, ite_eq_left (hiff.1 h)]
  · rw [Set.indicator_of_notMem h, ite_eq_right (mt hiff.2 h)]

end Window

/-! ### The progressive cut -/

section Cut

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The dyadic time `⌊s 2ⁿ⌋ / 2ⁿ ≤ s`. -/
noncomputable def dyadic (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

lemma dyadic_le (n : ℕ) (s : ℝ≥0) : dyadic n s ≤ s := by
  rw [← NNReal.coe_le_coe, dyadic, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma tendsto_dyadic (s : ℝ≥0) : Tendsto (fun n => dyadic n s) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  simp only [dyadic, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  exact (tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The live set `{(t, ω) : s_in ≤ t ≤ σ(ω)}` is progressive. -/
lemma measurableSet_cut {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)) (sIn i : ℝ≥0) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ i)]
      {p : Set.Iic i × Ω | sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2} := by
  have h := QD.Lib.ItoTools.measurableSet_le_stoppingTime hσ i
  simp only [WithTop.coe_le_coe] at h
  let := ℱ i
  exact (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)).inter h

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [BorelSpace E] in
/-- The dyadic approximation from below, clamped to `[s_in, i]`, of a process known at the times `≥ s_in`, read on `[0, i]`, is
measurable for `ℱ_i`. -/
lemma measurable_dyadic_cut {sIn i : ℝ≥0} (hi : sIn ≤ i) {u : ℝ≥0 → Ω → E}
    (hu : ∀ t, sIn ≤ t → Measurable[ℱ t] (u t)) (n : ℕ) :
    Measurable[Subtype.instMeasurableSpace.prod (ℱ i)]
      fun p : Set.Iic i × Ω => u (min i (max sIn (dyadic n p.1))) p.2 := by
  let := ℱ i
  let G : ℕ × Ω → E := fun q => u (min i (max sIn ((q.1 : ℝ≥0) / 2 ^ n))) q.2
  have hG : Measurable G := by
    refine measurable_from_prod_countable_right fun k => ?_
    have hk : sIn ≤ min i (max sIn ((k : ℝ≥0) / 2 ^ n)) := le_min hi (le_max_left _ _)
    exact (hu _ hk).mono (ℱ.mono (min_le_left _ _)) le_rfl
  have hidx : Measurable fun p : Set.Iic i × Ω => (⌊((p.1 : ℝ≥0) : ℝ) * 2 ^ n⌋₊, p.2) :=
    (Nat.measurable_floor.comp ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.mul_const _)).prodMk
      measurable_snd
  have e : (fun p : Set.Iic i × Ω => u (min i (max sIn (dyadic n p.1))) p.2) =
      G ∘ fun p : Set.Iic i × Ω => (⌊((p.1 : ℝ≥0) : ℝ) * 2 ^ n⌋₊, p.2) := by
    funext p
    simp only [Function.comp_apply, G, dyadic]
  rw [e]
  exact hG.comp hidx

/-- **The progressive cut.** A process known at every time `≥ s_in` whose paths are continuous on `[s_in, σ]` is progressive once
cut to `[s_in, σ]`, for a stopping time `σ`. -/
theorem isStronglyProgressive_cut [NormedSpace ℝ E] [FiniteDimensional ℝ E] {sIn : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0))
    {u : ℝ≥0 → Ω → E} (hu : ∀ t, sIn ≤ t → Measurable[ℱ t] (u t))
    (hc : ∀ ω, ContinuousOn (fun t => u t ω) (Set.Icc sIn (σ ω))) :
    IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then u t ω else 0 := by
  intro i
  by_cases hi : sIn ≤ i
  swap
  · convert stronglyMeasurable_const (b := (0 : E)) using 1
    funext p
    exact ite_eq_right fun h => hi (h.1.trans p.1.2)
  let := ℱ i
  have hS := measurableSet_cut hσ sIn i
  refine stronglyMeasurable_of_tendsto (f := fun n (p : Set.Iic i × Ω) =>
    if sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then u (min i (max sIn (dyadic n p.1))) p.2 else 0) atTop
    (fun n => (Measurable.ite hS (measurable_dyadic_cut hi hu n) measurable_const).stronglyMeasurable) ?_
  refine tendsto_pi_nhds.2 fun p => ?_
  by_cases hp : sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2
  · simp only [ite_eq_left hp]
    have hd : ∀ n, min i (max sIn (dyadic n p.1)) = max sIn (dyadic n p.1) := fun n =>
      min_eq_right (max_le hi ((dyadic_le n p.1).trans p.1.2))
    have hmem : ∀ n, max sIn (dyadic n p.1) ∈ Set.Icc sIn (σ p.2) := fun n =>
      ⟨le_max_left _ _, (max_le hp.1 (dyadic_le n p.1)).trans hp.2⟩
    have hlim : Tendsto (fun n => max sIn (dyadic n p.1)) atTop (𝓝[Set.Icc sIn (σ p.2)] (p.1 : ℝ≥0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hmem⟩
      simpa only [max_eq_right hp.1] using (tendsto_const_nhds (x := sIn)).max (tendsto_dyadic p.1)
    simp only [hd]
    exact ((hc p.2) _ ⟨hp.1, hp.2⟩).tendsto.comp hlim
  · simp only [ite_eq_right hp]
    exact tendsto_const_nhds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A measurable function of the time and of a process, read on `[s_in, σ]`, is progressive if the process cut to `[s_in, σ]`
is. -/
theorem isStronglyProgressive_cut_comp {sIn : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0))
    {u : ℝ≥0 → Ω → E} (hcut : IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then u t ω else 0)
    {Φ : ℝ≥0 × E → F} (hΦ : Measurable Φ) :
    IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then Φ (t, u t ω) else 0 := by
  intro i
  let := ℱ i
  have hS := measurableSet_cut hσ sIn i
  have h1 : Measurable fun p : Set.Iic i × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  have hc : Measurable fun p : Set.Iic i × Ω => if sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then u p.1 p.2 else 0 :=
    (hcut i).measurable
  have hm : Measurable fun p : Set.Iic i × Ω =>
      if sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then
        Φ ((p.1 : ℝ≥0), if sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2 then u p.1 p.2 else 0) else 0 :=
    Measurable.ite hS (hΦ.comp (h1.prodMk hc)) measurable_const
  convert hm.stronglyMeasurable using 1
  funext p
  by_cases hp : sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp]

end Cut

/-! ### The time integral of a progressive process -/

section Integral

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The time integral `∫_a^t f(s) ds` of a progressive process is known at time `t ≥ a`. -/
theorem measurable_intervalIntegral {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressive ℱ f) {a t : ℝ≥0}
    (hat : a ≤ t) : Measurable[ℱ t] fun ω => ∫ s in (a : ℝ)..t, f s.toNNReal ω := by
  let := ℱ t
  have hmap : Measurable fun q : ℝ × Ω => ((⟨min q.1.toNNReal t, min_le_right _ _⟩ : Set.Iic t), q.2) :=
    ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk.prodMk measurable_snd
  have hF : StronglyMeasurable fun q : ℝ × Ω => f (min q.1.toNNReal t) q.2 := (hf t).comp_measurable hmap
  have e : (fun ω => ∫ s in (a : ℝ)..t, f s.toNNReal ω) =
      fun ω => ∫ s, f (min s.toNNReal t) ω ∂(volume.restrict (Set.Ioc (a : ℝ) t)) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hat)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [e]
  exact hF.integral_prod_left'.measurable

end Integral

/-! ### Constant after the stop -/

section Stop

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Constant after the stop.** The Itô integral of an integrand which vanishes after a stopping time `τ` is indistinguishable from
the integral stopped at `τ` (clauses (5) stopping and (2) uniqueness of `ItoIntegralExists`). -/
theorem ae_eq_stoppedProcess (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (hI : IsItoIntegral P ℱ W B I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hB : ∀ i (t : ℝ≥0) ω, τ ω < t → B i t ω = 0) : ∀ᵐ ω ∂P, ∀ t, I t ω = stoppedProcess I τ t ω := by
  obtain ⟨-, huniq, -, -, hstop⟩ := hEx Ω mΩ P ℱ κ W hW E
  obtain ⟨J, hJ, hJeq⟩ := hstop B I τ hτ hI
  have e : (fun i (t : ℝ≥0) ω => {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (B i t) ω) = B := by
    funext i t ω
    by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
    · exact Set.indicator_of_mem (s := {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}) h _
    · rw [Set.indicator_of_notMem (s := {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}) h, hB i t ω (not_le.1 h)]
  rw [e] at hJ
  filter_upwards [huniq B I J hI hJ, hJeq] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- `ae_eq_stoppedProcess` for a stopping time with real values: `I_t = I_{t ∧ σ}`. -/
theorem ae_eq_min (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (hI : IsItoIntegral P ℱ W B I) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)) (hB : ∀ i (t : ℝ≥0) ω, σ ω < t → B i t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = I (min t (σ ω)) ω := by
  filter_upwards [ae_eq_stoppedProcess hEx hW hI hσ fun i t ω h => hB i t ω (WithTop.coe_lt_coe.1 h)] with ω hω t
  rw [hω t, stoppedProcess, ← WithTop.coe_min]
  rfl

end Stop

end QD.Lib.ItoWindow
