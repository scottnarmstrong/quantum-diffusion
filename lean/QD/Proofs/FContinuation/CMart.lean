module

public import QD.Lib.RegularStop
public import QD.Lib.FamilyVariance
public import QD.Lib.TimeIntegral
public import QD.Lib.Walk
public import QD.Lib.ItoTools
public import QD.Lib.BranchRegularity.Branch
public import QD.Statements.M2.M2Maximal
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.FContinuation.Stop

/-!
# Proposition 11.5, part (c): the maximal inequality on the event

Source: ("Lemma 6.6 bounds the noise integral by `C √w` times the square root of the first
bound except on an event of probability at most `C n³ e^{-cw}`"), with "the integrands are zero after `σ`". The bound on
the variance of the integrand is known only on the event, up to a time `T ≤ s_b` which is not a stopping time. The integrand is
progressive, so the time spent above the bound, `V_t = ∫_0^t 1{𝒱(B_s) > β} ds`, is continuous and adapted, and its exit from
`{0}` is a stopping time `ρ` of the regularized filtration (`ExitStopping`). Stopped at `ρ` and set to zero where the
bound fails (a null set of times for every path), the integrand has variance at most `β` everywhere; its integral is the stopped
integral (`ItoIntegralExists`, stopping, uniqueness and almost everywhere equal integrands), and Lemma 6.6 applies.
On the event `ρ ≥ T`, so the integral up to `T` is controlled (`maximal_on_event`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib.RegularStop

section Prog

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A process in a finite-dimensional space whose images under all linear functionals are progressive is progressive. -/
lemma progressive_of_dual {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] {X : ℝ≥0 → Ω → E}
    (h : ∀ ℓ : Module.Dual ℝ E, IsStronglyProgressive ℱ fun t ω => ℓ (X t ω)) : IsStronglyProgressive ℱ X := by
  intro t
  let b := Module.finBasis ℝ E
  have e : (fun p : Set.Iic t × Ω => X p.1 p.2) = fun p => ∑ k, (b.coord k (X p.1 p.2)) • b k := by
    funext p
    exact (b.sum_repr (X p.1 p.2)).symm
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (h (b.coord k) t).smul_const (b k)

/-- The paths of a progressive real process are measurable. -/
lemma measurable_section {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive ℱ X) (ω : Ω) : Measurable fun s => X s ω := by
  let f : ℕ → ℝ≥0 → ℝ := fun k s => X (min s k) ω
  have hf : ∀ k, Measurable (f k) := by
    intro k
    let := ℱ (k : ℝ≥0)
    have h1 : Measurable fun s : ℝ≥0 => ((⟨min s k, min_le_right _ _⟩ : Set.Iic (k : ℝ≥0)), ω) :=
      ((measurable_id.min measurable_const).subtype_mk).prodMk measurable_const
    exact (hX k).measurable.comp h1
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun s => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈(s : ℝ)⌉₊] with k hk
  have hsk : s ≤ (k : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  simp only [f, min_eq_left hsk]

end Prog

section Variance

variable {κ m n : Type} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma continuous_familyVariance : Continuous fun B : κ → Matrix m n ℂ => familyVariance B := by
  unfold familyVariance
  refine Continuous.max ?_ ?_
  · exact QD.Lib.BranchRegularity.continuous_matOpNorm.comp
      (continuous_finsetSum _ fun i _ => (continuous_apply i).matrix_mul (continuous_apply i).matrix_conjTranspose)
  · exact QD.Lib.BranchRegularity.continuous_matOpNorm.comp
      (continuous_finsetSum _ fun i _ => (continuous_apply i).matrix_conjTranspose.matrix_mul (continuous_apply i))

lemma familyVariance_zero : familyVariance (fun _ : κ => (0 : Matrix m n ℂ)) = 0 := by
  simp [familyVariance, matOpNorm]

/-- An entry of a member of the family is at most `𝒱(B)^{1/2}`. -/
lemma norm_entry_sq_le (B : κ → Matrix m n ℂ) (i : κ) (p : m) (q : n) : ‖B i p q‖ ^ 2 ≤ familyVariance B := by
  have hd : (∑ j, B j * (B j)ᴴ) p p = ((∑ j, ∑ q', ‖B j p q'‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h1 : ‖B i p q‖ ^ 2 ≤ ∑ j, ∑ q', ‖B j p q'‖ ^ 2 :=
    (Finset.single_le_sum (f := fun q' => ‖B i p q'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun j => ∑ q', ‖B j p q'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have h2 : ∑ j, ∑ q', ‖B j p q'‖ ^ 2 ≤ matOpNorm (∑ j, B j * (B j)ᴴ) := by
    have := QD.Lib.Walk.norm_entry_le_norm (∑ j, B j * (B j)ᴴ) p p
    rw [hd, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this
  exact h1.trans (h2.trans (le_max_left _ _))

end Variance

section Viol

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ m n : Type} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The indicator of the times at which the variance of the integrand exceeds `β`. -/
noncomputable def viol (β : ℝ) (B : κ → ℝ≥0 → Ω → Matrix m n ℂ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if β < familyVariance (fun i => B i t ω) then 1 else 0

/-- The time spent above `β` up to `t`. -/
noncomputable def violTime (β : ℝ) (B : κ → ℝ≥0 → Ω → Matrix m n ℂ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  timeIntegral (fun s => viol β B s ω) 0 t

variable {β : ℝ} {B : κ → ℝ≥0 → Ω → Matrix m n ℂ}

lemma progressive_viol (hB : ∀ i, IsStronglyProgressive ℱ (B i)) : IsStronglyProgressive ℱ (viol β B) := by
  intro t
  let := ℱ t
  have hF : Measurable fun p : Set.Iic t × Ω => fun i => B i p.1 p.2 :=
    Measurable.of_eval fun i => (hB i t).measurable
  have hV : Measurable fun p : Set.Iic t × Ω => familyVariance fun i => B i p.1 p.2 :=
    continuous_familyVariance.measurable.comp hF
  exact (Measurable.ite (measurableSet_lt measurable_const hV) measurable_const measurable_const).stronglyMeasurable

lemma viol_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ viol β B t ω := by
  unfold viol
  split_ifs <;> norm_num

lemma intervalIntegrable_viol (hB : ∀ i, IsStronglyProgressive ℱ (B i)) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => viol β B s.toNNReal ω) volume a b := by
  have hm : Measurable fun s : ℝ => viol β B s.toNNReal ω :=
    (measurable_section (progressive_viol hB) ω).comp measurable_real_toNNReal
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  change ‖viol β B s.toNNReal ω‖ ≤ 1
  rw [Real.norm_of_nonneg (viol_nonneg _ _)]
  unfold viol
  split_ifs <;> norm_num

lemma continuous_violTime (hB : ∀ i, IsStronglyProgressive ℱ (B i)) (ω : Ω) :
    Continuous fun t => violTime β B t ω := by
  have h := intervalIntegral.continuous_primitive (μ := volume) (intervalIntegrable_viol (β := β) hB ω) 0
  exact h.comp NNReal.continuous_coe

lemma violTime_eq_zero {t : ℝ≥0} {ω : Ω} (h : ∀ s, s ≤ t → viol β B s ω = 0) : violTime β B t ω = 0 := by
  unfold violTime timeIntegral
  rw [NNReal.coe_zero]
  refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le t.coe_nonneg] at hs
  exact h _ (Real.toNNReal_le_iff_le_coe.2 hs.2)

lemma viol_of_le {sa : ℝ≥0} (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0) (hβ : 0 ≤ β) {t : ℝ≥0} (ht : t ≤ sa) (ω : Ω) :
    viol β B t ω = 0 := by
  unfold viol
  have e : (fun i => B i t ω) = fun _ => 0 := funext fun i => hB0 i t ω ht
  rw [e, familyVariance_zero]
  simp [not_lt.2 hβ]

variable {sa sb : ℝ≥0}

/-- At the exit from `{0}` no time has been spent above `β`. -/
lemma violTime_exit (hB : ∀ i, IsStronglyProgressive ℱ (B i)) (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0) (hβ : 0 ≤ β)
    (hab : sa ≤ sb) (ω : Ω) : violTime β B (exitNN sa sb (violTime β B) (Iic 0) ω) ω = 0 := by
  set ρ := exitNN sa sb (violTime β B) (Iic 0) ω with hρ
  refine le_antisymm ?_ (intervalIntegral.integral_nonneg (by rw [NNReal.coe_zero]; exact ρ.coe_nonneg)
    fun s _ => viol_nonneg _ _)
  rcases (exitNN_mem (violTime β B) (Iic 0) ω hab).1.lt_or_eq with hlt | heq
  · have h := mem_of_forall_lt (f := fun t => violTime β B t ω) isClosed_Iic hlt
      (continuous_violTime hB ω).continuousWithinAt fun u hu hu' => mem_of_lt_exitNN hab hu hu'
    exact h
  · rw [hρ, ← heq]
    exact (violTime_eq_zero fun s hs => viol_of_le hB0 hβ hs ω).le

/-- Before the exit, the variance is at most `β` at almost every time. -/
lemma ae_viol_zero (hB : ∀ i, IsStronglyProgressive ℱ (B i)) (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0) (hβ : 0 ≤ β)
    (hab : sa ≤ sb) (ω : Ω) :
    ∀ᵐ s : ℝ ∂volume, 0 ≤ s → s.toNNReal ≤ exitNN sa sb (violTime β B) (Iic 0) ω → viol β B s.toNNReal ω = 0 := by
  set ρ := exitNN sa sb (violTime β B) (Iic 0) ω with hρ
  have h0 := violTime_exit hB hB0 hβ hab ω
  rw [← hρ] at h0
  unfold violTime timeIntegral at h0
  rw [NNReal.coe_zero] at h0
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s => viol_nonneg _ _)
    (intervalIntegrable_viol hB ω 0 ρ)).1 h0
  have hae' := (ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).1 hae
  filter_upwards [hae'] with s hs hs0 hsρ
  rcases hs0.lt_or_eq with hpos | hz
  · exact hs (Or.inl ⟨hpos, Real.toNNReal_le_iff_le_coe.1 hsρ⟩)
  · rw [← hz, Real.toNNReal_zero]
    exact viol_of_le hB0 hβ (bot_le (a := sa)) ω

/-- The exit is not before a time up to which the variance is at most `β`. -/
lemma le_exit (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0) (hβ : 0 ≤ β) (hab : sa ≤ sb) {ω : Ω} {T : ℝ≥0} (hT : T ≤ sb)
    (hE : ∀ t, sa < t → t ≤ T → familyVariance (fun i => B i t ω) ≤ β) :
    T ≤ exitNN sa sb (violTime β B) (Iic 0) ω := by
  refine le_exitNN hab hT fun t _ htT => ?_
  refine (violTime_eq_zero fun s hs => ?_).le
  rcases le_or_gt s sa with h | h
  · exact viol_of_le hB0 hβ h ω
  · unfold viol
    simp [not_lt.2 (hE s h (hs.trans htT))]

end Viol

section Main

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ m n : Type} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The maximal inequality on the event.** `I` is the Itô integral (for `ℱ` and `W`) of an integrand vanishing up to `s_a`;
`W'` is a Brownian family of the regularized filtration almost surely equal to `W`. On `E`, the variance of the integrand is at
most `β` on `(s_a, T]`, `T ≤ s_b`. Then, given `𝔉_{s_a}`, `‖I‖` exceeds `u` on `[s_a, T]` on `E` with probability at most
`(n₁ + n₂) exp(-u²/(2v₀))`, `v₀ ≥ β (s_b - s_a)`. -/
theorem maximal_on_event (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    {P : Measure Ω} {W W' : κ → ℝ≥0 → Ω → ℝ} (hW₂ : IsBrownianFamily P (filt₂ P ℱ) W')
    (hWW : ∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω)
    {B : κ → ℝ≥0 → Ω → Matrix m n ℂ} {I : ℝ≥0 → Ω → Matrix m n ℂ} (hI : IsItoIntegral P ℱ W B I)
    {sa sb : ℝ≥0} (hab : sa ≤ sb) (hB0 : ∀ i t ω, t ≤ sa → B i t ω = 0)
    {β v₀ u : ℝ} (hβ : 0 ≤ β) (hv : β * ((sb : ℝ) - sa) ≤ v₀) (hv0 : 0 < v₀) (hu : 0 < u)
    (E : Set Ω) (T : Ω → ℝ≥0) (hT : ∀ ω ∈ E, T ω ≤ sb)
    (hE : ∀ ω ∈ E, ∀ t, sa < t → t ≤ T ω → familyVariance (fun i => B i t ω) ≤ β)
    (A : Set Ω) (hA : MeasurableSet[filt₂ P ℱ sa] A) :
    P (A ∩ E ∩ {ω | ∃ t, sa ≤ t ∧ t ≤ T ω ∧ u < ‖I t ω‖}) ≤
      ENNReal.ofReal ((Fintype.card m + Fintype.card n : ℝ) * Real.exp (-(u ^ 2) / (2 * v₀))) * P A := by
  classical
  have : IsProbabilityMeasure P := hW₂.1
  set ℱ₂ := filt₂ P ℱ with hℱ₂
  have hI₂ : IsItoIntegral P ℱ₂ W' B I := isItoIntegral_filt₂ hWW hI
  obtain ⟨hex1, huniq, hae, hlin, hstop⟩ := hIE Ω mΩ P ℱ₂ κ W' hW₂ (m → n → ℂ)
  have hBp : ∀ i, IsStronglyProgressive ℱ₂ (B i) := fun i =>
    progressive_of_dual (E := Matrix m n ℂ) fun ℓ => (hI₂ ℓ).1 i
  -- the stop: the exit of the time spent above `β` from `{0}`
  have hVm : ∀ t, Measurable[ℱ₂ t] (violTime β B t) := fun t =>
    ((QD.Lib.TimeIntegral.stronglyAdapted_timeIntegral (progressive_viol (β := β) hBp)) t).measurable
  set ρ : Ω → ℝ≥0 := exitNN sa sb (violTime β B) (Iic 0) with hρdef
  have hρ : IsStoppingTime ℱ₂ (fun ω => (ρ ω : WithTop ℝ≥0)) :=
    isStoppingTime_exitNN hex hab (violTime β B) hVm
      (fun ω t _ _ => (continuous_violTime hBp ω).continuousAt.continuousWithinAt) isClosed_Iic
  -- the stopped integral
  obtain ⟨J, hJ, hJeq⟩ := hstop (fun i t ω => (B i t ω : m → n → ℂ)) (fun t ω => (I t ω : m → n → ℂ))
    (fun ω => (ρ ω : WithTop ℝ≥0)) hρ hI₂
  -- the integrand stopped and set to zero where the variance exceeds `β`
  let Bc : κ → ℝ≥0 → Ω → Matrix m n ℂ := fun i t ω =>
    if (t : WithTop ℝ≥0) ≤ (ρ ω : WithTop ℝ≥0) ∧ familyVariance (fun j => B j t ω) ≤ β then B i t ω else 0
  have hBcv : ∀ t ω, familyVariance (fun i => Bc i t ω) ≤ β := by
    intro t ω
    by_cases h : (t : WithTop ℝ≥0) ≤ (ρ ω : WithTop ℝ≥0) ∧ familyVariance (fun j => B j t ω) ≤ β
    · have e : (fun i => Bc i t ω) = fun i => B i t ω := funext fun i => by simp only [Bc, h, and_self, ↓reduceIte]
      rw [e]
      exact h.2
    · have e : (fun i => Bc i t ω) = fun _ => 0 := funext fun i => by simp only [Bc, h, ↓reduceIte]
      rw [e, familyVariance_zero]
      exact hβ
  have hBcp : ∀ i, IsStronglyProgressive ℱ₂ (fun t ω => (Bc i t ω : m → n → ℂ)) := by
    intro i t
    let := ℱ₂ t
    have hF : Measurable fun p : Set.Iic t × Ω => fun j => B j p.1 p.2 :=
      Measurable.of_eval fun j => (hBp j t).measurable
    have hS : MeasurableSet {p : Set.Iic t × Ω |
        ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ (ρ p.2 : WithTop ℝ≥0) ∧ familyVariance (fun j => B j p.1 p.2) ≤ β} :=
      (QD.Lib.ItoTools.measurableSet_le_stoppingTime hρ t).inter
        (measurableSet_le (continuous_familyVariance.measurable.comp hF) measurable_const)
    exact (Measurable.ite hS (hBp i t).measurable measurable_const).stronglyMeasurable
  have hBcb : ∀ i t ω, @norm (m → n → ℂ) _ (Bc i t ω) ^ 2 ≤ β := by
    intro i t ω
    have hle : @norm (m → n → ℂ) _ (Bc i t ω) ≤ √β := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg β)).2 fun p => ?_
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg β)).2 fun q => ?_
      exact Real.le_sqrt_of_sq_le ((norm_entry_sq_le (fun j => Bc j t ω) i p q).trans (hBcv t ω))
    calc @norm (m → n → ℂ) _ (Bc i t ω) ^ 2 ≤ √β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = β := Real.sq_sqrt hβ
  have hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ => @norm (m → n → ℂ) _ (Bc i s.toNNReal ω) ^ 2) volume 0 t := by
    refine ae_of_all _ fun ω i t => ?_
    have hg : IsStronglyProgressive ℱ₂ fun t ω => @norm (m → n → ℂ) _ (Bc i t ω) ^ 2 := fun t' =>
      ((continuous_pow 2).comp (continuous_norm (E := m → n → ℂ))).comp_stronglyMeasurable (hBcp i t')
    have hm : Measurable fun s : ℝ => @norm (m → n → ℂ) _ (Bc i s.toNNReal ω) ^ 2 :=
      (measurable_section hg ω).comp measurable_real_toNNReal
    refine (intervalIntegrable_const (c := β)).mono_fun' hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    change ‖@norm (m → n → ℂ) _ (Bc i s.toNNReal ω) ^ 2‖ ≤ β
    rw [Real.norm_of_nonneg (by positivity)]
    exact hBcb i _ ω
  obtain ⟨Ic, hIc⟩ := hex1 (fun i t ω => (Bc i t ω : m → n → ℂ)) hBcp hint
  -- the two integrands agree at almost every time, for every path
  have hJI := hae _ _ J Ic (ae_of_all _ fun ω i => by
      filter_upwards [ae_viol_zero (β := β) hBp hB0 hβ hab ω] with s hs hs0
      by_cases hsρ : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (ρ ω : WithTop ℝ≥0)
      · have hv := hs hs0 (WithTop.coe_le_coe.1 hsρ)
        have hfv : familyVariance (fun j => B j s.toNNReal ω) ≤ β := by
          by_contra h
          unfold viol at hv
          simp only [not_le.1 h, ↓reduceIte] at hv
          exact one_ne_zero hv
        simp only [Bc, Set.indicator, Set.mem_ofPred_eq, hsρ, hfv, and_self, ↓reduceIte]
        rfl
      · simp only [Bc, Set.indicator, Set.mem_ofPred_eq, hsρ, false_and, ↓reduceIte]
        rfl) hJ hIc
  -- the integral vanishes at `s_a`
  obtain ⟨J₀, hJ₀, hJ₀eq⟩ := hstop (fun i t ω => (B i t ω : m → n → ℂ)) (fun t ω => (I t ω : m → n → ℂ))
    (fun _ => ((sa : ℝ≥0) : WithTop ℝ≥0)) (isStoppingTime_const ℱ₂ sa) hI₂
  have hZ : IsItoIntegral P ℱ₂ W' (fun _ _ _ => (0 : m → n → ℂ)) (fun _ _ => 0) := by
    obtain ⟨V, hV⟩ := QD.Lib.ItoTools.exists_version hW₂
    have h := QD.Lib.ItoTools.isItoIntegral_const (E := m → n → ℂ) hW₂ hV (fun _ => 0)
    simpa using h
  have hJ₀' : IsItoIntegral P ℱ₂ W' (fun _ _ _ => (0 : m → n → ℂ)) J₀ := by
    intro ℓ
    have h := hJ₀ ℓ
    convert h using 3 with j t ω
    funext ω
    refine congrArg ℓ ?_
    by_cases ht : t ≤ sa
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ↓reduceIte]
      exact (hB0 j t ω ht).symm
    · simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, ht, ↓reduceIte]
  have h0 := huniq _ J₀ _ hJ₀' hZ
  -- the maximal inequality for the truncated integrand
  let IcM : ℝ≥0 → Ω → Matrix m n ℂ := Ic
  have hM := hmax Ω mΩ P ℱ₂ κ W' hW₂ m n Bc IcM hIc sa sb (fun _ _ => β) (fun _ => v₀) hab
    (fun _ => measurable_const) measurable_const (fun _ => hv0)
    (ae_of_all _ fun ω => ⟨intervalIntegrable_const, by
      simp only [timeIntegral, intervalIntegral.integral_const, smul_eq_mul]
      linarith, fun s _ _ => hBcv s ω⟩) (fun _ => u) measurable_const (fun _ => hu) A hA
  rw [setLIntegral_const] at hM
  refine le_trans (measure_mono_ae ?_) hM
  filter_upwards [hJeq, hJI, hJ₀eq, h0] with ω h1 h2 h3 h4
  rintro ⟨⟨hωA, hωE⟩, t, hst, htT, hlt⟩
  refine ⟨hωA, ?_⟩
  have hTρ : T ω ≤ ρ ω := le_exit hB0 hβ hab (hT ω hωE) (hE ω hωE)
  have hIt : IcM t ω = I t ω := by
    change Ic t ω = I t ω
    rw [← h2 t, h1 t]
    exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 (htT.trans hTρ))
  have hIsa : IcM sa ω = 0 := by
    have e1 : IcM sa ω = I sa ω := by
      change Ic sa ω = I sa ω
      rw [← h2 sa, h1 sa]
      exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 (hst.trans (htT.trans hTρ)))
    have e2 : I sa ω = J₀ sa ω := by
      rw [h3 sa]
      simp only [stoppedProcess, min_self]
      rfl
    rw [e1, e2, h4 sa]
    rfl
  change ENNReal.ofReal u ≤ ⨆ s ∈ Icc sa sb, ‖IcM s ω - IcM sa ω‖ₑ
  refine le_trans ?_ (le_iSup₂ (f := fun s (_ : s ∈ Icc sa sb) => ‖IcM s ω - IcM sa ω‖ₑ) t
    ⟨hst, htT.trans (hT ω hωE)⟩)
  rw [hIsa, sub_zero, hIt, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hlt.le

end Main

end QD.FContinuation
