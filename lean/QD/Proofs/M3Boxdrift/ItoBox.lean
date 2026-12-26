module

public import QD.Proofs.M3Boxdrift.Quad
public import QD.Statements.Background.ItoFormula
public import QD.Lib.Ito
public import QD.Lib.PairIncrement

/-!
# Itô's formula for `(c - t) B(X_t, X_t)` up to a stopping time

Generic step of the proof of Lemma 7.9 ((7.35)). Given a progressive `X₀` with
`X₀ = X₀(s_in) + ∫ β dW + ∫ D` on `[s_in, σ]`, Itô's formula (`QD.ItoFormula.Stmt`) for `φ(u, A) = (c - u) B(A, A)` at
`(t, X₀ t)` gives the martingale `Mart` with integrand `1_{s_in < t ≤ σ} (c - t)(B(X₀, βᵢ) + B(βᵢ, X₀))` and the drift
`(c - s)(B(X₀, D) + B(D, X₀)) - B(X₀, X₀) + (c - s) ∑ᵢ B(βᵢ, βᵢ)`. The integrand is changed at the single time `s_in`
(`isItoIntegral_congr_off`): the time integrals do not see it.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace QD.M3Boxdrift

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- Almost every real time differs from a given one. -/
lemma ae_ne_time (t₀ : ℝ≥0) : ∀ᵐ r : ℝ ∂volume, r ≠ (t₀ : ℝ) := by
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]

/-- On `(0, t]`, a time differing from `t₀` as a real is a different nonnegative time. -/
lemma toNNReal_ne_of_mem {t₀ : ℝ≥0} {t r : ℝ} (hr : r ∈ Set.uIoc 0 t) (hne : r ≠ (t₀ : ℝ)) (ht : 0 ≤ t) :
    r.toNNReal ≠ t₀ := by
  rw [Set.uIoc_of_le ht] at hr
  intro h
  apply hne
  rw [← h, Real.coe_toNNReal _ hr.1.le]

/-- An Itô integral of `B` is one of every progressive integrand equal to `B` except at one time. -/
lemma isItoIntegral_congr_off {E : Type*} [AddCommGroup E] [Module ℝ E] {B B' : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (t₀ : ℝ≥0) (h : IsItoIntegral P ℱ W B I)
    (hprog : ∀ (ℓ : Module.Dual ℝ E) i, IsStronglyProgressive ℱ (fun t ω => ℓ (B' i t ω)))
    (heq : ∀ i t ω, t ≠ t₀ → B i t ω = B' i t ω) : IsItoIntegral P ℱ W B' I := by
  intro ℓ
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := h ℓ
  have mk : ∀ X X' : ℝ≥0 → Ω → ℝ, IsContLocalMartingale P ℱ X → (∀ t ω, X' t ω = X t ω) →
      IsContLocalMartingale P ℱ X' := by
    rintro X X' ⟨hc, Y, hY, hm⟩ hX
    refine ⟨?_, Y, ?_, hm⟩
    · filter_upwards [hc] with ω h1
      simpa only [hX] using h1
    · filter_upwards [hY] with ω h1 t
      rw [hX, h1]
  have hae : ∀ (F : ℝ≥0 → ℝ) (F' : ℝ≥0 → ℝ), (∀ t, t ≠ t₀ → F t = F' t) → ∀ t : ℝ≥0,
      ∀ᵐ r : ℝ ∂volume, r ∈ Set.uIoc (0 : ℝ) t → F r.toNNReal = F' r.toNNReal := by
    intro F F' hF t
    filter_upwards [ae_ne_time t₀] with r hr hmem
    exact hF _ (toNNReal_ne_of_mem hmem hr t.coe_nonneg)
  have hti : ∀ ω (t : ℝ≥0), timeIntegral (fun s => ∑ i, ℓ (B' i s ω) ^ 2) 0 t =
      timeIntegral (fun s => ∑ i, ℓ (B i s ω) ^ 2) 0 t := by
    intro ω t
    refine intervalIntegral.integral_congr_ae ?_
    simpa only [NNReal.coe_zero] using hae (fun s => ∑ i, ℓ (B' i s ω) ^ 2) (fun s => ∑ i, ℓ (B i s ω) ^ 2)
      (fun s hs => by simp only [heq _ s ω hs]) t
  have hti' : ∀ ω (t : ℝ≥0) i, timeIntegral (fun s => ℓ (B' i s ω)) 0 t = timeIntegral (fun s => ℓ (B i s ω)) 0 t := by
    intro ω t i
    refine intervalIntegral.integral_congr_ae ?_
    simpa only [NNReal.coe_zero] using hae (fun s => ℓ (B' i s ω)) (fun s => ℓ (B i s ω))
      (fun s hs => by simp only [heq _ s ω hs]) t
  refine ⟨hprog ℓ, ?_, h3, h4, h5, mk _ _ h6 ?_, fun i => mk _ _ (h7 i) ?_⟩
  · filter_upwards [h2] with ω h1 i t
    refine (h1 i t).congr_ae ?_
    have := hae (fun s => ℓ (B i s ω) ^ 2) (fun s => ℓ (B' i s ω) ^ 2) (fun s hs => by simp only [heq _ s ω hs]) t
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    simpa only [NNReal.coe_zero] using this
  · intro t ω
    simp only [hti]
  · intro t ω
    simp only [hti']

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Itô's formula for `(c - t) B(X₀ t, X₀ t)`** on `[s_in, σ]`. -/
theorem exists_ito_boxPhi (hIto : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ)
    (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hsσ : ∀ ω, sIn ≤ σ ω)
    {X₀ : ℝ≥0 → Ω → V} (hX₀ : IsStronglyProgressive ℱ X₀)
    {β : κ → ℝ≥0 → Ω → V} {N : ℝ≥0 → Ω → V} (hN : IsItoIntegral P ℱ W β N) (D : ℝ≥0 → Ω → V)
    (hdec : ∀ᵐ ω ∂P, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume sIn (σ ω) ∧
      ∀ t, sIn ≤ t → t ≤ σ ω → X₀ t ω = X₀ sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => D s ω) sIn t) :
    ∃ Mart : ℝ≥0 → Ω → ℝ,
      IsItoIntegral P ℱ W (fun i t ω => if sIn < t ∧ t ≤ σ ω then
        (c - t) * (B (X₀ t ω) (β i t ω) + B (β i t ω) (X₀ t ω)) else 0) Mart ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        (c - t) * B (X₀ t ω) (X₀ t ω) = (c - sIn) * B (X₀ sIn ω) (X₀ sIn ω) + (Mart t ω - Mart sIn ω) +
          timeIntegral (fun s => (c - s) * (B (X₀ s ω) (D s ω) + B (D s ω) (X₀ s ω)) - B (X₀ s ω) (X₀ s ω) +
            (c - s) * ∑ i, B (β i s ω) (β i s ω)) sIn t := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let Y : ℝ≥0 → Ω → ℝ × V := fun t ω => ((t : ℝ), X₀ t ω)
  have hY : IsStronglyProgressive ℱ Y := fun i =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hX₀ i)
  have hNY : IsItoIntegral P ℱ W (fun i s ω => ((0 : ℝ), β i s ω)) (fun t ω => ((0 : ℝ), N t ω)) :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inr ℝ ℝ V)
  let DY : ℝ≥0 → Ω → ℝ × V := fun t ω => if sIn ≤ t ∧ t ≤ σ ω then ((1 : ℝ), D t ω) else 0
  let L : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
  have hpair : ∀ {a b : ℝ} {ω : Ω}, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume a b →
      IntervalIntegrable (fun r : ℝ => ((1 : ℝ), D r.toNNReal ω)) volume a b := by
    intro a b ω hD
    have h1 : IntervalIntegrable (fun r : ℝ => L (D r.toNNReal ω)) volume a b :=
      ⟨L.integrable_comp hD.1, L.integrable_comp hD.2⟩
    have h2 := h1.add (intervalIntegrable_const (c := ((1 : ℝ), (0 : V))))
    refine h2.congr fun r _ => ?_
    simp [L]
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DY s.toNNReal ω) volume sIn t := by
    filter_upwards [hdec] with ω hω t
    have h := QD.Lib.PairIncrement.intervalIntegrable_live sIn (σ ω) (fun r : ℝ => ((1 : ℝ), D r.toNNReal ω))
      (fun _ => hpair hω.1) t
    refine h.congr fun r _ => ?_
    simp only [DY, Set.indicator, Set.mem_ofPred_eq]
  -- the time integral of `DY` on a live interval
  have hDY : ∀ ω, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume sIn (σ ω) → ∀ t, sIn ≤ t → t ≤ σ ω →
      timeIntegral (fun s => DY s ω) sIn t = ((t : ℝ) - sIn, timeIntegral (fun s => D s ω) sIn t) := by
    intro ω hD t h1 h2
    have hD' : IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume sIn t :=
      hD.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨NNReal.coe_le_coe.2 h1,
        NNReal.coe_le_coe.2 h2⟩)))
    have heq : timeIntegral (fun s => DY s ω) sIn t = ∫ r in (sIn : ℝ)..(t : ℝ), ((1 : ℝ), D r.toNNReal ω) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
      have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
      have ha : sIn ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
      have hb : r.toNNReal ≤ σ ω := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.2.trans (NNReal.coe_le_coe.2 h2)
      simp only [DY, ha, hb, and_self, ite_true]
    rw [heq]
    have hp := hpair hD'
    refine Prod.ext ?_ ?_
    · have h := (ContinuousLinearMap.fst ℝ ℝ V).intervalIntegral_comp_comm hp
      simp only [ContinuousLinearMap.coe_fst'] at h
      rw [← h]
      simp
    · have h := (ContinuousLinearMap.snd ℝ ℝ V).intervalIntegral_comp_comm hp
      simp only [ContinuousLinearMap.coe_snd'] at h
      rw [← h]
      rfl
  have hdecY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      Y t ω = Y sIn ω + (((0 : ℝ), N t ω) - ((0 : ℝ), N sIn ω)) + timeIntegral (fun s => DY s ω) sIn t ∧
        Y t ω ∈ Set.univ := by
    filter_upwards [hdec] with ω hω t h1 h2
    have h2' : t ≤ σ ω := WithTop.coe_le_coe.1 h2
    refine ⟨?_, Set.mem_univ _⟩
    rw [hDY ω hω.1 t h1 h2']
    refine Prod.ext ?_ ?_
    · simp [Y]
    · simp only [Y, Prod.snd_add, Prod.snd_sub, hω.2 t h1 h2']
  obtain ⟨Nφ, hNφ, hform⟩ := hIto Ω mΩ P ℱ κ W hW (ℝ × V) ℝ Set.univ (boxPhi B c) isOpen_univ
    (contDiff_boxPhi B c).contDiffOn sIn (fun ω => (σ ω : WithTop ℝ≥0)) hσ Y _ _ DY hY hNY hint hdecY
  -- the integrand of `Nφ`
  have hb : ∀ i (s : ℝ≥0) ω, {ω' : Ω | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}.indicator
      (fun ω' => fderiv ℝ (boxPhi B c) (Y s ω') ((0 : ℝ), β i s ω')) ω =
      if sIn ≤ s ∧ s ≤ σ ω then (c - s) * (B (X₀ s ω) (β i s ω) + B (β i s ω) (X₀ s ω)) else 0 := by
    intro i s ω
    simp only [Set.indicator, Set.mem_ofPred_eq, WithTop.coe_le_coe, fderiv_boxPhi, Y, zero_mul, sub_zero]
  simp only [hb] at hNφ
  refine ⟨Nφ, ?_, ?_⟩
  · refine isItoIntegral_congr_off sIn hNφ ?_ ?_
    · intro ℓ i
      have hp := (hNφ (LinearMap.id)).1 i
      intro j
      have hm : Measurable[Subtype.instMeasurableSpace.prod (ℱ j)] fun p : Set.Iic j × Ω =>
          if sIn < (p.1 : ℝ≥0) then (1 : ℝ) else 0 := by
        let := ℱ j
        refine Measurable.ite ?_ measurable_const measurable_const
        exact measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
      have h := ((hm.stronglyMeasurable.mul (hp j)).mul_const (ℓ 1))
      have e : ∀ x : ℝ, ℓ x = x * ℓ 1 := fun x => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      refine (congrArg _ (funext fun p => ?_)).mp h
      simp only [Pi.mul_apply, LinearMap.id_apply]
      conv_rhs => rw [e]
      by_cases h1 : sIn < (p.1 : ℝ≥0)
      · simp only [h1, h1.le, true_and, ite_true, one_mul]
      · simp only [h1, false_and, ite_false, zero_mul]
    · intro i t ω ht
      by_cases h1 : sIn < t
      · simp only [h1.le, h1, true_and]
      · have h2 : ¬ (sIn ≤ t ∧ t ≤ σ ω) := fun h => h1 (lt_of_le_of_ne h.1 (Ne.symm ht))
        simp only [h2, h1, false_and, ite_false]
  · filter_upwards [hform, hdec] with ω hω hd t h1 h2
    have h0 := hω sIn le_rfl (WithTop.coe_le_coe.2 (hsσ ω))
    simp only [timeIntegral, intervalIntegral.integral_same, add_zero] at h0
    have hN0 : Nφ sIn ω = 0 := by linarith
    have h := hω t h1 (WithTop.coe_le_coe.2 h2)
    simp only [boxPhi, Y] at h h0
    rw [hN0, sub_zero, h]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
    have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
    have ha : sIn ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
    have hb' : r.toNNReal ≤ σ ω := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.2.trans (NNReal.coe_le_coe.2 h2)
    simp only [DY, ha, hb', and_self, ite_true, fderiv_boxPhi, fderiv_fderiv_boxPhi, one_mul, Finset.mul_sum]
    simp only [smul_eq_mul, Finset.mul_sum]
    ring_nf
