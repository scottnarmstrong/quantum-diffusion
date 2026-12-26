module

public import QD.Proofs.ItoFormula.Stopping
public import QD.Proofs.ItoFormula.Hitting
public import QD.Defs.M2.ItoIntegral

/-!
# Joint localization of finitely many continuous local martingales

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

Given finitely many continuous local martingales `L c` (`QD.IsContLocalMartingale`, up to versions), finitely many almost surely
continuous adapted processes `V e` (from times `a e`) and a stopping time `τ`, `QD.ItoFormula.exists_localization` builds
stopping times `R n ≤ τ` of the null-completed filtration such that every stopped process `(L c)^{R n}` has increments orthogonal
to the past (`QD.ItoFormula.IncrMart`), every `V e` stays below `n` before `R n` (and at `R n` when it starts below `n`), and
almost surely every time `u ≤ τ` is eventually below `R n`. The `R n` are minima of `τ`, of the localizing times of the versions
and of hitting times (`QD.ItoFormula.exists_hittingTime`); the martingale property passes to `R n` by optional stopping
(`QD.ItoFormula.incrMart_stoppedProcess`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ 𝒢 : Filtration ℝ≥0 mΩ}

lemma IncrMart.congr_incr {X Y : ℝ≥0 → Ω → ℝ} (hX : IncrMart P 𝒢 X)
    (h : ∀ s t, ∀ᵐ ω ∂P, X t ω - X s ω = Y t ω - Y s ω) : IncrMart P 𝒢 Y := by
  intro s t hst
  refine ⟨(hX s t hst).1.congr (h s t), fun A hA => ?_⟩
  rw [← setIntegral_congr_ae (𝒢.le s A hA) ((h s t).mono fun _ h _ => h)]
  exact (hX s t hst).2 A hA

lemma clampTime_zero_of_le {v : ℝ≥0} {τ : WithTop ℝ≥0} (h : (v : WithTop ℝ≥0) ≤ τ) : clampTime 0 v τ = v := by
  rcases eq_or_ne τ ⊤ with rfl | hρ'
  · simp [clampTime]
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hρ'
    rw [WithTop.coe_le_coe] at h
    change max 0 (min v r) = v
    rw [min_eq_left h, max_eq_right zero_le]

lemma clampTime_zero_zero (t : ℝ≥0) : clampTime 0 t (0 : WithTop ℝ≥0) = 0 := by
  change max 0 (min t 0) = 0
  simp

lemma coe_clampTime_zero_le (t : ℝ≥0) (τ : WithTop ℝ≥0) : (clampTime 0 t τ : WithTop ℝ≥0) ≤ τ := by
  rw [coe_clampTime, max_eq_right (by simp)]
  exact min_le_right _ _

lemma continuous_stoppedProcess_path {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : Continuous fun t => Y t ω)
    (τ : Ω → WithTop ℝ≥0) : Continuous fun t => stoppedProcess Y τ t ω := by
  simp_rw [stoppedProcess_eq_clampTime]
  rcases eq_or_ne (τ ω) ⊤ with h | h
  · rw [h]
    simpa [clampTime] using hY
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hr]
    simp only [clampTime, WithTop.untopD_coe, zero_le, max_eq_right]
    exact hY.comp (continuous_id.min continuous_const)

lemma isStoppingTime_finset_inf {ι : Type*} (s : Finset ι) {τ : ι → Ω → WithTop ℝ≥0}
    (hτ : ∀ i, IsStoppingTime 𝒢 (τ i)) : IsStoppingTime 𝒢 fun ω => s.inf fun i => τ i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u; simp
  | insert i s hi ih =>
    simp_rw [Finset.inf_insert]
    exact (hτ i).min ih

/-- A martingale stopped at `τ`, with the native indicator of `Locally`, stopped again at `R ≤ τ`, has the increments of the
process stopped at `R`. -/
lemma stoppedProcess_locally_stopped (Y : ℝ≥0 → Ω → ℝ) {τ R : Ω → WithTop ℝ≥0} (hR : ∀ ω, R ω ≤ τ ω) (s t : ℝ≥0)
    (ω : Ω) :
    stoppedProcess (stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (Y i)) τ) R t ω -
        stoppedProcess (stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (Y i)) τ) R s ω =
      stoppedProcess Y R t ω - stoppedProcess Y R s ω := by
  rw [stoppedProcess_stoppedProcess_of_le_right (fun ω => hR ω), stoppedProcess_indicator_comm']
  by_cases hω : ⊥ < τ ω
  · simp only [Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from hω)]
  · have hτ0 : τ ω = ⊥ := le_bot_iff.1 (not_lt.1 hω)
    have hR0 : R ω = 0 := le_bot_iff.1 ((hR ω).trans hτ0.le)
    simp only [Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from hω), stoppedProcess_eq_clampTime, hR0,
      clampTime_zero_zero, sub_self]

variable [IsFiniteMeasure P]

/-- A continuous local martingale stopped at a stopping time `R` below a localizing time of its version has increments
orthogonal to the past. -/
lemma incrMart_of_isContLocalMartingale {L : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, ∀ t, L t ω = Y t ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) {τ : Ω → WithTop ℝ≥0}
    (hmart : Martingale (stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (Y i)) τ) ℱ P)
    {R : Ω → WithTop ℝ≥0} (hR : IsStoppingTime (nullFiltration ℱ P) R) (hRτ : ∀ ω, R ω ≤ τ ω) :
    IncrMart P (nullFiltration ℱ P) (stoppedProcess L R) := by
  have hc : ∀ᵐ ω ∂P, Continuous fun t => stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (Y i)) τ t ω := by
    filter_upwards [hYc] with ω hω
    refine continuous_stoppedProcess_path ?_ τ
    by_cases h : ⊥ < τ ω
    · simpa only [Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)] using hω
    · simpa only [Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h)] using continuous_const
  refine (incrMart_stoppedProcess (martingale_nullFiltration hmart) hc hR).congr_incr fun s t => ?_
  filter_upwards [hY] with ω hω
  rw [stoppedProcess_locally_stopped Y hRτ s t ω]
  simp only [stoppedProcess_eq_clampTime, hω]

/-- **Joint localization.** -/
theorem exists_localization {ι ι' : Type*} [Fintype ι] [Fintype ι'] (L : ι → ℝ≥0 → Ω → ℝ)
    (hL : ∀ c, QD.IsContLocalMartingale P ℱ (L c)) (V : ι' → ℝ≥0 → Ω → ℝ) (a : ι' → ℝ≥0)
    (hV : ∀ e u, a e ≤ u → Measurable[ℱ u] (V e u)) (hVc : ∀ e, ∀ᵐ ω ∂P, ContinuousOn (fun u => V e u ω) (Ici (a e)))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    ∃ R : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime (nullFiltration ℱ P) (R n)) ∧ (∀ n ω, R n ω ≤ τ ω) ∧
      (∀ n c, IncrMart P (nullFiltration ℱ P) (stoppedProcess (L c) (R n))) ∧
      (∀ᵐ ω ∂P, ∀ n e (u : ℝ≥0), a e ≤ u → (u : WithTop ℝ≥0) < R n ω → V e u ω < n) ∧
      (∀ᵐ ω ∂P, ∀ n e (u : ℝ≥0), a e ≤ u → (u : WithTop ℝ≥0) ≤ R n ω → V e (a e) ω ≤ n → V e u ω ≤ n) ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω → ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ R n ω) := by
  classical
  -- versions and their localizing sequences
  choose hLc Y hY hYloc using hL
  choose T hT hTmart using hYloc
  -- hitting times
  have hhit (e : ι') (n : ℕ) := exists_hittingTime (P := P) (V e) (a e) (hV e) (hVc e) n
  choose ρ hρ hρa hρiff using hhit
  let R (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    min (τ ω) (min ((Finset.univ : Finset ι).inf fun c => T c n ω) ((Finset.univ : Finset ι').inf fun e => ρ e n ω))
  have hRτ (n : ℕ) (ω : Ω) : R n ω ≤ τ ω := min_le_left _ _
  have hRT (n : ℕ) (c : ι) (ω : Ω) : R n ω ≤ T c n ω :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf_le (Finset.mem_univ c)))
  have hRρ (n : ℕ) (e : ι') (ω : Ω) : R n ω ≤ ρ e n ω :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf_le (Finset.mem_univ e)))
  have hRst (n : ℕ) : IsStoppingTime (nullFiltration ℱ P) (R n) := by
    have h1 : IsStoppingTime (nullFiltration ℱ P) τ := fun u => le_nullFiltration u _ (hτ u)
    have h2 : IsStoppingTime (nullFiltration ℱ P) fun ω => (Finset.univ : Finset ι).inf fun c => T c n ω :=
      isStoppingTime_finset_inf _ fun c u => le_nullFiltration u _ ((hT c).isStoppingTime n u)
    have h3 : IsStoppingTime (nullFiltration ℱ P) fun ω => (Finset.univ : Finset ι').inf fun e => ρ e n ω :=
      isStoppingTime_finset_inf _ fun e => hρ e n
    exact h1.min (h2.min h3)
  have hiff : ∀ᵐ ω ∂P, ∀ e n (u : ℝ≥0), ρ e n ω ≤ u ↔ ∃ v, a e ≤ v ∧ v ≤ u ∧ (n : ℝ) ≤ V e v ω :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun n => hρiff e n
  refine ⟨R, hRst, hRτ, fun n c => ?_, ?_, ?_, ?_⟩
  · refine incrMart_of_isContLocalMartingale (hY c) ?_ (hTmart c n) (hRst n) (hRT n c)
    filter_upwards [hLc c, hY c] with ω h1 h2
    have : (fun t => Y c t ω) = fun t => L c t ω := funext fun t => (h2 t).symm
    rw [this]
    exact h1
  · filter_upwards [hiff] with ω hω n e u hau hu
    by_contra hcon
    have := (hω e n u).2 ⟨u, hau, le_rfl, not_lt.1 hcon⟩
    exact absurd ((hRρ n e ω).trans this) (not_le.2 hu)
  · filter_upwards [hiff, ae_all_iff.2 hVc] with ω hω hcω n e u hau hu h0
    exact le_of_le_hittingTime (hcω e) h0 (hω e n) hau (hu.trans (hRρ n e ω))
  · filter_upwards [hiff, ae_all_iff.2 hVc, ae_all_iff.2 fun c => (hT c).tendsto_top] with ω hω hcω hTω u huτ
    -- each component is eventually above `u`
    have hTe : ∀ c, ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ T c n ω := fun c =>
      ((WithTop.tendsto_nhds_top_iff _).1 (hTω c) u).mono fun _ h => h.le
    have hρe : ∀ e, ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ ρ e n ω := by
      intro e
      by_cases hau : a e ≤ u
      · obtain ⟨B, hB⟩ := (isCompact_Icc (a := a e) (b := u)).exists_bound_of_continuousOn
          ((hcω e).mono Icc_subset_Ici_self)
        obtain ⟨N, hN⟩ := exists_nat_gt B
        filter_upwards [eventually_ge_atTop N] with n hn
        by_contra hcon
        obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, ρ e n ω = r := WithTop.ne_top_iff_exists.1
          (ne_top_of_lt (not_le.1 hcon)) |>.imp fun _ h => h.symm
        have hru : r ≤ u := by rw [hr] at hcon; exact (WithTop.coe_lt_coe.1 (not_le.1 hcon)).le
        obtain ⟨v, hav, hvr, hLv⟩ := (hω e n r).1 hr.le
        have := hB v ⟨hav, hvr.trans hru⟩
        rw [Real.norm_eq_abs] at this
        have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith [le_abs_self (V e v ω)]
      · exact Eventually.of_forall fun n => (WithTop.coe_le_coe.2 (not_le.1 hau).le).trans (hρa e n ω)
    have hall := (Filter.eventually_all.2 hTe).and (Filter.eventually_all.2 hρe)
    filter_upwards [hall] with n hn
    refine le_min huτ (le_min (Finset.le_inf fun c _ => hn.1 c) (Finset.le_inf fun e _ => hn.2 e))

end QD.ItoFormula
