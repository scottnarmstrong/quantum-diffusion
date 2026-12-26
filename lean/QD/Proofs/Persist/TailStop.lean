module

public import QD.Proofs.Persist.PeelTail
public import QD.Statements.Background.ItoIntegralExists

/-!
# Persistence: the tail bound with the variance bounded only strictly before a stopping time

Proposition 8.11 (Step 4). The bracket bounds of the tests hold while the bounds of the evolution hold,
that is strictly before the exit time `σ`; the integrands of the Itô integrals vanish after `σ`. At `σ` itself the integrand is
changed to `0`: this changes it on a set of times of measure zero for every `ω`, so the Itô integral does not change
(`ItoIntegralExists`), and `QD.Persist.tail_peel` applies to the changed integrand.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace QD.Persist

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The set `{s < σ}` is progressively measurable for a stopping time `σ`. -/
lemma measurableSet_lt_stoppingTime {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (T : ℝ≥0) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ T)] {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) < σ p.2} := by
  have hT : MeasurableSet[ℱ T] {ω | (T : WithTop ℝ≥0) < σ ω} := by
    have := (hσ T).compl
    convert this using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  let : MeasurableSpace Ω := ℱ T
  have hmin : Measurable fun ω => min (σ ω) (T : WithTop ℝ≥0) := by
    refine measurable_of_Iic fun a => ?_
    by_cases ha : (T : WithTop ℝ≥0) ≤ a
    · have : (fun ω => min (σ ω) (T : WithTop ℝ≥0)) ⁻¹' Set.Iic a = Set.univ :=
        Set.eq_univ_of_forall fun ω => (min_le_right _ _).trans ha
      rw [this]
      exact MeasurableSet.univ
    · push Not at ha
      obtain ⟨a', rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt ha)
      have : (fun ω => min (σ ω) (T : WithTop ℝ≥0)) ⁻¹' Set.Iic (a' : WithTop ℝ≥0) = {ω | σ ω ≤ a'} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_ofPred_eq, not_le.2 ha, or_false]
      rw [this]
      exact ℱ.mono (WithTop.coe_lt_coe.1 ha).le _ (hσ a')
  have h1 : Measurable fun p : Set.Iic T × Ω => ((p.1 : ℝ≥0) : WithTop ℝ≥0) :=
    WithTop.measurable_coe.comp (measurable_subtype_coe.comp measurable_fst)
  have h2 : Measurable fun p : Set.Iic T × Ω => min (σ p.2) (T : WithTop ℝ≥0) := hmin.comp measurable_snd
  have h3 : MeasurableSet {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) = T} :=
    measurableSet_eq_fun h1 measurable_const
  have e : {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) < σ p.2} =
      {p | ((p.1 : ℝ≥0) : WithTop ℝ≥0) < min (σ p.2) (T : WithTop ℝ≥0)} ∪
        ({p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) = T} ∩ Prod.snd ⁻¹' {ω | (T : WithTop ℝ≥0) < σ ω}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, lt_min_iff]
    have hp : ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.2 p.1.2
    constructor
    · intro h
      rcases hp.lt_or_eq with hlt | heq
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨heq, heq ▸ h⟩
    · rintro (h | ⟨heq, h⟩)
      · exact h.1
      · exact heq ▸ h
  rw [e]
  exact (measurableSet_lt h1 h2).union (h3.inter (measurable_snd hT))

/-- **The tail bound by peeling, with the variance bounded strictly before a stopping time** after which the integrand
vanishes. -/
theorem tail_peel_stopped (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W)
    {β : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W β N) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hβ0 : ∀ᵐ ω ∂P, ∀ i (s : ℝ≥0), σ ω < (s : WithTop ℝ≥0) → β i s ω = 0)
    {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁) {ξ v : ℝ → ℝ}
    (hξ0 : 0 < ξ s₀) (hξ : MonotoneOn ξ (Icc (s₀ : ℝ) s₁)) (hv : IntervalIntegrable v volume s₀ s₁)
    (hv0 : ∀ s ∈ Icc (s₀ : ℝ) s₁, 0 ≤ v s) {V : ℝ} (hV : ∫ s in (s₀ : ℝ)..s₁, v s ≤ V) (hV0 : 0 < V)
    {c : Ω → ℝ} (hc : Measurable[ℱ s₀] c) (hc0 : ∀ ω, 0 < c ω)
    (hvar : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) < σ ω →
      ∑ i, β i s ω ^ 2 ≤ (c ω * ξ s) ^ 2 * v s)
    {x : ℝ} (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ∃ s : ℝ≥0, s₀ ≤ s ∧ s ≤ s₁ ∧ 2 * x * (c ω * ξ s) < |N s ω - N s₀ ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  obtain ⟨hex, -, huniq, -, -⟩ := hEx Ω mΩ P ℱ κ W hW ℝ
  -- the integrand set to zero from `σ` on
  let B : κ → ℝ≥0 → Ω → ℝ := fun i s ω => if (s : WithTop ℝ≥0) < σ ω then β i s ω else 0
  have hprogβ : ∀ i, IsStronglyProgressive ℱ (β i) := fun i => (hN LinearMap.id).1 i
  have hprog : ∀ i, IsStronglyProgressive ℱ (B i) := by
    intro i T
    have e : (fun p : Set.Iic T × Ω => B i p.1 p.2) =
        {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) < σ p.2}.piecewise (fun p => β i p.1 p.2) (fun _ => 0) := by
      funext p
      simp only [B, Set.piecewise, Set.mem_ofPred_eq]
    rw [e]
    exact StronglyMeasurable.piecewise (measurableSet_lt_stoppingTime hσ T) (hprogβ i T) stronglyMeasurable_const
  have hsq : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖B i s.toNNReal ω‖ ^ 2) volume 0 t := by
    filter_upwards [(hN LinearMap.id).2.1] with ω hω i t
    have h := hω i t
    have hmeas : MeasurableSet {s : ℝ | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < σ ω} :=
      measurableSet_lt (WithTop.measurable_coe.comp measurable_real_toNNReal) measurable_const
    have e : (fun s : ℝ => ‖B i s.toNNReal ω‖ ^ 2) =
        {s : ℝ | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) < σ ω}.indicator (fun s => β i s.toNNReal ω ^ 2) := by
      funext s
      simp only [B, Set.indicator, Set.mem_ofPred_eq]
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    rw [e]
    exact ⟨h.1.indicator hmeas, h.2.indicator hmeas⟩
  obtain ⟨N', hN'⟩ := hex B hprog hsq
  -- the two integrals agree
  have hBβ : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → β i s.toNNReal ω = B i s.toNNReal ω := by
    filter_upwards [hβ0] with ω hω i
    by_cases htop : σ ω = ⊤
    · refine Filter.Eventually.of_forall fun s _ => ?_
      simp only [B]
      rw [htop]
      exact (ite_eq_left (WithTop.coe_lt_top _)).symm
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      filter_upwards [Measure.ae_ne volume (r : ℝ)] with s hs hs0
      simp only [B]
      split_ifs with hlt
      · rfl
      · rw [← hr] at hlt
        have hle : r ≤ s.toNNReal := not_lt.1 (by exact_mod_cast hlt)
        have hne : r ≠ s.toNNReal := fun h => hs (by rw [h, Real.coe_toNNReal _ hs0])
        exact hω i _ (by rw [← hr]; exact_mod_cast lt_of_le_of_ne hle hne)
  have hNN' : ∀ᵐ ω ∂P, ∀ t, N t ω = N' t ω := huniq β B N N' hBβ hN hN'
  -- the variance bound for the changed integrand
  have hvar' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → ∑ i, B i s ω ^ 2 ≤ (c ω * ξ s) ^ 2 * v s := by
    filter_upwards [hvar] with ω hω s h1 h2
    by_cases hlt : (s : WithTop ℝ≥0) < σ ω
    · simp only [B, ite_eq_left hlt]
      exact hω s h1 h2 hlt
    · simp only [B, ite_eq_right hlt]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (hv0 s ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩)
  have key := tail_peel hMax hW hN' hs hξ0 hξ hv hv0 hV hV0 hc hc0 hvar' hx0 hx hA
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [hNN'] with ω hω
  rintro ⟨hωA, s, h1, h2, h3⟩
  exact ⟨hωA, s, h1, h2, by rwa [← hω s, ← hω s₀]⟩

end QD.Persist
