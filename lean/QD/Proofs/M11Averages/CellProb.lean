module

public import QD.Proofs.M11Averages.CellMeas
public import QD.Proofs.M11Averages.Fill
public import QD.Proofs.M11Averages.Hoeff

/-!
# Lemma 16.10: the failure probability on one cell for one field

The subboxes of a cell in one parity class have mutually independent variables `‖Y‖²_{2,Q'}` (Lemma 16.4, through `Fill`),
bounded by `b²` and with means `‖Y‖²_st`. Hoeffding's inequality in each of the eight classes gives
`P(‖Y‖²_{2,Q} > ‖Y‖²_st + 8ε) ≤ 8 exp(-2ε²/(b⁴W))` when every weight `|Q'|/|Q|` is at most `W`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.M11Averages

open QD.Lib.HomogStat QD.Lib.InputRestr

variable {M : ℕ} {cstar : ℝ} {κ : Type*} [Fintype κ] {P : Measure (Input M)} [IsProbabilityMeasure P] {Rdep : ℕ}
  {Y : Input M → κ → ℝ} {R : ℝ} {lo hi : Site} {ℓ : ℕ} {b W ε : ℝ}

/-- The subbox variable, extended by `0` off the (C3) samples. -/
noncomputable def subVar (cstar : ℝ) (lo hi : Site) (ℓ : ℕ) (Y : Input M → κ → ℝ) (t : Fin 3 → ℕ) : Input M → ℝ :=
  (C3Set cstar).indicator (boxSq (sub lo hi ℓ t) Y)

/-- The parity class `σ` of subboxes. -/
def parClass (lo hi : Site) (ℓ : ℕ) (σ : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  (idx lo hi ℓ).filter fun t => (fun i => t i % 2) = σ

/-- The weight `|Q'|/|Q|`. -/
noncomputable def wt (lo hi : Site) (ℓ : ℕ) (t : Fin 3 → ℕ) : ℝ := ((sub lo hi ℓ t).card : ℝ) / (box lo hi).card

lemma wt_nonneg (t : Fin 3 → ℕ) : 0 ≤ wt lo hi ℓ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma subVar_mem (hb : ∀ ω ∈ C3Set cstar, ∀ t, boxRms (sub lo hi ℓ t) (fun x => Y (inputShift x ω)) ≤ b)
    (t : Fin 3 → ℕ) (ω : Input M) : subVar cstar lo hi ℓ Y t ω ∈ Set.Icc 0 (b ^ 2) := by
  by_cases hω : ω ∈ C3Set cstar
  · rw [subVar, Set.indicator_of_mem hω, boxSq_eq_sq]
    have h0 : 0 ≤ boxRms (sub lo hi ℓ t) (fun x => Y (inputShift x ω)) := Real.sqrt_nonneg _
    exact ⟨sq_nonneg _, pow_le_pow_left₀ h0 (hb ω hω t) 2⟩
  · rw [subVar, Set.indicator_of_notMem hω]
    exact ⟨le_rfl, sq_nonneg _⟩

lemma integral_subVar (hsh : ∀ z, MeasurePreserving (inputShift z) P P) (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar)
    (hL2 : ∀ k, MemLp (fun ω => Y ω k) 2 P) (hℓ : 0 < ℓ) (t : Fin 3 → ℕ) :
    ∫ ω, subVar cstar lo hi ℓ Y t ω ∂P = stNorm P Y ^ 2 := by
  have h : subVar cstar lo hi ℓ Y t =ᵐ[P] boxSq (sub lo hi ℓ t) Y := by
    filter_upwards [hC3] with ω hω
    rw [subVar, Set.indicator_of_mem hω]
  rw [integral_congr_ae h]
  exact integral_boxSq hsh hL2 (Finset.card_pos.1 (card_sub_pos hℓ t))

omit [IsProbabilityMeasure P] in
/-- The variables of one parity class are independent. -/
lemma iIndepFun_class (hInd : IndepHyp P Rdep) (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (hrad : HasInputRadius R Y)
    (hY : FMeas cstar Y) (hsep : 2 * (R + 1) + Rdep < ℓ + 1) (σ : Fin 3 → ℕ)
    (e : Fin (parClass lo hi ℓ σ).card ≃ parClass lo hi ℓ σ) :
    iIndepFun (fun k => subVar cstar lo hi ℓ Y (e k).1) P := by
  set A : Fin (parClass lo hi ℓ σ).card → Set Site := fun k => enlSet R (sub lo hi ℓ (e k).1) with hA
  have hsepA : ∀ k k', k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', (Rdep : ℝ) < Site.norm (x - y) := by
    intro k k' hkk'
    have hne : (e k).1 ≠ (e k').1 := fun h => hkk' (e.injective (Subtype.ext h))
    have hk := Finset.mem_filter.1 (e k).2
    have hk' := Finset.mem_filter.1 (e k').2
    obtain ⟨i, hi⟩ := sub_sep hk.1 hk'.1 (hk.2.trans hk'.2.symm) hne
    exact enlSet_sep hi (by linarith)
  have h1 := (hInd _ A hsepA).comp (fun k z => subVar cstar lo hi ℓ Y (e k).1 (fill cstar (A k) z))
    fun k => (measurable_indicator (sMeas_boxSq hY _)).comp (measurable_fill cstar (A k))
  refine h1.congr fun k => ?_
  filter_upwards [hC3] with ω hω
  change subVar cstar lo hi ℓ Y (e k).1 (fill cstar (A k) (restr (A k) ω)) = subVar cstar lo hi ℓ Y (e k).1 ω
  rw [subVar, Set.indicator_of_mem (fill_mem_C3Set hω), Set.indicator_of_mem hω]
  unfold boxSq
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hA]
  simp only
  rw [eq_fill hrad ω hx]

lemma sum_sq_wt_le (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i) (hW : ∀ t, wt lo hi ℓ t ≤ W)
    (σ : Fin 3 → ℕ) : ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t ^ 2 ≤ W := by
  have h1 : ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t ^ 2 ≤ ∑ t ∈ parClass lo hi ℓ σ, W * wt lo hi ℓ t :=
    Finset.sum_le_sum fun t _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hW t) (wt_nonneg t)
  have h2 : ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t ≤ ∑ t ∈ idx lo hi ℓ, wt lo hi ℓ t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => wt_nonneg t
  have h3 : ∑ t ∈ idx lo hi ℓ, wt lo hi ℓ t = 1 := sum_weights hle hℓ hside
  have hW0 : 0 ≤ W := (wt_nonneg 0).trans (hW 0)
  rw [← Finset.mul_sum] at h1
  nlinarith

/-- **Hoeffding in one parity class.** -/
lemma class_bound (hInd : IndepHyp P Rdep) (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (hrad : HasInputRadius R Y)
    (hY : FMeas cstar Y) (hsep : 2 * (R + 1) + Rdep < ℓ + 1) (hb0 : 0 < b)
    (hb : ∀ ω ∈ C3Set cstar, ∀ t, boxRms (sub lo hi ℓ t) (fun x => Y (inputShift x ω)) ≤ b)
    (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i) (hW : ∀ t, wt lo hi ℓ t ≤ W) (hε : 0 < ε)
    (σ : Fin 3 → ℕ) :
    P.real {ω | ε ≤ ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * (subVar cstar lo hi ℓ Y t ω -
      ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P)} ≤ Real.exp (-(2 * ε ^ 2) / ((b ^ 2) ^ 2 * W)) := by
  rcases (parClass lo hi ℓ σ).eq_empty_or_nonempty with h0 | hne
  · have e : {ω | ε ≤ ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * (subVar cstar lo hi ℓ Y t ω -
        ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P)} = ∅ := by
      ext ω
      simp only [h0, Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [e, measureReal_empty]
    exact (Real.exp_pos _).le
  set e := (parClass lo hi ℓ σ).equivFin.symm
  have hind := iIndepFun_class hInd hC3 hrad hY hsep σ e
  have hH := hoeffding_weighted hind Finset.univ (w := fun k => wt lo hi ℓ (e k).1) (fun k => wt_nonneg _)
    (fun k => (measurable_indicator (sMeas_boxSq hY _)).aemeasurable)
    (fun k => Filter.Eventually.of_forall fun ω => subVar_mem hb (e k).1 ω) hε.le
  have hs : ∀ F : (Fin 3 → ℕ) → ℝ, ∑ k, F (e k).1 = ∑ t ∈ parClass lo hi ℓ σ, F t := fun F => by
    rw [Equiv.sum_comp e (fun c => F c.1), Finset.sum_coe_sort]
  simp only [hs (fun t => wt lo hi ℓ t ^ 2)] at hH
  have hS : ∀ ω, ∑ k, wt lo hi ℓ (e k).1 * (subVar cstar lo hi ℓ Y (e k).1 ω - ∫ ω', subVar cstar lo hi ℓ Y (e k).1 ω' ∂P)
      = ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * (subVar cstar lo hi ℓ Y t ω - ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P) :=
    fun ω => hs (fun t => wt lo hi ℓ t * (subVar cstar lo hi ℓ Y t ω - ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P))
  simp only [hS] at hH
  refine hH.trans (Real.exp_le_exp.2 ?_)
  have hpos : 0 < ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t ^ 2 := Finset.sum_pos (fun t _ => by
    have := (Nat.cast_pos (α := ℝ)).2 (card_sub_pos (lo := lo) (hi := hi) hℓ t)
    have hQ : (0 : ℝ) < (box lo hi).card :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩)
    exact pow_pos (div_pos this hQ) 2) hne
  have hb4 : 0 < (b ^ 2) ^ 2 := by positivity
  have hsw := sum_sq_wt_le hle hℓ hside hW σ
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hb4 hpos) (mul_le_mul_of_nonneg_left hsw hb4.le)

lemma sum_par {β : Type*} [AddCommMonoid β] (F : (Fin 3 → ℕ) → β) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 2), ∑ t ∈ parClass lo hi ℓ σ, F t = ∑ t ∈ idx lo hi ℓ, F t := by
  have hg : ∀ t ∈ idx lo hi ℓ, (fun i => t i % 2) ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range 2) :=
    fun t _ => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.mod_lt _ two_pos)
  have h := Finset.sum_fiberwise_of_maps_to (s := idx lo hi ℓ) (g := fun t i => t i % 2) hg F
  exact h

/-- **The failure probability on one cell for one field.** -/
theorem cell_bound (hInd : IndepHyp P Rdep) (hsh : ∀ z, MeasurePreserving (inputShift z) P P)
    (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (hrad : HasInputRadius R Y) (hY : FMeas cstar Y)
    (hL2 : ∀ k, MemLp (fun ω => Y ω k) 2 P) (hsep : 2 * (R + 1) + Rdep < ℓ + 1) (hb0 : 0 < b)
    (hb : ∀ ω ∈ C3Set cstar, ∀ t, boxRms (sub lo hi ℓ t) (fun x => Y (inputShift x ω)) ≤ b)
    (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i) (hW : ∀ t, wt lo hi ℓ t ≤ W) (hε : 0 < ε) :
    P {ω | ¬ boxSq (box lo hi) Y ω ≤ stNorm P Y ^ 2 + 8 * ε} ≤
      ENNReal.ofReal (8 * Real.exp (-(2 * ε ^ 2) / ((b ^ 2) ^ 2 * W))) := by
  set S2 : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range 2 with hS2def
  set m := stNorm P Y ^ 2 with hm
  set E : (Fin 3 → ℕ) → Set (Input M) := fun σ => {ω | ε ≤ ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t *
    (subVar cstar lo hi ℓ Y t ω - ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P)} with hE
  have hS2 : S2.card = 8 := by simp [hS2def]
  have hint : ∀ t, ∫ ω', subVar cstar lo hi ℓ Y t ω' ∂P = m := integral_subVar hsh hC3 hL2 hℓ
  have hsub : {ω | ¬ boxSq (box lo hi) Y ω ≤ m + 8 * ε} ⊆ (C3Set cstar)ᶜ ∪ ⋃ σ ∈ S2, E σ := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion, not_exists] at hc
    obtain ⟨hC, hE'⟩ := hc
    apply hω
    have hdec : boxSq (box lo hi) Y ω =
        ∑ σ ∈ S2, ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * subVar cstar lo hi ℓ Y t ω := by
      rw [boxSq_eq_sum hle hℓ hside Y ω, sum_par]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [subVar, Set.indicator_of_mem hC]
      rfl
    have hw1 : ∑ σ ∈ S2, ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t = 1 := by
      rw [sum_par]
      exact sum_weights hle hℓ hside
    have hcl : ∀ σ ∈ S2, ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * subVar cstar lo hi ℓ Y t ω ≤
        ε + m * ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t := by
      intro σ hσ
      have h := not_le.1 (show ¬ ε ≤ _ from hE' σ hσ)
      simp only [hint] at h
      have e : ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * subVar cstar lo hi ℓ Y t ω =
          ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t * (subVar cstar lo hi ℓ Y t ω - m) +
            m * ∑ t ∈ parClass lo hi ℓ σ, wt lo hi ℓ t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      linarith
    have h := Finset.sum_le_sum hcl
    rw [Finset.sum_add_distrib, Finset.sum_const, hS2, ← Finset.mul_sum, hw1, nsmul_eq_mul] at h
    rw [hdec]
    push_cast at h
    linarith
  have h0 : P (C3Set cstar)ᶜ = 0 := ae_iff.1 hC3
  have hcls : ∀ σ ∈ S2, P (E σ) ≤ ENNReal.ofReal (Real.exp (-(2 * ε ^ 2) / ((b ^ 2) ^ 2 * W))) := fun σ _ => by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (class_bound hInd hC3 hrad hY hsep hb0 hb hle hℓ hside hW hε σ)
  calc P {ω | ¬ boxSq (box lo hi) Y ω ≤ m + 8 * ε} ≤ P ((C3Set cstar)ᶜ ∪ ⋃ σ ∈ S2, E σ) := measure_mono hsub
    _ ≤ P (C3Set cstar)ᶜ + P (⋃ σ ∈ S2, E σ) := measure_union_le _ _
    _ ≤ 0 + ∑ σ ∈ S2, P (E σ) := by rw [h0]; exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ ≤ 0 + ∑ σ ∈ S2, ENNReal.ofReal (Real.exp (-(2 * ε ^ 2) / ((b ^ 2) ^ 2 * W))) :=
        add_le_add le_rfl (Finset.sum_le_sum hcls)
    _ = ENNReal.ofReal (8 * Real.exp (-(2 * ε ^ 2) / ((b ^ 2) ^ 2 * W))) := by
        rw [zero_add, Finset.sum_const, hS2, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        norm_num

end QD.M11Averages
