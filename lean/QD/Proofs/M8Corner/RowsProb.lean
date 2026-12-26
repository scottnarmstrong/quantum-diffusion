module

public import QD.Proofs.M8Corner.Rows

/-!
# Lemma 13.14, step 2: the good rows have probability near one

The coefficient is small outside a small probability; given it, `w` is a Gaussian linear form in the orthogonal part, which gives
the upper bounds by Markov's inequality and the lower bounds at many sites by anticoncentration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

namespace QD.M8Corner

variable {N R : Type*} [Fintype N] [Fintype R] {p : ℕ}

lemma measurable_coeffRow : Measurable (coeffRow (p := p)) := by
  have hZ : Measurable (noiseZ (p := p)) := continuous_noiseZ.measurable
  have hI : Measurable fun g => (noiseZ (p := p) g)⁻¹ := QD.Lib.ItoTools.measurable_matinv hZ
  have hv : Measurable fun g => noiseB (p := p) g ᵥ* (noiseZ g)⁻¹ := by
    refine Measurable.of_eval fun j => ?_
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    exact ((measurable_pi_apply k).comp continuous_noiseB.measurable).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hI))
  refine Measurable.of_eval fun a => ?_
  refine Fin.lastCases ?_ (fun j => ?_) a
  · simp only [coeffRow, Fin.snoc_last]
    exact measurable_const
  · simp only [coeffRow, Fin.snoc_castSucc, Pi.neg_apply]
    exact ((measurable_pi_apply j).comp hv).neg

lemma measurableSet_coeffGood (T : ℝ) : MeasurableSet {g : (Fin (p + 1) × Fin p) × Bool → ℝ | CoeffGood T g} := by
  have h1 : Continuous fun g => (noiseZ (p := p) g).det := continuous_noiseZ.matrix_det
  refine MeasurableSet.inter (isOpen_ne_fun h1 continuous_const).measurableSet ?_
  change MeasurableSet {g : (Fin (p + 1) × Fin p) × Bool → ℝ |
    ∀ j, ‖((noiseZ g).updateRow j (noiseB g)).det‖ ≤ T * ‖(noiseZ g).det‖}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (isClosed_le
    (continuous_noiseZ.matrix_updateRow j continuous_noiseB).matrix_det.norm (continuous_const.mul h1.norm)).measurableSet

omit [Fintype R] in
lemma continuous_pivotPart : Continuous (pivotPart (R := R) (p := p)) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype N] in
lemma measurable_wRow (V : N → R → ℂ) (i : N) : Measurable fun g => wRow (p := p) V g i := by
  unfold wRow
  refine Finset.measurable_fun_sum _ fun q _ => ?_
  refine (Measurable.mul ?_ measurable_const).mul (continuous_cg_apply _).measurable
  exact (measurable_pi_apply q.1).comp (measurable_coeffRow.comp continuous_pivotPart.measurable)

/-- The linear form of the orthogonal part with the coefficient row `c`. -/
def orthForm (V : N → R → ℂ) (c : Fin (p + 1) → ℂ) (i : N) (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) : ℂ :=
  ∑ q : Fin (p + 1) × R, c q.1 * V i q.2 * cg g (q.1, Sum.inr q.2)

omit [Fintype R] in
lemma injective_orthCoord : Function.Injective fun q : Fin (p + 1) × R => (q.1, (Sum.inr q.2 : Fin p ⊕ R)) := by
  intro a b h
  have h1 := Prod.ext_iff.1 h
  exact Prod.ext h1.1 (Sum.inr_injective h1.2)

omit [Fintype N] in
lemma sum_normSq_orthCoeff (V : N → R → ℂ) (c : Fin (p + 1) → ℂ) (i : N) :
    ∑ q : Fin (p + 1) × R, ‖c q.1 * V i q.2‖ ^ 2 = (∑ a, ‖c a‖ ^ 2) * ∑ r, ‖V i r‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by rw [norm_mul, mul_pow]

omit [Fintype N] in
lemma wRow_merge (V : N → R → ℂ) (i : N) (s : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → Prop) [DecidablePred s]
    (hs : ∀ x, s x ↔ x.1.2.isRight) (g g' : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) :
    pivotPart (merge s g g') = pivotPart g ∧
      wRow V (merge s g g') i = orthForm V (coeffRow (pivotPart g)) i g' := by
  have h1 : pivotPart (merge s g g') = pivotPart g := by
    funext x
    simp only [pivotPart, merge]
    rw [ite_eq_right]
    rw [hs]
    simp
  refine ⟨h1, ?_⟩
  unfold wRow orthForm
  rw [h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [cg_merge s (fun y => y.2.isRight) hs]
  exact ite_eq_left rfl

omit [Fintype N] in
/-- The sum of squares of `w` over `S` is at most `τ²` outside a small probability. -/
lemma measure_sum_wRow (V : N → R → ℂ) (S : Finset N) {T K τ : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    (hc : ∀ g : (Fin (p + 1) × Fin p) × Bool → ℝ, CoeffGood T g → ∑ a, ‖coeffRow g a‖ ^ 2 ≤ K) :
    stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool)
        {g | CoeffGood T (pivotPart g) ∧ τ ^ 2 < ∑ i ∈ S, ‖wRow V g i‖ ^ 2} ≤
      ENNReal.ofReal (2 * K * (∑ i ∈ S, ∑ r, ‖V i r‖ ^ 2) / τ ^ 2) := by
  have hm : MeasurableSet {g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ |
      CoeffGood T (pivotPart g) ∧ τ ^ 2 < ∑ i ∈ S, ‖wRow V g i‖ ^ 2} :=
    (continuous_pivotPart.measurable (measurableSet_coeffGood T)).inter
      (measurableSet_lt measurable_const
        (Finset.measurable_fun_sum _ fun i _ => (measurable_wRow V i).norm.pow_const 2))
  refine measure_resample_le (fun x => x.1.2.isRight) hm fun g => ?_
  by_cases hg : CoeffGood T (pivotPart g)
  swap
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun g' hg' => hg ?_) measure_empty) zero_le
    have h1 : pivotPart (merge (fun x => x.1.2.isRight) g g') = pivotPart g := by
      funext x
      simp [pivotPart, merge]
    exact h1 ▸ hg'.1
  set c := coeffRow (pivotPart g) with hcdef
  have hf : ∀ i, Measurable fun g' : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ =>
      ENNReal.ofReal (‖orthForm V c i g'‖ ^ 2) := by
    intro i
    have h : Continuous (orthForm V c i) :=
      continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_cg_apply _)
    exact (h.norm.pow 2).measurable.ennreal_ofReal
  have h1 : ∫⁻ g', ∑ i ∈ S, ENNReal.ofReal (‖orthForm V c i g'‖ ^ 2)
      ∂stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool) ≤
      ENNReal.ofReal (2 * K * ∑ i ∈ S, ∑ r, ‖V i r‖ ^ 2) := by
    rw [lintegral_finsetSum _ fun i _ => hf i, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold orthForm
    rw [lintegral_normSq_form injective_orthCoord, sum_normSq_orthCoeff]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc _ hg)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  have h2 := mul_meas_ge_le_lintegral (μ := stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool))
    (Finset.measurable_fun_sum S fun i _ => hf i) (ENNReal.ofReal (τ ^ 2))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun g' hg' => ?_) _) (h2.trans h1)
  have h3 : ∑ i ∈ S, ‖wRow V (merge (fun x => x.1.2.isRight) g g') i‖ ^ 2 = ∑ i ∈ S, ‖orthForm V c i g'‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [(wRow_merge V i _ (fun _ => Iff.rfl) g g').2]
  change ENNReal.ofReal (τ ^ 2) ≤ ∑ i ∈ S, ENNReal.ofReal (‖orthForm V c i g'‖ ^ 2)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← h3]
  exact ENNReal.ofReal_le_ofReal hg'.2.le

omit [Fintype N] in
/-- At most half of the sites of `D` have `|w_{j x}| < r`, outside a small probability. -/
lemma measure_count_wRow {X : Type*} (V : N → R → ℂ) (D : Finset X) (j : X → N) {T r σ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hV : ∀ x ∈ D, σ ^ 2 ≤ ∑ a, ‖V (j x) a‖ ^ 2)
    (hc : ∀ g : (Fin (p + 1) × Fin p) × Bool → ℝ, CoeffGood T g → 1 ≤ ∑ a, ‖coeffRow g a‖ ^ 2) :
    stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool)
        {g | CoeffGood T (pivotPart g) ∧ D.card < 2 * (D.filter fun x => ‖wRow V g (j x)‖ < r).card} ≤
      ENNReal.ofReal (2 * r / σ) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  have hD0 : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hcount : ∀ g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ,
      ((D.filter fun x => ‖wRow V g (j x)‖ < r).card : ℝ≥0∞) =
        ∑ x ∈ D, {g | ‖wRow V g (j x)‖ < r}.indicator 1 g := by
    intro g
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]
  have hs : ∀ x, MeasurableSet {g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ | ‖wRow V g (j x)‖ < r} := fun x =>
    measurableSet_lt (measurable_wRow V _).norm measurable_const
  have hm : MeasurableSet {g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ |
      CoeffGood T (pivotPart g) ∧ D.card < 2 * (D.filter fun x => ‖wRow V g (j x)‖ < r).card} := by
    refine (continuous_pivotPart.measurable (measurableSet_coeffGood T)).inter ?_
    have h : Measurable fun g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ =>
        (D.filter fun x => ‖wRow V g (j x)‖ < r).card := by
      simp only [Finset.card_filter]
      exact Finset.measurable_fun_sum _ fun x _ => Measurable.ite (hs x) measurable_const measurable_const
    exact measurableSet_lt measurable_const (h.const_mul 2)
  refine measure_resample_le (fun x => x.1.2.isRight) hm fun g => ?_
  by_cases hg : CoeffGood T (pivotPart g)
  swap
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun g' hg' => hg ?_) measure_empty) zero_le
    have h1 : pivotPart (merge (fun x => x.1.2.isRight) g g') = pivotPart g := by
      funext x
      simp [pivotPart, merge]
    exact h1 ▸ hg'.1
  set c := coeffRow (pivotPart g) with hcdef
  set μ := stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool) with hμ
  have hf : ∀ i, Continuous (orthForm (p := p) V c i) := fun i =>
    continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_cg_apply _)
  have hB : ∀ x, MeasurableSet {g' : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ | ‖orthForm V c (j x) g'‖ < r} :=
    fun x => measurableSet_lt (hf _).norm.measurable measurable_const
  have h1 : ∀ x ∈ D, μ {g' | ‖orthForm V c (j x) g'‖ < r} ≤ ENNReal.ofReal (r / σ) := by
    intro x hx
    have h2 : σ ^ 2 ≤ ∑ q : Fin (p + 1) × R, ‖c q.1 * V (j x) q.2‖ ^ 2 := by
      rw [sum_normSq_orthCoeff]
      exact (hV x hx).trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hc _ hg))
    have h3 := measure_small_form (ι := Fin (p + 1) × R) injective_orthCoord (fun q => c q.1 * V (j x) q.2)
      (lt_of_lt_of_le (pow_pos hσ 2) h2) r
    refine (measure_mono fun g' hg' => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact (Complex.abs_re_le_norm _).trans_lt hg'
    · exact div_le_div_of_nonneg_left hr.le hσ ((Real.le_sqrt hσ.le ((sq_nonneg _).trans h2)).2 h2)
  have h4 : ∫⁻ g', ∑ x ∈ D, {g' | ‖orthForm V c (j x) g'‖ < r}.indicator 1 g' ∂μ ≤
      ENNReal.ofReal (D.card * (r / σ)) := by
    rw [lintegral_finsetSum _ fun x _ => measurable_one.indicator (hB x), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [lintegral_indicator_one (hB x)]
    exact h1 x hx
  have h5 := mul_meas_ge_le_lintegral (μ := μ)
    (Finset.measurable_fun_sum D fun x _ => measurable_one.indicator (hB x)) (ENNReal.ofReal (D.card / 2))
  have e : ENNReal.ofReal (2 * r / σ) = ENNReal.ofReal (D.card * (r / σ)) / ENNReal.ofReal (D.card / 2) := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun g' hg' => ?_) _) (h5.trans h4)
  have h6 : (D.filter fun x => ‖wRow V (merge (fun x => x.1.2.isRight) g g') (j x)‖ < r) =
      D.filter fun x => ‖orthForm V c (j x) g'‖ < r :=
    Finset.filter_congr fun x _ => by rw [(wRow_merge V (j x) _ (fun _ => Iff.rfl) g g').2]
  have h7 := hg'.2
  rw [h6] at h7
  change ENNReal.ofReal (D.card / 2) ≤ ∑ x ∈ D, {g' | ‖orthForm V c (j x) g'‖ < r}.indicator 1 g'
  have h8 : ((D.filter fun x => ‖orthForm V c (j x) g'‖ < r).card : ℝ≥0∞) =
      ∑ x ∈ D, {g' | ‖orthForm V c (j x) g'‖ < r}.indicator 1 g' := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]
  rw [← h8, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (D.card : ℝ) < 2 * (D.filter fun x => ‖orthForm V c (j x) g'‖ < r).card := by exact_mod_cast h7
  linarith

/-- The good event for the auxiliary rows. -/
def RowsGood {X : Type*} (V : N → R → ℂ) (S₁ S₂ : Finset N) (D : Finset X) (j : X → N) (T τ₁ τ₂ r : ℝ)
    (g : (Fin (p + 1) × (Fin p ⊕ R)) × Bool → ℝ) : Prop :=
  CoeffGood T (pivotPart g) ∧ ∑ i ∈ S₁, ‖wRow V g i‖ ^ 2 ≤ τ₁ ^ 2 ∧ ∑ i ∈ S₂, ‖wRow V g i‖ ^ 2 ≤ τ₂ ^ 2 ∧
    2 * (D.filter fun x => ‖wRow V g (j x)‖ < r).card ≤ D.card

omit [Fintype N] in
lemma measure_not_rowsGood {X : Type*} (V : N → R → ℂ) (S₁ S₂ : Finset N) (D : Finset X) (j : X → N)
    {T s τ₁ τ₂ r σ : ℝ} (hT : 0 < T) (hs : 0 < s) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hσ : 0 < σ) (hr : 0 < r)
    (hV : ∀ x ∈ D, σ ^ 2 ≤ ∑ a, ‖V (j x) a‖ ^ 2) :
    stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool) {g | ¬ RowsGood V S₁ S₂ D j T τ₁ τ₂ r g} ≤
      ENNReal.ofReal (p * (s + 2 / (T * s) ^ 2)) +
        ENNReal.ofReal (2 * (1 + p * T ^ 2) * (∑ i ∈ S₁, ∑ a, ‖V i a‖ ^ 2) / τ₁ ^ 2) +
        ENNReal.ofReal (2 * (1 + p * T ^ 2) * (∑ i ∈ S₂, ∑ a, ‖V i a‖ ^ 2) / τ₂ ^ 2) +
        ENNReal.ofReal (2 * r / σ) := by
  set μ := stdGaussianVec ((Fin (p + 1) × (Fin p ⊕ R)) × Bool) with hμ
  have hK : (0 : ℝ) ≤ 1 + p * T ^ 2 := by positivity
  have h0 : μ {g | ¬ CoeffGood T (pivotPart g)} ≤ ENNReal.ofReal (p * (s + 2 / (T * s) ^ 2)) := by
    have hinj : Function.Injective fun x : (Fin (p + 1) × Fin p) × Bool =>
        (((x.1.1, Sum.inl x.1.2), x.2) : (Fin (p + 1) × (Fin p ⊕ R)) × Bool) := by
      intro a b h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2
    refine le_trans ?_ (measure_not_coeffGood (p := p) hT hs)
    rw [← map_comp_injective hinj]
    exact Measure.le_map_apply continuous_pivotPart.measurable.aemeasurable {g | ¬ CoeffGood T g}
  have h1 := measure_sum_wRow (p := p) V S₁ hτ₁ hK fun g hg => (sum_normSq_coeffRow hg).2
  have h2 := measure_sum_wRow (p := p) V S₂ hτ₂ hK fun g hg => (sum_normSq_coeffRow hg).2
  have h3 := measure_count_wRow (p := p) V D j (T := T) hσ hr hV fun g hg => (sum_normSq_coeffRow hg).1
  rw [← hμ] at h1 h2 h3
  refine (measure_mono (t := (({g | ¬ CoeffGood T (pivotPart g)} ∪
    {g | CoeffGood T (pivotPart g) ∧ τ₁ ^ 2 < ∑ i ∈ S₁, ‖wRow V g i‖ ^ 2}) ∪
    {g | CoeffGood T (pivotPart g) ∧ τ₂ ^ 2 < ∑ i ∈ S₂, ‖wRow V g i‖ ^ 2}) ∪
    {g | CoeffGood T (pivotPart g) ∧ D.card < 2 * (D.filter fun x => ‖wRow V g (j x)‖ < r).card}) fun g hg => ?_).trans
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add h0 h1)) h2)) h3))
  by_cases hC : CoeffGood T (pivotPart g)
  swap
  · exact Or.inl (Or.inl (Or.inl hC))
  by_cases hA : τ₁ ^ 2 < ∑ i ∈ S₁, ‖wRow V g i‖ ^ 2
  · exact Or.inl (Or.inl (Or.inr ⟨hC, hA⟩))
  by_cases hB : τ₂ ^ 2 < ∑ i ∈ S₂, ‖wRow V g i‖ ^ 2
  · exact Or.inl (Or.inr ⟨hC, hB⟩)
  by_cases hD : D.card < 2 * (D.filter fun x => ‖wRow V g (j x)‖ < r).card
  · exact Or.inr ⟨hC, hD⟩
  exact absurd ⟨hC, not_lt.1 hA, not_lt.1 hB, not_lt.1 hD⟩ hg

end QD.M8Corner
