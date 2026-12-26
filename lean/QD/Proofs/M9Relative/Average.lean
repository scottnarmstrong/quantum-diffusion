module

public import QD.Lib.CoordLaw
public import QD.Lib.Walk
public import QD.Defs.M9.Replacement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The martingale differences of Lemma 14.13

"Order the boxes and let `𝒢_Ω` be the information through the current box. The differences
`Y_Ω = E[Y - Y^{(Ω)} | 𝒢_Ω]` ...". The coordinates are independent, so a conditional expectation is the integral over an independent
copy of the coordinates of the unrevealed boxes (`avg`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.Lib.CoordLaw
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M9Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Independent replacement under the product law -/

lemma measurable_replaceCoords (A : Finset (Fin 3 → ℤ)) :
    Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold replaceCoords
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

lemma measurePreserving_replaceCoords (A : Finset (Fin 3 → ℤ)) (t : ℝ≥0) :
    MeasurePreserving (fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2)
      ((coordLaw Λ M t).prod (coordLaw Λ M t)) (coordLaw Λ M t) := by
  refine ⟨measurable_replaceCoords A, ?_⟩
  unfold coordLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if (i.root.site).1 ∈ A then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if (i.root.site).1 ∈ A then s i else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    unfold replaceCoords
    split_ifs <;> simp
  rw [Measure.map_apply (measurable_replaceCoords A) (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma replaceCoords_empty (v v' : CubeDirection Λ M → ℝ) : replaceCoords ∅ v v' = v := by
  funext i
  simp [replaceCoords]

lemma replaceCoords_of_subset {A : Finset (Fin 3 → ℤ)} (h : Λ ⊆ A) (v v' : CubeDirection Λ M → ℝ) :
    replaceCoords A v v' = v' := by
  funext i
  exact ite_eq_left (h i.root.site.2)

lemma replaceCoords_union (A Q : Finset (Fin 3 → ℤ)) (v w u : CubeDirection Λ M → ℝ) :
    replaceCoords Q (replaceCoords A v w) u = replaceCoords (Q ∪ A) v (replaceCoords Q w u) := by
  funext i
  unfold replaceCoords
  by_cases hQ : (i.root.site).1 ∈ Q <;> by_cases hA : (i.root.site).1 ∈ A <;> simp [hQ, hA]

/-! ### Integrals of matrices -/

variable {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}

lemma stronglyMeasurable_matrix {G : α → Matrix Λ Λ ℂ} (hG : ∀ x y, Measurable fun z => G z x y) :
    StronglyMeasurable G := by
  have e : G = fun z => ∑ x, ∑ y, G z x y • Matrix.single x y (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (G z)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun x _ => Finset.stronglyMeasurable_fun_sum _ fun y _ =>
    (hG x y).stronglyMeasurable.smul_const _

lemma integrable_matrix [IsFiniteMeasure ν] {G : α → Matrix Λ Λ ℂ} (hG : ∀ x y, Measurable fun z => G z x y) {C : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) : Integrable G ν :=
  Integrable.of_bound (stronglyMeasurable_matrix hG).aestronglyMeasurable C (Filter.Eventually.of_forall hC)

lemma integral_entry {G : α → Matrix Λ Λ ℂ} (hG : Integrable G ν) (x y : Λ) :
    (∫ z, G z ∂ν) x y = ∫ z, G z x y ∂ν :=
  ((Matrix.entryLinearMap ℂ ℂ x y).toContinuousLinearMap.integral_comp_comm hG).symm

lemma hasZeroSums_integral {G : α → Matrix Λ Λ ℂ} (hG : Integrable G ν) (h : ∀ z, HasZeroSums (G z)) :
    HasZeroSums (∫ z, G z ∂ν) := by
  have hi : ∀ x y : Λ, Integrable (fun z => G z x y) ν := fun x y =>
    (Matrix.entryLinearMap ℂ ℂ x y).toContinuousLinearMap.integrable_comp hG
  constructor
  · funext x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, integral_entry hG]
    rw [← integral_finsetSum _ fun y _ => hi x y]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    have := congrFun (h z).1 x
    simpa [Matrix.mulVec, dotProduct] using this
  · funext y
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply, integral_entry hG]
    rw [← integral_finsetSum _ fun x _ => hi x y]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    have := congrFun (h z).2 y
    simpa [Matrix.vecMul, dotProduct] using this

/-! ### Averages over the unrevealed coordinates -/

/-- A measurable matrix function of the coordinates with both sums zero and norm at most `μ`. -/
structure Bdd (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (μ : ℝ) : Prop where
  meas : ∀ x y, Measurable fun v => Y v x y
  zero : ∀ v, HasZeroSums (Y v)
  norm : ∀ v, ‖Y v‖ ≤ μ

/-- The integral of `Y` over an independent copy of the coordinates of the sites of `A`. -/
noncomputable def avg (t : ℝ≥0) (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (A : Finset (Fin 3 → ℤ))
    (v : CubeDirection Λ M → ℝ) : Matrix Λ Λ ℂ :=
  ∫ w, Y (replaceCoords A v w) ∂coordLaw Λ M t

variable {t : ℝ≥0} {Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ} {μ : ℝ}

lemma integrable_replace (h : Bdd Y μ) [IsFiniteMeasure ν] {f : α → CubeDirection Λ M → ℝ} (hf : Measurable f) :
    Integrable (fun z => Y (f z)) ν :=
  integrable_matrix (fun x y => (h.meas x y).comp hf) fun _ => h.norm _

lemma integrable_avg (h : Bdd Y μ) (A : Finset (Fin 3 → ℤ)) (v : CubeDirection Λ M → ℝ) :
    Integrable (fun w => Y (replaceCoords A v w)) (coordLaw Λ M t) :=
  integrable_replace h ((measurable_replaceCoords A).comp measurable_prodMk_left)

lemma norm_avg_le (h : Bdd Y μ) (A : Finset (Fin 3 → ℤ)) (v : CubeDirection Λ M → ℝ) : ‖avg t Y A v‖ ≤ μ := by
  refine (norm_integral_le_of_norm_le_const (C := μ) (Filter.Eventually.of_forall fun _ => h.norm _)).trans ?_
  simp

lemma hasZeroSums_avg (h : Bdd Y μ) (A : Finset (Fin 3 → ℤ)) (v : CubeDirection Λ M → ℝ) :
    HasZeroSums (avg t Y A v) :=
  hasZeroSums_integral (integrable_avg h A v) fun _ => h.zero _

lemma avg_empty (v : CubeDirection Λ M → ℝ) : avg t Y ∅ v = Y v := by
  simp [avg, replaceCoords_empty]

lemma avg_of_subset {A : Finset (Fin 3 → ℤ)} (hA : Λ ⊆ A) (v : CubeDirection Λ M → ℝ) :
    avg t Y A v = ∫ w, Y w ∂coordLaw Λ M t := by
  simp [avg, replaceCoords_of_subset hA]

/-- The difference of two consecutive averages, as one integral of the change made by replacing the box `Q`. -/
lemma avg_sub_avg (h : Bdd Y μ) (A Q : Finset (Fin 3 → ℤ)) (v : CubeDirection Λ M → ℝ) :
    avg t Y A v - avg t Y (Q ∪ A) v =
      ∫ z, (Y (replaceCoords A v z.1) - Y (replaceCoords Q (replaceCoords A v z.1) z.2))
        ∂(coordLaw Λ M t).prod (coordLaw Λ M t) := by
  have m1 : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A v z.1 :=
    (measurable_replaceCoords A).comp (measurable_const.prodMk measurable_fst)
  have m2 : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
      replaceCoords Q (replaceCoords A v z.1) z.2 :=
    (measurable_replaceCoords Q).comp (m1.prodMk measurable_snd)
  rw [integral_sub (integrable_replace h m1) (integrable_replace h m2)]
  congr 1
  · unfold avg
    rw [integral_fun_fst (fun w => Y (replaceCoords A v w))]
    simp
  · unfold avg
    have hmp := measurePreserving_replaceCoords (Λ := Λ) (M := M) Q t
    simp only [replaceCoords_union]
    conv_lhs => rw [← hmp.map_eq]
    refine integral_map hmp.measurable.aemeasurable ?_
    rw [hmp.map_eq]
    exact (integrable_avg h (Q ∪ A) v).aestronglyMeasurable

/-! ### Localization of one difference -/

/-- The pairs on which the change made by replacing `Q` is not localized in `B` up to `ε`. -/
def badSet (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (Q B : Finset (Fin 3 → ℤ)) (ε : ℝ) :
    Set ((CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ)) :=
  {z | ¬ IsLocalizedWithin B ε (Y z.1 - Y (replaceCoords Q z.1 z.2))}

lemma measurableSet_badSet (h : Bdd Y μ) (Q B : Finset (Fin 3 → ℤ)) (ε : ℝ) : MeasurableSet (badSet Y Q B ε) := by
  have hm : ∀ x y, Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
      (Y z.1 - Y (replaceCoords Q z.1 z.2) -
        restrictSites B (Y z.1 - Y (replaceCoords Q z.1 z.2))) x y := by
    intro x y
    have h1 : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
        Y z.1 x y - Y (replaceCoords Q z.1 z.2) x y :=
      ((h.meas x y).comp measurable_fst).sub ((h.meas x y).comp (measurable_replaceCoords Q))
    simp only [restrictSites, Matrix.sub_apply, Matrix.of_apply]
    split_ifs
    · exact h1.sub h1
    · exact h1.sub measurable_const
  exact (measurableSet_le (stronglyMeasurable_matrix hm).norm.measurable measurable_const).compl

lemma prod_preimage_fst {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (κ : Measure β) (ρ : Measure γ) [SFinite ρ] {f : β → δ} (hf : Measurable f) {E : Set (δ × γ)}
    (hE : MeasurableSet E) :
    (κ.prod ρ) ((fun z => (f z.1, z.2)) ⁻¹' E) = ∫⁻ w, ρ (Prod.mk (f w) ⁻¹' E) ∂κ :=
  Measure.prod_apply (((hf.comp measurable_fst).prodMk measurable_snd) hE)

/-- The conditional probability of the exception, given the revealed coordinates of `v`. -/
noncomputable def condBad (t : ℝ≥0) (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (A Q B : Finset (Fin 3 → ℤ)) (ε : ℝ)
    (v : CubeDirection Λ M → ℝ) : ℝ≥0∞ :=
  (coordLaw Λ M t).prod (coordLaw Λ M t) ((fun z => (replaceCoords A v z.1, z.2)) ⁻¹' badSet Y Q B ε)

/-- The mean of the conditional probability is the probability, and Markov's inequality. -/
lemma measure_condBad_le (h : Bdd Y μ) (A Q B : Finset (Fin 3 → ℤ)) (ε : ℝ) {θ : ℝ≥0∞} (hθ : θ ≠ 0)
    (hθ' : θ ≠ ⊤) :
    coordLaw Λ M t {v | θ ≤ condBad t Y A Q B ε v} ≤
      (coordLaw Λ M t).prod (coordLaw Λ M t) (badSet Y Q B ε) / θ := by
  set ν := coordLaw Λ M t with hν
  set E := badSet Y Q B ε with hE
  have hEm : MeasurableSet E := measurableSet_badSet h Q B ε
  set g : (CubeDirection Λ M → ℝ) → ℝ≥0∞ := fun u => ν (Prod.mk u ⁻¹' E) with hg
  have hgm : Measurable g := measurable_measure_prodMk_left hEm
  have hR := measurable_replaceCoords (Λ := Λ) (M := M) A
  have hgR : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => g (replaceCoords A z.1 z.2) :=
    hgm.comp hR
  have e : ∀ v, condBad t Y A Q B ε v = ∫⁻ w, g (replaceCoords A v w) ∂ν := fun v =>
    prod_preimage_fst ν ν (f := replaceCoords A v) (hR.comp (measurable_const.prodMk measurable_id)) hEm
  have hm : Measurable (condBad t Y A Q B ε) := by
    rw [funext e]
    exact hgR.lintegral_prod_right'
  have hint : ∫⁻ v, condBad t Y A Q B ε v ∂ν = ν.prod ν E := by
    simp only [e]
    rw [← lintegral_prod _ hgR.aemeasurable, (measurePreserving_replaceCoords A t).lintegral_comp hgm,
      Measure.prod_apply hEm]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hθ) (Or.inl hθ'), mul_comm, ← hint]
  exact mul_meas_ge_le_lintegral hm θ

/-- An entry outside the enlargement of one difference is small when the conditional probability of the exception is. -/
lemma norm_entry_avg_sub_le (h : Bdd Y μ) (A Q B : Finset (Fin 3 → ℤ)) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (v : CubeDirection Λ M → ℝ) (hv : condBad t Y A Q B ε v ≤ ENNReal.ofReal θ) (x y : Λ)
    (hxy : ¬ (x.1 ∈ B ∧ y.1 ∈ B)) : ‖(avg t Y A v - avg t Y (Q ∪ A) v) x y‖ ≤ ε + 2 * μ * θ := by
  set ν := coordLaw Λ M t with hν
  set F : Set ((CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ)) :=
    (fun z => (replaceCoords A v z.1, z.2)) ⁻¹' badSet Y Q B ε with hF
  have m1 : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A v z.1 :=
    (measurable_replaceCoords A).comp (measurable_const.prodMk measurable_fst)
  have m2 : Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) =>
      replaceCoords Q (replaceCoords A v z.1) z.2 :=
    (measurable_replaceCoords Q).comp (m1.prodMk measurable_snd)
  have hFm : MeasurableSet F := (m1.prodMk measurable_snd) (measurableSet_badSet h Q B ε)
  have μ0 : 0 ≤ μ := (norm_nonneg _).trans (h.norm v)
  rw [avg_sub_avg h, integral_entry ((integrable_replace h m1).sub' (integrable_replace h m2))]
  have hb : Integrable (fun z => ε + F.indicator (fun _ => 2 * μ) z) (ν.prod ν) :=
    (integrable_const ε).add ((integrable_const (2 * μ)).indicator hFm)
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz]
      refine (QD.Lib.Walk.norm_entry_le_norm _ x y).trans ((norm_sub_le _ _).trans ?_)
      linarith only [h.norm (replaceCoords A v z.1), h.norm (replaceCoords Q (replaceCoords A v z.1) z.2), hε]
    · rw [Set.indicator_of_notMem hz, add_zero]
      have hl : IsLocalizedWithin B ε
          (Y (replaceCoords A v z.1) - Y (replaceCoords Q (replaceCoords A v z.1) z.2)) := not_not.1 hz
      refine le_trans ?_ hl
      refine le_trans (le_of_eq ?_) (QD.Lib.Walk.norm_entry_le_norm _ x y)
      simp [restrictSites, hxy]
  · rw [integral_add (integrable_const ε) ((integrable_const (2 * μ)).indicator hFm), integral_const,
      integral_indicator_const _ hFm]
    have h1 : (ν.prod ν).real F ≤ θ := ENNReal.toReal_le_of_le_ofReal hθ hv
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * μ by linarith only [μ0])
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith only [h2]

/-! ### The martingale differences -/

/-- **The decomposition** (proof of Lemma 14.13): outside a set of small probability, `Y - 𝔼Y` is a sum over the
boxes `e k` of matrices with both sums zero, norm at most `2μ`, and small entries outside `B k × B k`. -/
lemma exists_differences (h : Bdd Y μ) {K : ℕ} (e B : Fin K → Finset (Fin 3 → ℤ)) (hcover : ∀ x ∈ Λ, ∃ k, x ∈ e k)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 < θ) {δ : ℝ≥0∞}
    (hbad : ∀ k, (coordLaw Λ M t).prod (coordLaw Λ M t) (badSet Y (e k) (B k) ε) ≤ δ) :
    ∃ F : Set (CubeDirection Λ M → ℝ), coordLaw Λ M t F ≤ K * (δ / ENNReal.ofReal θ) ∧
      ∀ v ∉ F, ∃ Z : Fin K → Matrix Λ Λ ℂ, ∑ k, Z k = Y v - ∫ w, Y w ∂coordLaw Λ M t ∧
        (∀ k, HasZeroSums (Z k)) ∧ (∀ k, ‖Z k‖ ≤ 2 * μ) ∧
        ∀ k (x y : Λ), ¬ (x.1 ∈ B k ∧ y.1 ∈ B k) → ‖Z k x y‖ ≤ ε + 2 * μ * θ := by
  set rest : ℕ → Finset (Fin 3 → ℤ) := fun m => (Finset.univ.filter fun j : Fin K => m ≤ j.1).biUnion e with hrest
  have hstep : ∀ k : Fin K, e k ∪ rest (k.1 + 1) = rest k.1 := by
    intro k
    have h1 : (Finset.univ.filter fun j : Fin K => k.1 ≤ j.1) =
        insert k (Finset.univ.filter fun j : Fin K => k.1 + 1 ≤ j.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [hrest, h1, Finset.biUnion_insert]
  have h0 : Λ ⊆ rest 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := hcover x hx
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _⟩, hk⟩
  have hK : rest K = ∅ := by
    have h1 : (Finset.univ.filter fun j : Fin K => K ≤ j.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => not_le.2 j.2
    simp only [hrest, h1, Finset.biUnion_empty]
  refine ⟨⋃ k : Fin K, {v | ENNReal.ofReal θ ≤ condBad t Y (rest (k.1 + 1)) (e k) (B k) ε v}, ?_, ?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (δ / ENNReal.ofReal θ) fun k _ => ?_).trans_eq (by simp)
    exact (measure_condBad_le h _ _ _ _ (ENNReal.ofReal_pos.2 hθ).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hbad k) _)
  · intro v hv
    refine ⟨fun k => avg t Y (rest (k.1 + 1)) v - avg t Y (e k ∪ rest (k.1 + 1)) v, ?_,
      fun k => ?_, fun k => ?_, fun k x y hxy => ?_⟩
    · simp only [hstep]
      rw [Fin.sum_univ_eq_sum_range (fun m => avg t Y (rest (m + 1)) v - avg t Y (rest m) v),
        Finset.sum_range_sub (fun m => avg t Y (rest m) v), hK, avg_empty, avg_of_subset h0]
    · have h1 := hasZeroSums_avg (t := t) h (rest (k.1 + 1)) v
      have h2 := hasZeroSums_avg (t := t) h (e k ∪ rest (k.1 + 1)) v
      exact ⟨by rw [Matrix.sub_mulVec, h1.1, h2.1, sub_zero], by rw [Matrix.vecMul_sub, h1.2, h2.2, sub_zero]⟩
    · refine (norm_sub_le _ _).trans ?_
      linarith only [norm_avg_le (t := t) h (rest (k.1 + 1)) v, norm_avg_le (t := t) h (e k ∪ rest (k.1 + 1)) v]
    · refine norm_entry_avg_sub_le h _ _ _ hε hθ.le v ?_ x y hxy
      by_contra hc
      exact hv (Set.mem_iUnion.2 ⟨k, (not_le.1 hc).le⟩)

end QD.M9Relative
