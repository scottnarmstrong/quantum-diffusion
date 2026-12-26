module

public import QD.Proofs.ItoIntegralExists.Brownian
public import QD.Proofs.ItoIntegralExists.Mart

/-!
# Elementary stochastic integrals against a Brownian family and their brackets

For a monotone grid `g : ℕ → ℝ≥0` and coefficients `ξ k i` measurable for `ℱ (g k)` and bounded,
`cellInt g n ξ B t = ∑_{k<n} ∑ᵢ ξ k i (Bᵢ(t ∧ g (k+1)) - Bᵢ(t ∧ g k))` and
`cellQV g n ξ η t = ∑_{k<n} ∑ᵢ ξ k i η k i (t ∧ g (k+1) - t ∧ g k)`.
Against a Brownian family `W`: `cellInt g n ξ W` and `cellInt g n ξ W * cellInt g n η W - cellQV g n ξ η` are martingales
(`martingale_cellInt`, `martingale_cellInt_mul`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- `∑_{k<n} ∑ᵢ ξ k i (Bᵢ(t ∧ g (k+1)) - Bᵢ(t ∧ g k))`. -/
noncomputable def cellInt [Fintype κ] (g : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i, ξ k i ω * (B i (min t (g (k + 1))) ω - B i (min t (g k)) ω)

/-- `∑_{k<n} ∑ᵢ ξ k i η k i (t ∧ g (k+1) - t ∧ g k)`. -/
noncomputable def cellQV [Fintype κ] (g : ℕ → ℝ≥0) (n : ℕ) (ξ η : ℕ → κ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i, ξ k i ω * η k i ω * ((min t (g (k + 1)) : ℝ) - (min t (g k) : ℝ))

/-- Admissible coefficients: `ξ k i` is `ℱ (g k)`-measurable and bounded. -/
def IsCellCoeff (ℱ : Filtration ℝ≥0 mΩ) (g : ℕ → ℝ≥0) (ξ : ℕ → κ → Ω → ℝ) : Prop :=
  (∀ k i, Measurable[ℱ (g k)] (ξ k i)) ∧ ∃ C, ∀ k i ω, |ξ k i ω| ≤ C

/-! ### Martingales built from a Brownian family -/

theorem martingale_finset_sum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ j ∈ s, Martingale (X j) ℱ P) : Martingale (fun t ω ↦ ∑ j ∈ s, X j t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero (E := ℝ) ℱ P
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

theorem setIntegral_eq_of_integral_indicator_mul {A : Set Ω} (hA : MeasurableSet A) {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (h : ∫ ω, A.indicator (1 : Ω → ℝ) ω * (X ω - Y ω) ∂P = 0) : ∫ ω in A, X ω ∂P = ∫ ω in A, Y ω ∂P := by
  rw [← sub_eq_zero, ← integral_sub hX.integrableOn hY.integrableOn, ← integral_indicator hA, ← h]
  congr 1
  funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem integral_lin4 {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 P) (h2 : Integrable f2 P)
    (h3 : Integrable f3 P) (h4 : Integrable f4 P) (c : ℝ) :
    ∫ ω, (f1 ω + f2 ω + f3 ω - c * f4 ω) ∂P =
      ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P + ∫ ω, f3 ω ∂P - c * ∫ ω, f4 ω ∂P := by
  rw [integral_sub (f := fun ω ↦ f1 ω + f2 ω + f3 ω) (g := fun ω ↦ c * f4 ω) ((h1.add h2).add h3)
    (h4.const_mul c), integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) (h1.add h2) h3,
    integral_add h1 h2, integral_const_mul]

theorem measurable_indicator_one' {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (A.indicator (1 : Ω → ℝ)) :=
  measurable_one.indicator hA

instance instHolderTriple442 : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

theorem martingale_W (hW : IsBrownianFamily P ℱ W) (i : κ) : Martingale (W i) ℱ P := by
  have := bm_prob hW
  have hint : ∀ t, Integrable (W i t) P := fun t ↦ (bm_memLp hW i t ENNReal.one_ne_top).integrable le_rfl
  refine martingale_of_setIntegral_eq (fun t ↦ (bm_measurable hW i t).stronglyMeasurable) hint
    fun s t hst A hA ↦ setIntegral_eq_of_integral_indicator_mul ((ℱ.le s) _ hA) (hint t) (hint s) ?_
  exact bm_integral_mul_incr hW hst (measurable_indicator_one' (m := ℱ s) hA) i

theorem bm_memLp_mul (hW : IsBrownianFamily P ℱ W) (i j : κ) (s t : ℝ≥0) :
    MemLp (fun ω ↦ W i s ω * W j t ω) 2 P :=
  (bm_memLp hW i s (p := 4) (by norm_num)).mul (bm_memLp hW j t (p := 4) (by norm_num))

theorem martingale_WW (hW : IsBrownianFamily P ℱ W) [DecidableEq κ] (i j : κ) :
    Martingale (fun t ω ↦ W i t ω * W j t ω - if i = j then (t : ℝ) else 0) ℱ P := by
  have := bm_prob hW
  have hint : ∀ t, Integrable (fun ω ↦ W i t ω * W j t ω - if i = j then (t : ℝ) else 0) P := fun t ↦
    ((bm_memLp_mul hW i j t t).integrable one_le_two).sub (integrable_const _)
  refine martingale_of_setIntegral_eq (fun t ↦ ?_) hint fun s t hst A hA ↦
    setIntegral_eq_of_integral_indicator_mul ((ℱ.le s) _ hA) (hint t) (hint s) ?_
  · exact ((bm_measurable hW i t).mul (bm_measurable hW j t)).sub measurable_const |>.stronglyMeasurable
  · set ind : Ω → ℝ := A.indicator 1 with hind
    have hm : Measurable[ℱ s] ind := measurable_indicator_one' (m := ℱ s) hA
    have hindi : Integrable ind P := (integrable_const (1 : ℝ)).indicator ((ℱ.le s) _ hA)
    have hindb : ∀ ω, ‖ind ω‖ ≤ 1 := fun ω ↦ by
      simp only [hind, Set.indicator]; split_ifs <;> simp
    have h1 := bm_integral_mul_incr_mul_incr hW hst hm i j
    have h2 := bm_integral_mul_incr hW hst (hm.mul (bm_measurable hW i s)) j
    have h3 := bm_integral_mul_incr hW hst (hm.mul (bm_measurable hW j s)) i
    have hiA : ∫ ω, ind ω ∂P = P.real A := integral_indicator_one ((ℱ.le s) _ hA)
    have hI1 := bm_integrable_mul_incr_mul_incr hW hst hm hindi i j
    have hI2 := bm_integrable_mul_incr hW hst (hm.mul (bm_measurable hW i s))
      (((bm_memLp hW i s ENNReal.one_ne_top).integrable le_rfl).bdd_mul (c := 1)
        (hm.mono (ℱ.le s) le_rfl).aestronglyMeasurable (Eventually.of_forall hindb)) j
    have hI3 := bm_integrable_mul_incr hW hst (hm.mul (bm_measurable hW j s))
      (((bm_memLp hW j s ENNReal.one_ne_top).integrable le_rfl).bdd_mul (c := 1)
        (hm.mono (ℱ.le s) le_rfl).aestronglyMeasurable (Eventually.of_forall hindb)) i
    have key := integral_lin4 hI1 hI2 hI3 hindi (if i = j then (t : ℝ) - s else 0)
    simp only [Pi.mul_apply] at key h2 h3
    rw [h1, h2, h3] at key
    rw [← sub_eq_zero.mpr (rfl : (0 : ℝ) = 0)]
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans (key.trans (by ring))
    simp only [hind]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.one_apply]
      split_ifs <;> ring
    · simp only [Set.indicator_of_notMem hω]
      ring

/-- A coefficient times the increment of a square-integrable martingale over the cell `[c, d]`. -/
theorem martingale_cell [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) {c d : ℝ≥0} (hcd : c ≤ d) {Z : Ω → ℝ} (hZ : @StronglyMeasurable Ω ℝ _ (ℱ c) Z)
    (hZ2 : MemLp Z 2 P) :
    Martingale (fun t ω ↦ Z ω * (M (min t d) ω - M (min t c) ω)) ℱ P := by
  have h := (martingale_mul_incr hM hM2 hZ hZ2).sub (martingale_mul_incr hM hM2 (hZ.mono (ℱ.mono hcd)) hZ2)
  refine h.congr ?_ fun t ↦ Eventually.of_forall fun ω ↦ ?_
  · intro t
    by_cases htc : t ≤ c
    · have : (fun ω ↦ Z ω * (M (min t d) ω - M (min t c) ω)) = fun _ ↦ 0 := by
        funext ω; simp [min_eq_left htc, min_eq_left (htc.trans hcd)]
      change @StronglyMeasurable Ω ℝ _ (ℱ t) (fun ω ↦ Z ω * (M (min t d) ω - M (min t c) ω))
      rw [this]
      exact stronglyMeasurable_const
    · have hct : c ≤ t := le_of_not_ge htc
      exact (hZ.mono (ℱ.mono hct)).mul (((hM.stronglyAdapted _).mono (ℱ.mono (min_le_left t d))).sub
        ((hM.stronglyAdapted _).mono (ℱ.mono (min_le_left t c))))
  · simp only [Pi.sub_apply]
    ring

theorem memLp_two_of_bound [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z : Ω → ℝ}
    (hZ : Measurable[m] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) : MemLp Z 2 P :=
  MemLp.of_bound (hZ.mono hm le_rfl).aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC ω)

theorem memLp_bdd_mul [IsFiniteMeasure P] {Z X : Ω → ℝ} (hZm : AEStronglyMeasurable Z P) {C : ℝ}
    (hZ : ∀ ω, |Z ω| ≤ C) (hX : MemLp X 2 P) : MemLp (fun ω ↦ Z ω * X ω) 2 P :=
  (memLp_top_of_bound hZm C (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ ω)).mul hX

theorem IsCellCoeff.memLp [IsFiniteMeasure P] {g : ℕ → ℝ≥0} {ξ : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ)
    (k : ℕ) (i : κ) : MemLp (ξ k i) 2 P := by
  obtain ⟨C, hC⟩ := hξ.2
  exact memLp_two_of_bound (ℱ.le _) (hξ.1 k i) (hC k i)

/-- The elementary integral against a Brownian family is a martingale. -/
theorem martingale_cellInt [Fintype κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0} (hg : Monotone g)
    (n : ℕ) {ξ : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) : Martingale (cellInt g n ξ W) ℱ P := by
  have := bm_prob hW
  refine martingale_finset_sum _ fun k _ ↦ martingale_finset_sum _ fun i _ ↦ ?_
  exact martingale_cell (martingale_W hW i) (fun t ↦ bm_memLp hW i t (by norm_num))
    (hg (Nat.le_succ k)) (hξ.1 k i).stronglyMeasurable (hξ.memLp k i)

theorem memLp_cellInt [Fintype κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0} (n : ℕ) {ξ : ℕ → κ → Ω → ℝ}
    (hξ : IsCellCoeff ℱ g ξ) (t : ℝ≥0) : MemLp (cellInt g n ξ W t) 2 P := by
  have := bm_prob hW
  obtain ⟨C, hC⟩ := hξ.2
  unfold cellInt
  refine memLp_finsetSum _ fun k _ ↦ memLp_finsetSum _ fun i _ ↦ ?_
  exact memLp_bdd_mul ((hξ.1 k i).mono (ℱ.le _) le_rfl).aestronglyMeasurable (hC k i)
    (bm_memLp_incr hW i _ _ (p := 2) (by norm_num))

/-- The value of the `k`-th cell at the end of the cell. -/
noncomputable def cellEnd [Fintype κ] (g : ℕ → ℝ≥0) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ) (k : ℕ)
    (ω : Ω) : ℝ :=
  ∑ i, ξ k i ω * (B i (g (k + 1)) ω - B i (g k) ω)

theorem measurable_cellEnd [Fintype κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0} (hg : Monotone g)
    {ξ : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) (k : ℕ) : Measurable[ℱ (g (k + 1))] (cellEnd g ξ W k) := by
  unfold cellEnd
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((hξ.1 k i).mono (ℱ.mono (hg (Nat.le_succ k))) le_rfl).mul
    ((bm_measurable hW i _).sub ((bm_measurable hW i _).mono (ℱ.mono (hg (Nat.le_succ k))) le_rfl))

theorem memLp_cellEnd [Fintype κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0} {ξ : ℕ → κ → Ω → ℝ}
    (hξ : IsCellCoeff ℱ g ξ) (k : ℕ) : MemLp (cellEnd g ξ W k) 2 P := by
  have := bm_prob hW
  obtain ⟨C, hC⟩ := hξ.2
  unfold cellEnd
  refine memLp_finsetSum _ fun i _ ↦ ?_
  exact memLp_bdd_mul ((hξ.1 k i).mono (ℱ.le _) le_rfl).aestronglyMeasurable (hC k i)
    (bm_memLp_incr hW i _ _ (p := 2) (by norm_num))

/-- The `k`-th cell process. -/
noncomputable def cellProc [Fintype κ] (g : ℕ → ℝ≥0) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ) (k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, ξ k i ω * (B i (min t (g (k + 1))) ω - B i (min t (g k)) ω)

theorem cellInt_eq_sum [Fintype κ] (g : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : cellInt g n ξ B t ω = ∑ k ∈ Finset.range n, cellProc g ξ B k t ω := rfl

/-- Two different cells: the earlier one is frozen when the later one moves. -/
theorem cellProc_mul_of_lt [Fintype κ] {g : ℕ → ℝ≥0} (hg : Monotone g) (ξ η : ℕ → κ → Ω → ℝ)
    (B : κ → ℝ≥0 → Ω → ℝ) {k l : ℕ} (hkl : k < l) (t : ℝ≥0) (ω : Ω) :
    cellProc g ξ B k t ω * cellProc g η B l t ω =
      ∑ j, cellEnd g ξ B k ω * η l j ω * (B j (min t (g (l + 1))) ω - B j (min t (g l)) ω) := by
  unfold cellProc cellEnd
  by_cases htl : t ≤ g l
  · have h1 : min t (g (l + 1)) = t := min_eq_left (htl.trans (hg (Nat.le_succ l)))
    have h2 : min t (g l) = t := min_eq_left htl
    simp [h1, h2]
  · have hlt : g l ≤ t := le_of_not_ge htl
    have hk1 : g (k + 1) ≤ t := (hg hkl).trans hlt
    have h1 : min t (g (k + 1)) = g (k + 1) := min_eq_right hk1
    have h2 : min t (g k) = g k := min_eq_right ((hg (Nat.le_succ k)).trans hk1)
    simp only [h1, h2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

theorem martingale_cellProc_mul_of_ne [Fintype κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0}
    (hg : Monotone g) {ξ η : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) (hη : IsCellCoeff ℱ g η) {k l : ℕ}
    (hkl : k ≠ l) : Martingale (fun t ω ↦ cellProc g ξ W k t ω * cellProc g η W l t ω) ℱ P := by
  have := bm_prob hW
  have hcell : ∀ (ξ η : ℕ → κ → Ω → ℝ), IsCellCoeff ℱ g ξ → IsCellCoeff ℱ g η → ∀ k l, k < l →
      Martingale (fun t ω ↦ cellProc g ξ W k t ω * cellProc g η W l t ω) ℱ P := by
    intro ξ η hξ hη k l hkl
    simp only [cellProc_mul_of_lt hg ξ η W hkl]
    refine martingale_finset_sum _ fun j _ ↦ ?_
    obtain ⟨C, hC⟩ := hη.2
    refine martingale_cell (martingale_W hW j) (fun t ↦ bm_memLp hW j t (by norm_num))
      (hg (Nat.le_succ l)) ?_ ?_
    · exact (((measurable_cellEnd hW hg hξ k).mono (ℱ.mono (hg (Nat.succ_le_of_lt hkl))) le_rfl).mul
        (hη.1 l j)).stronglyMeasurable
    · exact (memLp_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)).mp
        (memLp_bdd_mul ((hη.1 l j).mono (ℱ.le _) le_rfl).aestronglyMeasurable (hC l j) (memLp_cellEnd hW hξ k))
  rcases lt_or_gt_of_ne hkl with h | h
  · exact hcell ξ η hξ hη k l h
  · have := hcell η ξ hη hξ l k h
    simpa only [mul_comm] using this

/-- The bracket of one cell with itself. -/
theorem martingale_cellProc_mul_self [Fintype κ] [DecidableEq κ] (hW : IsBrownianFamily P ℱ W)
    {g : ℕ → ℝ≥0} (hg : Monotone g) {ξ η : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) (hη : IsCellCoeff ℱ g η)
    (k : ℕ) :
    Martingale (fun t ω ↦ cellProc g ξ W k t ω * cellProc g η W k t ω -
      ∑ i, ξ k i ω * η k i ω * ((min t (g (k + 1)) : ℝ) - (min t (g k) : ℝ))) ℱ P := by
  have := bm_prob hW
  set c := g k with hc
  set d := g (k + 1) with hd
  have hcd : c ≤ d := hg (Nat.le_succ k)
  -- expand as a double sum over coordinates
  have hexp : ∀ t ω, cellProc g ξ W k t ω * cellProc g η W k t ω -
      ∑ i, ξ k i ω * η k i ω * ((min t d : ℝ) - (min t c : ℝ)) =
      ∑ i, ∑ j, ξ k i ω * η k j ω * ((W i (min t d) ω * W j (min t d) ω - if i = j then (min t d : ℝ) else 0) -
          (W i (min t c) ω * W j (min t c) ω - if i = j then (min t c : ℝ) else 0)) -
        ∑ i, ∑ j, (ξ k i ω * η k j ω * W i c ω) * (W j (min t d) ω - W j (min t c) ω) -
        ∑ i, ∑ j, (ξ k i ω * η k j ω * W j c ω) * (W i (min t d) ω - W i (min t c) ω) := by
    intro t ω
    unfold cellProc
    simp only [← hc, ← hd]
    rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : ξ k i ω * η k i ω * ((min t d : ℝ) - (min t c : ℝ)) =
        ∑ j, if i = j then ξ k i ω * η k j ω * ((min t d : ℝ) - (min t c : ℝ)) else 0 := by
      rw [Finset.sum_ite_eq]; simp
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases htc : t ≤ c
    · have h1 : min t d = t := min_eq_left (htc.trans hcd)
      have h2 : min t c = t := min_eq_left htc
      simp only [h1, h2]
      split_ifs <;> ring
    · have h2 : min t c = c := min_eq_right (le_of_not_ge htc)
      simp only [h2]
      split_ifs <;> ring
  simp only [hexp]
  have hcoef : ∀ i j, @StronglyMeasurable Ω ℝ _ (ℱ c) fun ω ↦ ξ k i ω * η k j ω :=
    fun i j ↦ ((hξ.1 k i).mul (hη.1 k j)).stronglyMeasurable
  obtain ⟨C, hC⟩ := hξ.2
  obtain ⟨D, hD⟩ := hη.2
  have hcoefb : ∀ i j ω, ‖ξ k i ω * η k j ω‖ ≤ C * D := fun i j ω ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hC k i ω) (hD k j ω) (abs_nonneg _) ((abs_nonneg _).trans (hC k i ω))
  have hcoef2 : ∀ i j, MemLp (fun ω ↦ ξ k i ω * η k j ω) 2 P := fun i j ↦
    MemLp.of_bound ((hcoef i j).mono (ℱ.le c)).aestronglyMeasurable (C * D)
      (Eventually.of_forall (hcoefb i j))
  refine ((martingale_finset_sum _ fun i _ ↦ martingale_finset_sum _ fun j _ ↦ ?_).sub
    (martingale_finset_sum _ fun i _ ↦ martingale_finset_sum _ fun j _ ↦ ?_)).sub
    (martingale_finset_sum _ fun i _ ↦ martingale_finset_sum _ fun j _ ↦ ?_)
  · exact martingale_cell (martingale_WW hW i j) (fun t ↦ (bm_memLp_mul hW i j t t).sub (memLp_const _))
      hcd (hcoef i j) (hcoef2 i j)
  · refine martingale_cell (martingale_W hW j) (fun t ↦ bm_memLp hW j t (by norm_num)) hcd
      ((hcoef i j).mul (bm_measurable hW i c).stronglyMeasurable) ?_
    exact memLp_bdd_mul ((hcoef i j).mono (ℱ.le c)).aestronglyMeasurable
      (fun ω ↦ by simpa [Real.norm_eq_abs] using hcoefb i j ω) (bm_memLp hW i c (p := 2) (by norm_num))
  · refine martingale_cell (martingale_W hW i) (fun t ↦ bm_memLp hW i t (by norm_num)) hcd
      ((hcoef i j).mul (bm_measurable hW j c).stronglyMeasurable) ?_
    exact memLp_bdd_mul ((hcoef i j).mono (ℱ.le c)).aestronglyMeasurable
      (fun ω ↦ by simpa [Real.norm_eq_abs] using hcoefb i j ω) (bm_memLp hW j c (p := 2) (by norm_num))

/-- `cellInt ξ · cellInt η - cellQV ξ η` is a martingale. -/
theorem martingale_cellInt_mul [Fintype κ] [DecidableEq κ] (hW : IsBrownianFamily P ℱ W) {g : ℕ → ℝ≥0}
    (hg : Monotone g) (n : ℕ) {ξ η : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) (hη : IsCellCoeff ℱ g η) :
    Martingale (fun t ω ↦ cellInt g n ξ W t ω * cellInt g n η W t ω - cellQV g n ξ η t ω) ℱ P := by
  have := bm_prob hW
  have hexp : ∀ t ω, cellInt g n ξ W t ω * cellInt g n η W t ω - cellQV g n ξ η t ω =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        (cellProc g ξ W k t ω * cellProc g η W l t ω -
          if k = l then ∑ i, ξ k i ω * η k i ω * ((min t (g (k + 1)) : ℝ) - (min t (g k) : ℝ)) else 0) := by
    intro t ω
    rw [cellInt_eq_sum, cellInt_eq_sum, Finset.sum_mul_sum, cellQV]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_range]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.mem_range.mp hk]
  simp only [hexp]
  refine martingale_finset_sum _ fun k _ ↦ martingale_finset_sum _ fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    simpa using martingale_cellProc_mul_self hW hg hξ hη k
  · simpa [hkl] using martingale_cellProc_mul_of_ne hW hg hξ hη hkl

end QD.ItoIntegralExists
