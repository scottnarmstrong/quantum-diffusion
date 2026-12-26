module

public import QD.Proofs.ItoIntegralExists.Dyadic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# A weak maximal inequality for continuous martingales, and almost sure uniform convergence

`λ P(∃ t ≤ T, λ < |N t|) ≤ 𝔼 |N T|` for a martingale with almost surely continuous paths, from Doob's discrete inequality
(`maximal_ineq`) on dyadic grids. With Borel–Cantelli this gives almost sure locally uniform convergence of a sequence of
continuous processes whose consecutive differences are martingales with geometrically small first moments.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The filtration `ℱ ∘ σ` along a monotone sequence of times. -/
def alongF (ℱ : Filtration ℝ≥0 mΩ) {σ : ℕ → ℝ≥0} (hσ : Monotone σ) : Filtration ℕ mΩ :=
  ⟨fun k ↦ ℱ (σ k), fun _ _ h ↦ ℱ.mono (hσ h), fun _ ↦ ℱ.le _⟩

theorem martingale_along {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {σ : ℕ → ℝ≥0} (hσ : Monotone σ) :
    Martingale (fun k ↦ N (σ k)) (alongF ℱ hσ) P :=
  ⟨fun k ↦ hN.stronglyAdapted (σ k), fun _ _ hij ↦ hN.2 _ _ (hσ hij)⟩

theorem abs_le_posPart_add (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

/-- Doob's weak inequality along a monotone sequence of times. -/
theorem maximal_discrete [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {σ : ℕ → ℝ≥0}
    (hσ : Monotone σ) (n : ℕ) (lam : ℝ≥0) :
    (lam : ℝ≥0∞) * P {ω | ∃ k ≤ n, (lam : ℝ) < |N (σ k) ω|} ≤ ENNReal.ofReal (∫ ω, |N (σ n) ω| ∂P) := by
  have hf := martingale_along hN hσ
  have h1 := maximal_ineq hf.submartingale.pos (fun k ω ↦ by simp) (ε := lam) n
  have h2 := maximal_ineq hf.neg.submartingale.pos (fun k ω ↦ by simp) (ε := lam) n
  set A := {ω | (lam : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ posPart (fun k ↦ N (σ k)) k ω}
  set B := {ω | (lam : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ posPart (-fun k ↦ N (σ k)) k ω}
  have hsub : {ω | ∃ k ≤ n, (lam : ℝ) < |N (σ k) ω|} ⊆ A ∪ B := by
    rintro ω ⟨k, hk, hlt⟩
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rcases le_total 0 (N (σ k) ω) with h | h
    · left
      change (lam : ℝ) ≤ _
      refine Finset.le_sup'_of_le (fun k ↦ posPart (fun k ↦ N (σ k)) k ω) hk' ?_
      simp only [Pi.posPart_apply, posPart_def]
      rw [abs_of_nonneg h] at hlt
      exact le_max_of_le_left hlt.le
    · right
      change (lam : ℝ) ≤ _
      refine Finset.le_sup'_of_le (fun k ↦ posPart (-fun k ↦ N (σ k)) k ω) hk' ?_
      simp only [Pi.posPart_apply, Pi.neg_apply, posPart_def]
      rw [abs_of_nonpos h] at hlt
      exact le_max_of_le_left hlt.le
  have hI := (hN.integrable (σ n))
  have hint1 : ∫ ω in A, posPart (fun k ↦ N (σ k)) n ω ∂P ≤ ∫ ω, max (N (σ n) ω) 0 ∂P := by
    have := setIntegral_le_integral (s := A) (hI.pos_part) (Eventually.of_forall fun ω ↦ le_max_right _ _)
    refine this.trans_eq' ?_
    simp only [Pi.posPart_apply, posPart_def]
  have hint2 : ∫ ω in B, posPart (-fun k ↦ N (σ k)) n ω ∂P ≤ ∫ ω, max (-N (σ n) ω) 0 ∂P := by
    have := setIntegral_le_integral (s := B) (hI.neg.pos_part) (Eventually.of_forall fun ω ↦ le_max_right _ _)
    refine this.trans_eq' ?_
    simp only [Pi.posPart_apply, Pi.neg_apply, posPart_def]
  calc (lam : ℝ≥0∞) * P {ω | ∃ k ≤ n, (lam : ℝ) < |N (σ k) ω|}
      ≤ (lam : ℝ≥0∞) * (P A + P B) := by gcongr; exact (measure_mono hsub).trans (measure_union_le _ _)
    _ = lam * P A + lam * P B := mul_add _ _ _
    _ ≤ ENNReal.ofReal (∫ ω, max (N (σ n) ω) 0 ∂P) + ENNReal.ofReal (∫ ω, max (-N (σ n) ω) 0 ∂P) :=
      add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hint1)) (h2.trans (ENNReal.ofReal_le_ofReal hint2))
    _ = ENNReal.ofReal (∫ ω, |N (σ n) ω| ∂P) := by
      rw [← ENNReal.ofReal_add (integral_nonneg fun ω ↦ le_max_right (N (σ n) ω) 0)
        (integral_nonneg fun ω ↦ le_max_right (-N (σ n) ω) 0),
        ← integral_add (f := fun ω ↦ max (N (σ n) ω) 0) (g := fun ω ↦ max (-N (σ n) ω) 0)
          hI.pos_part hI.neg.pos_part]
      simp only [abs_le_posPart_add]

/-- Doob's weak inequality for a martingale with almost surely continuous paths. -/
theorem maximal_cont [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) (T lam : ℝ≥0) :
    (lam : ℝ≥0∞) * P {ω | ∃ t ≤ T, (lam : ℝ) < |N t ω|} ≤ ENNReal.ofReal (∫ ω, |N T ω| ∂P) := by
  let σ : ℕ → ℕ → ℝ≥0 := fun r k ↦ min T (dyadicGrid r k)
  have hσ : ∀ r, Monotone (σ r) := fun r a b h ↦ min_le_min_left _ (dyadicGrid_mono r h)
  let A : ℕ → Set Ω := fun r ↦ {ω | ∃ k, (lam : ℝ) < |N (σ r k) ω|}
  have hAmono : Monotone A := by
    refine monotone_nat_of_le_succ fun r ω ⟨k, hk⟩ ↦ ⟨2 * k, ?_⟩
    simpa only [σ, dyadicGrid_succ_level] using hk
  have hA : ∀ r, (lam : ℝ≥0∞) * P (A r) ≤ ENNReal.ofReal (∫ ω, |N T ω| ∂P) := by
    intro r
    set n := ⌈(2 ^ r : ℝ) * (T : ℝ)⌉₊
    have hn : σ r n = T := min_eq_left ((le_dyadicCeil r T).trans_eq (dyadicCeil_eq_grid r T))
    have hsub : A r ⊆ {ω | ∃ k ≤ n, (lam : ℝ) < |N (σ r k) ω|} := by
      rintro ω ⟨k, hk⟩
      rcases le_total k n with h | h
      · exact ⟨k, h, hk⟩
      · refine ⟨n, le_rfl, ?_⟩
        have : σ r k = T := min_eq_left ((hn.symm.trans_le (hσ r h)).trans (min_le_right _ _))
        rwa [hn, ← this]
    calc (lam : ℝ≥0∞) * P (A r) ≤ lam * P {ω | ∃ k ≤ n, (lam : ℝ) < |N (σ r k) ω|} := by
          gcongr
      _ ≤ _ := by simpa only [hn] using maximal_discrete hN (hσ r) n lam
  have hsub : {ω | ∃ t ≤ T, (lam : ℝ) < |N t ω|} ⊆ (⋃ r, A r) ∪ {ω | ¬ Continuous fun t ↦ N t ω} := by
    rintro ω ⟨t, ht, hlt⟩
    by_cases hcω : Continuous fun t ↦ N t ω
    · left
      have hlim : Tendsto (fun r ↦ |N (dyadicFloor r t) ω|) atTop (𝓝 |N t ω|) :=
        ((hcω.tendsto t).comp (tendsto_dyadicFloor t)).abs
      obtain ⟨r, hr⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
      refine Set.mem_iUnion.mpr ⟨r, ⌊(2 ^ r : ℝ) * (t : ℝ)⌋₊, ?_⟩
      have : σ r ⌊(2 ^ r : ℝ) * (t : ℝ)⌋₊ = dyadicFloor r t :=
        min_eq_right (((dyadicFloor_eq_grid r t).symm.trans_le (dyadicFloor_le r t)).trans ht)
      simp only [this]
      exact hr
    · exact Or.inr hcω
  have hnull : P {ω | ¬ Continuous fun t ↦ N t ω} = 0 := by
    exact ae_iff.mp hc
  calc (lam : ℝ≥0∞) * P {ω | ∃ t ≤ T, (lam : ℝ) < |N t ω|}
      ≤ lam * P (⋃ r, A r) :=
        mul_le_mul_right ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))) _
    _ = ⨆ r, lam * P (A r) := by rw [hAmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le hA

/-- Uniform Cauchy criterion with geometric increments. -/
theorem uniformCauchySeqOn_of_geom {α : Type*} {F : ℕ → α → ℝ} {S : Set α} (j0 : ℕ)
    (h : ∀ j ≥ j0, ∀ t ∈ S, |F (j + 1) t - F j t| ≤ (1 / 2 : ℝ) ^ j) :
    UniformCauchySeqOn F atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have key : ∀ m n, max j0 N0 ≤ m → m ≤ n → ∀ t ∈ S, dist (F m t) (F n t) < ε := by
    intro m n hm hmn t ht
    calc dist (F m t) (F n t) ≤ ∑ i ∈ Finset.Ico m n, dist (F i t) (F (i + 1) t) :=
          dist_le_Ico_sum_dist (fun i ↦ F i t) hmn
      _ ≤ ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Real.dist_eq, abs_sub_comm]
          exact h i ((le_max_left _ _).trans (hm.trans (Finset.mem_Ico.mp hi).1)) t ht
      _ = (1 / 2 : ℝ) ^ m * ∑ i ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          simp only [pow_add]
      _ ≤ (1 / 2 : ℝ) ^ m * 2 := by gcongr; exact sum_geometric_two_le _
      _ ≤ (1 / 2 : ℝ) ^ N0 * 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((le_max_right _ _).trans hm)) (by norm_num)
      _ < ε := by linarith
  refine ⟨max j0 N0, fun m hm n hn t ht ↦ ?_⟩
  rcases le_total m n with h' | h'
  · exact key m n hm h' t ht
  · rw [dist_comm]; exact key n m hn h' t ht

/-- Almost sure locally uniform convergence for processes with martingale differences of geometrically small size. -/
theorem ae_uniformCauchy [IsFiniteMeasure P] {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hmart : ∀ j, Martingale (fun t ω ↦ X (j + 1) t ω - X j t ω) ℱ P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous fun t ↦ X j t ω)
    (hb : ∀ j (T : ℝ≥0), ∫ ω, |X (j + 1) T ω - X j T ω| ∂P ≤ (1 / 4 : ℝ) ^ j) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, UniformCauchySeqOn (fun j t ↦ X j t ω) atTop (Set.Iic T) := by
  have hcd : ∀ j, ∀ᵐ ω ∂P, Continuous fun t ↦ X (j + 1) t ω - X j t ω := fun j ↦ by
    filter_upwards [hc j, hc (j + 1)] with ω h0 h1 using h1.sub h0
  let s : ℕ → ℕ → Set Ω := fun T j ↦ {ω | ∃ t ≤ (T : ℝ≥0), (((1 / 2 : ℝ≥0) ^ j : ℝ≥0) : ℝ) <
    |X (j + 1) t ω - X j t ω|}
  have hs : ∀ T j, P (s T j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro T j
    have hmax := maximal_cont (hmart j) (hcd j) (T : ℝ≥0) ((1 / 2 : ℝ≥0) ^ j)
    have hb' : ENNReal.ofReal (∫ ω, |X (j + 1) (T : ℝ≥0) ω - X j (T : ℝ≥0) ω| ∂P) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal (hb j T)
    have hlam : (((1 / 2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      norm_num
    calc P (s T j) = ENNReal.ofReal ((2 : ℝ) ^ j) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ j) * P (s T j)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
          gcongr
          rw [← hlam]
          exact hmax.trans hb'
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          norm_num
  have hsum : ∀ T, ∑' j, P (s T j) ≠ ∞ := by
    intro T
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hs T))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hev : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ᶠ j in atTop, ω ∉ s T j :=
    ae_all_iff.mpr fun T ↦ measure_setOfPred_frequently_eq_zero (hsum T) |> fun h ↦ by
      simpa using ae_eventually_notMem (hsum T)
  filter_upwards [hev] with ω hω T
  obtain ⟨j0, hj0⟩ := (hω ⌈(T : ℝ)⌉₊).exists_forall_of_atTop
  refine uniformCauchySeqOn_of_geom j0 fun j hj t ht ↦ ?_
  have hnot := hj0 j hj
  simp only [s, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  have htT : t ≤ ((⌈(T : ℝ)⌉₊ : ℕ) : ℝ≥0) := by
    refine (Set.mem_Iic.mp ht).trans ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    exact Nat.le_ceil _
  have := hnot t htT
  push_cast at this
  exact this

end QD.ItoIntegralExists
