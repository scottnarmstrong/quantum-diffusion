module

public import QD.Statements.M8.M8Transport
public import QD.Statements.M8.M8Jacobian
public import QD.Statements.M8.M8Minors
public import QD.Statements.M8.M8InterpClaim
public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Proofs.M8Transport.Cells
public import QD.Proofs.M8Transport.Path
public import QD.Proofs.M8Transport.Indep
public import QD.Proofs.M8Transport.Large
public import QD.Lib.OrientedBox
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Lemma 13.13 (transport of the row size to the corner)

 .

Plan, following the paper. The exceptional set is the union of the exception of Lemma 13.12, that of Lemma 13.11, and the
event that `⌈Θ⌉` ordered adjacent pairs with disjoint enlarged sets all fail (13.6); each has probability at most
`e^{-(D+5)Θ}`.

* Step 1, `cell_drop` (`Cells`), `drop_of_minor` (`Drop`), `exists_minor_of_rank` (`Sing`): for separated good
  pairs with a positive difference, the minor of `G` from Lemma 13.11 on the sites above the quantile of `Q_j` and below that of
  `Q'_j`; `G - G'` has rank at most `p`, so `s_{i+p}(G) ≤ s_i(G')` on the minor, and the exterior power formula gives a minor of
  `G'` of order `N - p`; (13.34) for it, (13.35) and logarithms give (13.36).
* Step 2, `prob_all_bad` (`Indep`): goodness reads only the entries in `Ω⁺` and is a closed condition on the
  noise, so pairs with disjoint `Ω⁺` fail independently. Union bound over the families of `⌈Θ⌉` pairs. Off this event a maximal
  disjoint family of failing pairs has fewer than `⌈Θ⌉` members, and the first cell of every failing pair is within index
  distance `ρ = ⌊2 k^{0.02}⌋ + 7` of the first cell of one of them.
* Step 3, `card_good_cells` (`Cells`), `exists_corner_cell` (`Path`): a positive fraction of the cells have
  `u(Q) ≥ -10 log Θ`; a subcube of the size of `Λ'₀` with its share of them is translated to `Λ'₀` one cell at a time; the paths
  meeting a failing pair are removed, `m_cells` cells at mutual index distance more than `ρ` are chosen greedily, and
  (13.36) at each of the at most `3 ⌊Θ^{1.05}/k⌋` steps bounds the total decrease.

The claim `M8InterpClaim` is not used. `c_dens⁰` is the smaller of those of Lemma 13.12 and Lemma 13.11, `C_D = 24 K` with
`K = C_D(jacobian) + C_D(minors) + C + 2 C_cut + C_η + 21`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The ordered adjacent pairs of cells. -/
noncomputable def adjPairs (n : ℕ) : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  open Classical in
  (idxBox n ×ˢ idxBox n).filter fun q => M8.CellsAdjacent q.1 q.2

lemma mem_adjPairs {n : ℕ} {q : (Fin 3 → ℕ) × (Fin 3 → ℕ)} :
    q ∈ adjPairs n ↔ (q.1 ∈ idxBox n ∧ q.2 ∈ idxBox n) ∧ M8.CellsAdjacent q.1 q.2 := by
  simp [adjPairs]

/-- The enlarged set `Ω⁺` of a pair of cells. -/
noncomputable def pairPlus (Λ : Finset (Fin 3 → ℤ)) (c ε : Fin 3 → ℤ) (Θ : ℝ) (q : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Finset Λ :=
  M8.regionPlus (M8.pairRegion Λ (M8.countCell c ε Θ q.1) (M8.countCell c ε Θ q.2) (M8.cellSide Θ))

open Classical in
/-- The families of `r` ordered adjacent pairs with disjoint enlarged sets. -/
noncomputable def disjFamilies (Λ : Finset (Fin 3 → ℤ)) (c ε : Fin 3 → ℤ) (Θ : ℝ) (n r : ℕ) :
    Finset (Fin r → (Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  (Fintype.piFinset fun _ => adjPairs n).filter fun σ =>
    Pairwise fun i j => Disjoint (pairPlus Λ c ε Θ (σ i)) (pairPlus Λ c ε Θ (σ j))

/-- Step 2: the probability that `⌈Θ⌉` pairs with disjoint enlarged sets all fail. -/
lemma prob_many_bad {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (c ε : Fin 3 → ℤ)
    {Θ cdens cloc E D cm : ℝ} (hL : Large cm D Θ) {n : ℕ} (hn : (n : ℝ) ≤ 2 * Θ ^ (0.8 : ℝ))
    (hfail : ∀ q ∈ adjPairs n, P {ω | ¬ M8.IsGoodPair cdens cloc E (M8.cellSide Θ) Λ (M8.countCell c ε Θ q.1)
      (M8.countCell c ε Θ q.2) (hermitianBM S W 1 ω)} ≤ ENNReal.ofReal (Θ ^ (-10 : ℝ))) :
    P (⋃ σ ∈ disjFamilies Λ c ε Θ n ⌈Θ⌉₊, ⋂ j, {ω | ¬ M8.IsGoodPair cdens cloc E (M8.cellSide Θ) Λ
      (M8.countCell c ε Θ (σ j).1) (M8.countCell c ε Θ (σ j).2) (hermitianBM S W 1 ω)}) ≤
      ENNReal.ofReal (Real.exp (-((D + 5) * Θ))) := by
  classical
  set r := ⌈Θ⌉₊ with hr
  have hΘ : 0 < Θ := lt_of_lt_of_le (by norm_num) hL.ge
  have h1Θ : 1 ≤ Θ := le_trans (by norm_num) hL.ge
  have hk : 1 ≤ M8.cellSide Θ := one_le_two.trans (sizes hL.ge).1.1
  set t := ENNReal.ofReal (Θ ^ (-10 : ℝ)) with ht
  have h1 : ∀ σ ∈ disjFamilies Λ c ε Θ n r, P (⋂ j, {ω | ¬ M8.IsGoodPair cdens cloc E (M8.cellSide Θ) Λ
      (M8.countCell c ε Θ (σ j).1) (M8.countCell c ε Θ (σ j).2) (hermitianBM S W 1 ω)}) ≤ t ^ r := by
    intro σ hσ
    obtain ⟨hσ1, hσ2⟩ := Finset.mem_filter.1 hσ
    rw [prob_all_bad hW S cdens cloc E hk (fun j => M8.countCell c ε Θ (σ j).1)
      (fun j => M8.countCell c ε Θ (σ j).2) hσ2]
    refine (Finset.prod_le_prod fun j _ => hfail _ (Fintype.mem_piFinset.1 hσ1 j)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : (disjFamilies Λ c ε Θ n r).card ≤ (n ^ 6) ^ r := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left ((Finset.card_filter_le _ _).trans_eq ?_) r
    rw [Finset.card_product, card_idxBox, ← pow_add]
  have h3 : ((n ^ 6 : ℕ) : ℝ) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-5 : ℝ) := by
    have h4 : ((n ^ 6 : ℕ) : ℝ) ≤ Θ ^ (5 : ℝ) := by
      have h5 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 6
      have h6 : (2 * Θ ^ (0.8 : ℝ)) ^ 6 = 64 * Θ ^ (4.8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hΘ.le]
        norm_num
      rw [Nat.cast_pow]
      refine (h5.trans_eq h6).trans ?_
      refine (mul_le_mul_of_nonneg_right hL.pairs (Real.rpow_nonneg hΘ.le _)).trans_eq ?_
      exact rpow_mul_rpow_eq hΘ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hΘ.le _)).trans_eq ?_
    exact rpow_mul_rpow_eq hΘ (by norm_num)
  have h7 : (Θ ^ (-5 : ℝ)) ^ r ≤ Real.exp (-((D + 5) * Θ)) := by
    rw [Real.rpow_def_of_pos hΘ, ← Real.exp_nat_mul, Real.exp_le_exp]
    have h8 : Θ ≤ r := Nat.le_ceil Θ
    have h9 : (D + 5) * Θ ≤ 5 * Real.log Θ * r :=
      mul_le_mul hL.dlog h8 hΘ.le (mul_nonneg (by norm_num) (Real.log_nonneg h1Θ))
    linarith
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul' (Nat.cast_le.2 h2) le_rfl).trans ?_
  rw [Nat.cast_pow, ← mul_pow, ← ENNReal.ofReal_natCast (n ^ 6), ht,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) h3 r).trans h7)

/-- Step 2, deterministic part: off the event, the first cells of the failing pairs lie in few small balls. -/
lemma exists_failing_cover {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ : ℝ} (h64 : 64 ≤ Θ) {n r : ℕ}
    (Bad : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Prop) (h : ∀ σ ∈ disjFamilies Λ c ε Θ n r, ∃ j, ¬ Bad (σ j)) :
    ∃ F : Finset (Fin 3 → ℕ), F.card ≤ r * (2 * (⌊2 * (M8.cellSide Θ : ℝ) ^ (0.02 : ℝ)⌋₊ + 7) + 1) ^ 3 ∧
      ∀ q ∈ adjPairs n, Bad q → q.1 ∈ F := by
  classical
  set ρ := ⌊2 * (M8.cellSide Θ : ℝ) ^ (0.02 : ℝ)⌋₊ + 7 with hρ
  set Fail := (adjPairs n).filter Bad with hFail
  set C := Fail.powerset.filter fun T : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) =>
    (T : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))).PairwiseDisjoint (pairPlus Λ c ε Θ) with hC
  have hCne : C.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image C Finset.card hCne
  obtain ⟨hTF, hTd⟩ := Finset.mem_filter.1 hT
  rw [Finset.mem_powerset] at hTF
  have hTr : T.card < r := by
    by_contra hr
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T)
      (by rw [Fintype.card_fin, Fintype.card_coe]; exact not_lt.1 hr)
    have hfT : ∀ j, (f j).1 ∈ Fail := fun j => hTF (f j).2
    obtain ⟨j, hj⟩ := h (fun j => (f j).1) (Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun j => (Finset.mem_filter.1 (hfT j)).1,
        fun i j hij => hTd (f i).2 (f j).2 fun e => hij (f.injective (Subtype.ext e))⟩)
    exact hj (Finset.mem_filter.1 (hfT j)).2
  refine ⟨T.biUnion fun t => nearBall ρ t.1, ?_, fun q hq hbad => ?_⟩
  · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => card_nearBall_le ρ t.1).trans
      (Nat.mul_le_mul_right _ hTr.le)
  have hqF : q ∈ Fail := Finset.mem_filter.2 ⟨hq, hbad⟩
  by_cases hqT : q ∈ T
  · exact Finset.mem_biUnion.2 ⟨q, hqT, mem_nearBall.2 fun i => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
  obtain ⟨t, ht, hmeet⟩ : ∃ t ∈ T, ¬ Disjoint (pairPlus Λ c ε Θ q) (pairPlus Λ c ε Θ t) := by
    by_contra hcon
    push Not at hcon
    have h1 : insert q T ∈ C := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hqF hTF), ?_⟩
      rw [Finset.coe_insert]
      exact hTd.insert fun t ht _ => hcon t ht
    have h2 := hmax _ h1
    rw [Finset.card_insert_of_notMem hqT] at h2
    omega
  obtain ⟨x, hxq, hxt⟩ := Finset.not_disjoint_iff.1 hmeet
  have htA := (mem_adjPairs.1 (Finset.mem_filter.1 (hTF ht)).1).2
  refine Finset.mem_biUnion.2 ⟨t, ht, mem_nearBall.2 ?_⟩
  refine near_of_touch hε (radius_bounds h64).1 htA (mem_adjPairs.1 hq).2 hxt hxq ?_
  exact Finset.sup_le fun i _ => by simp

/-- The arithmetic of the total decrease (proof of Lemma 13.13). -/
lemma total_decrease {Θ K mc mr n : ℝ} {p : ℕ} (hΘ : 1 ≤ Θ) (hK : 0 ≤ K) (hlog : Real.log Θ ≤ Θ ^ (0.15 : ℝ))
    (hmc : Θ ^ (0.8 : ℝ) ≤ mc) (hmr : Θ ^ (0.13 : ℝ) ≤ mr) (hn : n ≤ 2 * Θ ^ (0.8 : ℝ))
    (hn0 : 0 ≤ n) (hp : (p : ℝ) ≤ Θ ^ (0.003 : ℝ)) :
    3 * n * (K * ((1 + p) * Θ + mc * Θ ^ (0.28 : ℝ) + mc * mr * Real.log Θ) / mr) / mc ≤
      24 * K * Θ ^ (0.95 : ℝ) := by
  have h0 : 0 < Θ := zero_lt_one.trans_le hΘ
  have hmc0 : 0 < mc := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hmc
  have hmr0 : 0 < mr := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hmr
  have h1 : (1 + p) * Θ ≤ 2 * (Θ ^ (0.15 : ℝ) * (mc * mr)) := by
    have h2 : (1 + (p : ℝ)) * Θ ≤ 2 * Θ ^ (1.003 : ℝ) := by
      have h3 : 1 ≤ Θ ^ (0.003 : ℝ) := Real.one_le_rpow hΘ (by norm_num)
      have h4 : Θ ^ (0.003 : ℝ) * Θ = Θ ^ (1.003 : ℝ) := by
        nth_rewrite 2 [← Real.rpow_one Θ]
        exact rpow_mul_rpow_eq h0 (by norm_num)
      rw [← h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    have h5 : Θ ^ (1.003 : ℝ) ≤ Θ ^ (0.15 : ℝ) * (mc * mr) := by
      have h6 : Θ ^ (1.08 : ℝ) = Θ ^ (0.15 : ℝ) * (Θ ^ (0.8 : ℝ) * Θ ^ (0.13 : ℝ)) := by
        rw [rpow_mul_rpow_eq h0 (c := 0.93) (by norm_num), rpow_mul_rpow_eq h0 (c := 1.08) (by norm_num)]
      refine (Real.rpow_le_rpow_of_exponent_le hΘ (by norm_num : (1.003 : ℝ) ≤ 1.08)).trans (h6.trans_le ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hmc hmr (Real.rpow_nonneg h0.le _) hmc0.le)
        (Real.rpow_nonneg h0.le _)
    linarith
  have h7 : mc * Θ ^ (0.28 : ℝ) ≤ Θ ^ (0.15 : ℝ) * (mc * mr) := by
    have h8 : Θ ^ (0.28 : ℝ) ≤ Θ ^ (0.15 : ℝ) * mr := by
      rw [← rpow_mul_rpow_eq h0 (a := 0.15) (b := 0.13) (c := 0.28) (by norm_num)]
      exact mul_le_mul_of_nonneg_left hmr (Real.rpow_nonneg h0.le _)
    have := mul_le_mul_of_nonneg_left h8 hmc0.le
    linarith
  have h9 : mc * mr * Real.log Θ ≤ Θ ^ (0.15 : ℝ) * (mc * mr) := by
    rw [mul_comm (Θ ^ (0.15 : ℝ))]
    exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hmc0.le hmr0.le)
  set Y := (1 + p) * Θ + mc * Θ ^ (0.28 : ℝ) + mc * mr * Real.log Θ with hY
  have h10 : Y ≤ 4 * Θ ^ (0.15 : ℝ) * (mc * mr) := by
    rw [hY]
    linarith
  have h11 : K * Y / mr / mc ≤ 4 * K * Θ ^ (0.15 : ℝ) := by
    rw [div_div, div_le_iff₀ (mul_pos hmr0 hmc0)]
    have := mul_le_mul_of_nonneg_left h10 hK
    linarith
  have h12 : 0 ≤ 4 * K * Θ ^ (0.15 : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg h0.le _)
  calc 3 * n * (K * Y / mr) / mc = 3 * n * (K * Y / mr / mc) := by ring
    _ ≤ 3 * n * (4 * K * Θ ^ (0.15 : ℝ)) := mul_le_mul_of_nonneg_left h11 (by linarith)
    _ ≤ 3 * (2 * Θ ^ (0.8 : ℝ)) * (4 * K * Θ ^ (0.15 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) h12
    _ = 24 * K * (Θ ^ (0.8 : ℝ) * Θ ^ (0.15 : ℝ)) := by ring
    _ = 24 * K * Θ ^ (0.95 : ℝ) := by rw [rpow_mul_rpow_eq h0 (c := 0.95) (by norm_num)]

/-- The number of starting cells meeting a failing pair and the number excluded by the greedy choice are small. -/
lemma path_counts {cm D Θ : ℝ} (hL : Large cm D Θ) (hcm : 0 < cm) {n n0 mc r ρ : ℕ} (hn : (n : ℝ) ≤ 2 * Θ ^ (0.8 : ℝ))
    (hn' : Θ ^ (0.8 : ℝ) / 2 ≤ n) (hn0 : Θ ^ (0.65 : ℝ) / 2 ≤ n0) (hn0' : (n0 : ℝ) ≤ 2 * Θ ^ (0.65 : ℝ))
    (hmc : (mc : ℝ) ≤ 2 * Θ ^ (0.8 : ℝ)) (hr : (r : ℝ) ≤ 2 * Θ) (hρ : 2 * (ρ : ℝ) + 1 ≤ 19 * Θ ^ (0.005 : ℝ)) :
    6 * (n0 : ℝ) ≤ cm / 2 * n ∧
      3 * (n : ℝ) * ((r * (2 * ρ + 1) ^ 3 : ℕ) : ℝ) ≤ cm / 2 * (n0 : ℝ) ^ 3 / 4 ∧
      (mc : ℝ) * (2 * ρ + 1) ^ 3 ≤ cm / 2 * (n0 : ℝ) ^ 3 / 4 := by
  have h0 : 0 < Θ := lt_of_lt_of_le (by norm_num) hL.ge
  have hρ3 : (2 * (ρ : ℝ) + 1) ^ 3 ≤ 6859 * Θ ^ (0.015 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hρ 3).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast h0.le]
    norm_num
  have hn03 : Θ ^ (1.95 : ℝ) / 8 ≤ (n0 : ℝ) ^ 3 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hn0 3)
    rw [div_pow, ← Real.rpow_mul_natCast h0.le]
    norm_num
  have h1 : cm / 2 * (Θ ^ (1.95 : ℝ) / 8) / 4 ≤ cm / 2 * (n0 : ℝ) ^ 3 / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn03 (by linarith)) (by norm_num)
  have hA : 0 ≤ Θ ^ (1.815 : ℝ) := Real.rpow_nonneg h0.le _
  refine ⟨?_, le_trans ?_ h1, le_trans ?_ h1⟩
  · have h2 := mul_le_mul_of_nonneg_right hL.strips (Real.rpow_nonneg h0.le (0.65 : ℝ))
    rw [mul_assoc, rpow_mul_rpow_eq h0 (a := 0.15) (b := 0.65) (c := 0.8) (by norm_num)] at h2
    have h3 := mul_le_mul_of_nonneg_left hn' (show 0 ≤ cm / 2 by linarith)
    linarith
  · have h2 := mul_le_mul_of_nonneg_right hL.paths hA
    rw [mul_assoc, rpow_mul_rpow_eq h0 (a := 0.135) (b := 1.815) (c := 1.95) (by norm_num)] at h2
    have h3 : (r : ℝ) * (2 * ρ + 1) ^ 3 ≤ 2 * Θ * (6859 * Θ ^ (0.015 : ℝ)) :=
      mul_le_mul hr hρ3 (by positivity) (by linarith)
    have h4 := mul_le_mul hn h3 (by positivity) (mul_nonneg zero_le_two (Real.rpow_nonneg h0.le _))
    have h5 : Θ ^ (0.8 : ℝ) * (Θ * Θ ^ (0.015 : ℝ)) = Θ ^ (1.815 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one Θ]
      rw [rpow_mul_rpow_eq h0 (c := 1.015) (by norm_num), rpow_mul_rpow_eq h0 (c := 1.815) (by norm_num)]
    have h6 : 2 * Θ ^ (0.8 : ℝ) * (2 * Θ * (6859 * Θ ^ (0.015 : ℝ))) = 27436 * Θ ^ (1.815 : ℝ) := by
      rw [← h5]
      ring
    push_cast
    linarith
  · have h2 := mul_le_mul_of_nonneg_right hL.greedy (Real.rpow_nonneg h0.le (0.815 : ℝ))
    rw [mul_assoc, rpow_mul_rpow_eq h0 (a := 1.135) (b := 0.815) (c := 1.95) (by norm_num)] at h2
    have h3 := mul_le_mul hmc hρ3 (by positivity) (mul_nonneg zero_le_two (Real.rpow_nonneg h0.le _))
    have h4 : 2 * Θ ^ (0.8 : ℝ) * (6859 * Θ ^ (0.015 : ℝ)) = 13718 * Θ ^ (0.815 : ℝ) := by
      rw [← rpow_mul_rpow_eq h0 (a := 0.8) (b := 0.015) (c := 0.815) (by norm_num)]
      ring
    have h5 : 0 ≤ Θ ^ (0.815 : ℝ) := Real.rpow_nonneg h0.le _
    linarith

/-- The deterministic part of the proof: on the events of Lemma 13.12 and Lemma 13.11, with few disjoint failing pairs, a
site of `Λ'₀` has a large row. -/
lemma exists_corner_site (hX : QD.ExteriorPowerFormula.Stmt) {p : ℕ} {c ε : Fin 3 → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ D cdens cm a lB CM C Cj η : ℝ} (hL : Large cm D Θ)
    (hΛ : M8.countCube c ε Θ ⊆ Λ) (hcd : 0 < cdens) (hcm : cdens < cm / 8) (hcm1 : cm ≤ 1 / 16)
    (hp : (p : ℝ) < Θ ^ (0.003 : ℝ)) (ha : 0 ≤ a) (hlB : 0 ≤ lB) (hCM : 0 ≤ CM) (hC : 0 ≤ C) (hCj : 0 ≤ Cj)
    {K : ℝ} (hK : Cj + CM + C + 21 ≤ K) (hKp : 2 * a + lB ≤ K * Θ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ Real.exp lB * ‖v‖)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔₀ : Fin p → Λ × Fin M)
    (hw : ∀ x : Λ, x.1 ∈ M8.countCube c ε Θ → M8.siteRowNorm (M8.interpRow η G A 𝓔₀) x ≤ (Real.exp (-a))⁻¹)
    (hbal : M8.IsBalanced Θ (M8.countCube c ε Θ) (M8.interpRow η G A 𝓔₀) 𝓔₀)
    (hmany : cm * ((M8.countCube c ε Θ).card : ℝ) ≤
      ((Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCube c ε Θ ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        -(10 * Real.log Θ) ≤ M8.logRowSize (Real.exp (-a)) (M8.interpRow η G A 𝓔₀) x).card : ℝ))
    (Bad : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Prop)
    (hfam : ∀ σ ∈ disjFamilies Λ c ε Θ ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ⌈Θ⌉₊, ∃ j, ¬ Bad (σ j))
    (hmin : ∀ m, 1 ≤ m → m ≤ M8.mCells Θ → ∀ pr : Fin m → (Fin 3 → ℕ) × (Fin 3 → ℕ),
      ∀ Q Q' : Fin m → Finset (Fin 3 → ℤ),
      (∀ j, pr j ∈ adjPairs ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ∧ ¬ Bad (pr j)) →
      (∀ j j', j ≠ j' → ∀ x ∈ pairPlus Λ c ε Θ (pr j), ∀ y ∈ pairPlus Λ c ε Θ (pr j'),
        x ≠ y ∧ ¬ IsNNBond x.1 y.1) →
      (∀ j, Q j ⊆ M8.countCell c ε Θ (pr j).1 ∧ Q' j ⊆ M8.countCell c ε Θ (pr j).2 ∧
        cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ (Q j).card ∧ cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ (Q' j).card) →
      ∃ e e' : Fin m × Fin (M8.mRows Θ) → Λ × Fin M, Function.Injective e ∧ Function.Injective e' ∧
        (∀ j s, (e (j, s)).1.1 ∈ Q j ∧ (e' (j, s)).1.1 ∈ Q' j) ∧
        Real.exp (-(CM * (Θ + m * Θ ^ (0.28 : ℝ))) - C * m * M8.mRows Θ * Real.log Θ) ≤ ‖(G.submatrix e e').det‖)
    (hjac : ∀ (N : ℕ) (e e' : Fin N → Λ × Fin M), N ≤ M8.mCells Θ * M8.mRows Θ → Function.Injective e →
      Function.Injective e' → (∀ i, (e i).1.1 ∈ M8.countCube c ε Θ ∧ (e' i).1.1 ∈ M8.countCube c ε Θ) →
      (∀ i, ‖M8.interpRow η G A 𝓔₀ (e' i)‖ ≤ (Real.exp (-a))⁻¹) →
      ‖((M8.interpResolvent η G A 𝓔₀).submatrix e e').det‖ * ∏ i, ‖M8.interpRow η G A 𝓔₀ (e i)‖ ≤
        Real.exp (Cj * Θ) * ∏ i, max (Real.exp (-a)) ‖M8.interpRow η G A 𝓔₀ (e' i)‖) :
    ∃ x : Λ, x.1 ∈ M8.cornerSubcube c ε Θ ∧
      -(10 * Real.log Θ) - 24 * K * Θ ^ (0.95 : ℝ) ≤
        M8.logRowSize (Real.exp (-a)) (M8.interpRow η G A 𝓔₀) x := by
  have h0 : 0 < Θ := lt_of_lt_of_le (by norm_num) hL.ge
  have h1 : 1 ≤ Θ := le_trans (by norm_num) hL.ge
  have hcm0 : 0 < cm := by linarith
  have hcd1 : cdens ≤ 1 / 128 := by linarith
  have hlog : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le h0]
    exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) hL.ge)
  obtain ⟨⟨hk2, hkl, -⟩, ⟨hnl, hnu⟩, ⟨hn0l, hn0u⟩, hn01, hn0n⟩ := sizes hL.ge
  set k := M8.cellSide Θ with hk
  set n := ⌊Θ ^ (1.05 : ℝ) / (k : ℝ)⌋₊ with hn
  set n0 := ⌊Θ ^ (0.90 : ℝ) / (k : ℝ)⌋₊ with hn0
  have e80 : (0.80 : ℝ) = 0.8 := by norm_num
  have hmc : Θ ^ (0.8 : ℝ) ≤ M8.mCells Θ := by
    unfold M8.mCells
    rw [e80]
    exact Nat.le_ceil _
  have hmr : Θ ^ (0.13 : ℝ) ≤ M8.mRows Θ := by
    unfold M8.mRows
    exact Nat.le_ceil _
  have h08 : 1 ≤ Θ ^ (0.8 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hmc' : (M8.mCells Θ : ℝ) ≤ 2 * Θ ^ (0.8 : ℝ) := by
    have h2 : (M8.mCells Θ : ℝ) < Θ ^ (0.8 : ℝ) + 1 := by
      unfold M8.mCells
      rw [e80]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le _)
    linarith
  have hmc0 : 0 < M8.mCells Θ := by
    unfold M8.mCells
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos h0 _)
  have hr : (⌈Θ⌉₊ : ℝ) ≤ 2 * Θ := by
    have := Nat.ceil_lt_add_one h0.le
    linarith
  have hpmr : p ≤ M8.mRows Θ := by
    have h2 : Θ ^ (0.003 : ℝ) ≤ Θ ^ (0.13 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    exact_mod_cast (hp.le.trans h2).trans hmr
  have hpk : (p : ℝ) ≤ (k : ℝ) ^ 3 / 4 := by
    have h2 : Θ ^ (0.75 : ℝ) / 8 ≤ (k : ℝ) ^ 3 := by
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hkl 3)
      rw [div_pow, ← Real.rpow_mul_natCast h0.le]
      norm_num
    have h3 : Θ ^ (0.003 : ℝ) ≤ Θ ^ (0.05 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have h4 : 32 * Θ ^ (0.05 : ℝ) ≤ Θ ^ (0.75 : ℝ) := by
      rw [← rpow_mul_rpow_eq h0 (a := 0.7) (b := 0.05) (c := 0.75) (by norm_num)]
      exact mul_le_mul_of_nonneg_right hL.pivots (Real.rpow_nonneg h0.le _)
    linarith
  obtain ⟨F, hF, hFbad⟩ := exists_failing_cover hε hL.ge Bad hfam
  obtain ⟨hρ1, hρ2⟩ := radius_bounds hL.ge
  set ρ := ⌊2 * (k : ℝ) ^ (0.02 : ℝ)⌋₊ + 7 with hρ
  set w := M8.interpRow η G A 𝓔₀ with hwdef
  obtain ⟨hc1, hc2, hc3⟩ := path_counts hL hcm0 hnu hnl hn0l hn0u hmc' hr hρ2
  have hgood := card_good_cells hε hΛ 𝓔₀ hcd hcd1 hcm hk2 hpk (Real.exp (-a)) w hmany
  set U := cellU c ε Θ cdens (Real.exp (-a)) w 𝓔₀ with hU
  set Δ := K * ((1 + p) * Θ + M8.mCells Θ * Θ ^ (0.28 : ℝ) + M8.mCells Θ * M8.mRows Θ * Real.log Θ) /
    M8.mRows Θ with hΔ
  have hK0 : 0 ≤ K := by linarith
  have hmr0 : (0 : ℝ) < M8.mRows Θ := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hmr
  have hlog0 : 0 ≤ Real.log Θ := zero_le_one.trans hlog
  have hΔ0 : 0 ≤ Δ := by
    refine div_nonneg (mul_nonneg hK0 (add_nonneg (add_nonneg ?_ ?_) ?_)) hmr0.le
    · exact mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) h0.le
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0.le _)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog0
  obtain ⟨m, hm, hmU⟩ := exists_corner_cell (ρ := ρ) (mc := M8.mCells Θ) (t := -(10 * Real.log Θ)) (Δ := Δ)
    hn01 hn0n hmc0 hΔ0 ((idxBox n).filter fun m => -(10 * Real.log Θ) ≤ U m) F U (Finset.filter_subset _ _) hgood
    (fun m hm => (Finset.mem_filter.1 hm).2) hF hc1 hc2 hc3
    (fun x y => Bad (x, y)) (fun x y hx hy hadj hbad => hFbad (x, y) (mem_adjPairs.2 ⟨⟨hx, hy⟩, hadj⟩) hbad)
    fun pr hpr hfar => by
      have hsep : ∀ j j', j ≠ j' → ∀ x ∈ pairPlus Λ c ε Θ (pr j), ∀ y ∈ pairPlus Λ c ε Θ (pr j'),
          x ≠ y ∧ ¬ IsNNBond x.1 y.1 := by
        intro j j' hjj x hx y hy
        have h2 : ¬ supDist x.1 y.1 ≤ 1 := fun h => hfar j j' hjj
          (near_of_touch hε hρ1 (hpr j).2.2.1 (hpr j').2.2.1 hx hy h)
        refine ⟨fun h => h2 (h ▸ Finset.sup_le fun i _ => by simp), fun h => h2 (Finset.sup_le fun i _ => ?_)⟩
        exact (Finset.single_le_sum (f := fun j => (x.1 j - y.1 j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq h
      have h := cell_drop hX (mc := M8.mCells Θ) (mr := M8.mRows Θ) hε h1 hΛ hcd hcd1 hk2 hpk hpmr ha hlB hCM
        hC hCj hlog G hG A 𝓔₀ hw hbal pr (fun j => ⟨(hpr j).1, (hpr j).2.1⟩)
        (fun m hm1 hm2 σ hσ Q Q' hQ => hmin m hm1 hm2 (pr ∘ σ) Q Q'
          (fun j => ⟨mem_adjPairs.2 ⟨⟨(hpr _).1, (hpr _).2.1⟩, (hpr _).2.2.1⟩, (hpr _).2.2.2⟩)
          (fun j j' hjj => hsep _ _ (hσ.ne hjj)) hQ) hjac
      rw [hΔ, le_div_iff₀ hmr0, mul_comm]
      refine h.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hK
        (show 0 ≤ Θ + M8.mCells Θ * Θ ^ (0.28 : ℝ) + M8.mCells Θ * M8.mRows Θ * Real.log Θ from
          add_nonneg (add_nonneg h0.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0.le _)))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog0))
      have h3 := mul_le_mul_of_nonneg_left hKp (Nat.cast_nonneg (α := ℝ) p)
      have h4 : 0 ≤ Cj * (M8.mCells Θ * Θ ^ (0.28 : ℝ) + M8.mCells Θ * M8.mRows Θ * Real.log Θ) :=
        mul_nonneg hCj (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0.le _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog0))
      have h5 : 0 ≤ CM * (M8.mCells Θ * M8.mRows Θ * Real.log Θ) :=
        mul_nonneg hCM (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog0)
      have h6 : 0 ≤ C * (Θ + M8.mCells Θ * Θ ^ (0.28 : ℝ)) :=
        mul_nonneg hC (add_nonneg h0.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0.le _)))
      have h7 : (0 : ℝ) ≤ M8.mCells Θ * Θ ^ (0.28 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0.le _)
      push_cast
      linarith
  have hmn : m ∈ idxBox n := mem_idxBox.2 fun i => lt_of_lt_of_le (mem_idxBox.1 hm i) hn0n
  obtain ⟨x, hx, hxU⟩ := (cell_quantile hε hΛ 𝓔₀ hmn hcd hcd1 hk2 hpk (Real.exp (-a)) w).1
  refine ⟨x, ?_, ?_⟩
  · refine QD.Lib.OrientedBox.orientedBox_subset_orientedBox c ε (lo' := 0) (len' := k * n0) (fun _ => Nat.zero_le _)
      (fun i => ?_) (Finset.mem_filter.1 hx).2.1
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (mem_idxBox.1 hm i)
  · rw [hxU, ← hU]
    refine le_trans (sub_le_sub_left ?_ _) hmU
    exact total_decrease h1 hK0 hL.logle hmc hmr hnu (Nat.cast_nonneg _) hp.le

theorem proof : QD.M8Jacobian.Stmt → QD.M8Minors.Stmt → QD.M8InterpClaim.Stmt → QD.ExteriorPowerFormula.Stmt →
    QD.M8Transport.Stmt := by
  intro hJ hM _ hX cstar hc0 hc1 a b ha hab hb ctr Ctr hctr hCtr
  obtain ⟨cJ, hcJ, hJ⟩ := hJ cstar hc0 hc1 a b ha hab hb ctr Ctr hctr hCtr
  obtain ⟨cM, hcM, hM⟩ := hM cstar hc0 hc1 a b ha hab hb ctr Ctr hctr hCtr
  refine ⟨min cJ cM, lt_min hcJ hcM, fun cdens hcd hcdle cloc hcloc Cη hCη D hD Ccut hCcut => ?_⟩
  obtain ⟨CJ, hCJ, MJ, ΘJ, hJ⟩ :=
    hJ cdens hcd (hcdle.trans (min_le_left _ _)) cloc hcloc Cη hCη D hD Ccut hCcut
  obtain ⟨C, hC, hM⟩ := hM cdens hcd (hcdle.trans (min_le_right _ _)) cloc hcloc Cη hCη
  obtain ⟨CM, hCM, MM, ΘM, hM⟩ := hM D hD
  set cm := M8.cMany ctr Ctr with hcm
  have hcm0 : 0 < cm := lt_min (by norm_num) (div_pos (pow_pos hctr 2) (mul_pos (by norm_num) hCtr))
  obtain ⟨ΘL, hΘL⟩ := Filter.eventually_atTop.1 (eventually_large (D := D) hcm0)
  set K := CJ + CM + C + 2 * Ccut + Cη + 21 with hK
  have hCcut0 : 0 ≤ Ccut := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨24 * K, mul_pos (by norm_num) hK0, max MJ MM, max (max ΘJ ΘM) ΘL, ?_⟩
  intro M hMM Θ hΘ η hη E hE n Λ hcube c ε hε hsub cond hcond hdeg Ω mΩ P ℱ W hW S H G Λ' k ncell cell IsCellIdx hfail
    hcdm p hp A ccut
  have hL : Large cm D Θ := hΘL Θ (le_trans (le_max_right _ _) hΘ)
  have h0 : 0 < Θ := lt_of_lt_of_le (by norm_num) hL.ge
  have h1 : 1 ≤ Θ := le_trans (by norm_num) hL.ge
  have hJ' := hJ M (le_trans (le_max_left _ _) hMM) Θ
    (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hΘ) η hη E hE n Λ hcube c ε hε hsub cond hcond hdeg Ω mΩ P ℱ W
    hW p hp A
  have hM' := hM M (le_trans (le_max_right _ _) hMM) Θ
    (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hΘ) η hη E hE n Λ hcube c ε hε hsub cond hcond hdeg Ω mΩ P ℱ W
    hW
  have hI := prob_many_bad (cdens := cdens) (cloc := cloc) (E := E) hW S c ε hL (n := ncell) (sizes hL.ge).2.1.2
    fun q hq => hfail q.1 q.2 (mem_idxBox.1 (mem_adjPairs.1 hq).1.1) (mem_idxBox.1 (mem_adjPairs.1 hq).1.2)
      (mem_adjPairs.1 hq).2
  have h3 : ENNReal.ofReal (3 * Real.exp (-((D + 5) * Θ))) = ENNReal.ofReal (Real.exp (-((D + 5) * Θ))) +
      ENNReal.ofReal (Real.exp (-((D + 5) * Θ))) + ENNReal.ofReal (Real.exp (-((D + 5) * Θ))) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (add_pos (Real.exp_pos _) (Real.exp_pos _)).le (Real.exp_pos _).le]
    congr 1
    ring
  rw [h3]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add hJ' hM')) hI))
  intro ω hω
  by_contra hbad
  simp only [Set.mem_union, not_or] at hbad
  obtain ⟨⟨hJω, hMω⟩, hIω⟩ := hbad
  obtain ⟨𝓔₀, hinj, hcorner, hunit, hw, hbal, hmany, hno⟩ := hω
  have hηpos : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hη.2.1
  have hH : (H ω).IsHermitian := by
    change (hermitianBM S W 1 ω).IsHermitian
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im = η := by simp
  have hG : ∀ v, ‖Matrix.toEuclideanLin (G ω) v‖ ≤ Real.exp (Cη * Θ) * ‖v‖ := by
    intro v
    refine (norm_resolvent_apply_le hH (hz.symm ▸ hηpos)
      (QD.Lib.SchurComplement.isUnit_sub_smul hH (hz.symm ▸ hηpos)) v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hz]
    refine inv_le_of_inv_le₀ (Real.exp_pos _) ?_
    rw [← Real.exp_neg]
    exact hη.2.1
  refine hno (exists_corner_site hX (M := M) (Λ := Λ) (p := p) (c := c) (ε := ε) (a := Ccut * Θ) (lB := Cη * Θ)
    (CM := CM) (C := C) (Cj := CJ) (K := K) (η := η) hε hL hsub hcd hcdm (min_le_left _ _) hp
    (mul_nonneg hCcut0 h0.le) (mul_nonneg hCη.le h0.le) hCM.le hC.le hCJ.le (by linarith)
    (by
      have : (2 * Ccut + Cη) * Θ ≤ K * Θ := mul_le_mul_of_nonneg_right (by linarith) h0.le
      linarith)
    (G ω) hG A 𝓔₀ hw hbal hmany
    (fun q => ¬ M8.IsGoodPair cdens cloc E k Λ (cell q.1) (cell q.2) (H ω)) (fun σ hσ => ?_) ?_ ?_)
  · by_contra hcon
    push Not at hcon
    exact hIω (Set.mem_biUnion hσ (Set.mem_iInter.2 hcon))
  · intro m hm1 hm2 pr Q Q' hpr hsep hQ
    have h := not_not.1 hMω
    refine h m hm1 hm2 pr Q Q' (fun j => ?_) hsep hQ
    obtain ⟨h2, h3⟩ := hpr j
    exact ⟨mem_idxBox.1 (mem_adjPairs.1 h2).1.1, mem_idxBox.1 (mem_adjPairs.1 h2).1.2, (mem_adjPairs.1 h2).2,
      not_not.1 h3⟩
  · intro N e e' hN he he' hΛ' hbound
    by_contra hcon
    exact hJω ⟨𝓔₀, hinj, hcorner, hunit, N, e, e', hN, he, he', hΛ', hbound, hcon⟩

end QD.M8Transport
