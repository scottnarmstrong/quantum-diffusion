module

public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Lib.LengthLarge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 15.2: the levels, the passage to the boundary, the cube about the source

proof of Proposition 15.2: the sum over the levels `J_k`, `k ≥ j`; the successive endpoints between `η_J` and `η` and the
Cauchy criterion as `η ↓ 0`; the cube of side `⌈J^{40}⌉` about `x` and the size of the right side of (15.1) on it.
-/

public section

open Filter Topology

namespace QD.PBoundary

/-- The lengths increase with the level, `B ≥ 1`, and are at least one. -/
lemma lengthJ_mono {M : ℕ} {B : ℝ} (hB : 1 ≤ B) : Monotone (lengthJ M B) ∧ ∀ k, 1 ≤ lengthJ M B k := by
  have h1 : ∀ k, 1 ≤ lengthJ M B k := fun k =>
    (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB k)
  refine ⟨monotone_nat_of_le_succ fun k => ?_, h1⟩
  calc lengthJ M B k = lengthJ M B k ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ lengthJ M B k ^ B := Real.rpow_le_rpow_of_exponent_le (h1 k) hB

/-- **The sum over the later levels** (proof of Proposition 15.2): `∑_{k ≥ j} J_k^{-s} ≤ 2 J_j^{-s}` once `J_j^{-s} ≤ 1/2`,
`B ≥ 2`. -/
lemma tail_levels {M : ℕ} {B s : ℝ} (hB : 2 ≤ B) (hs : 0 ≤ s) (j : ℕ) (h : lengthJ M B j ^ (-s) ≤ 1 / 2) :
    Summable (fun i => lengthJ M B (j + i) ^ (-s)) ∧ ∑' i, lengthJ M B (j + i) ^ (-s) ≤ 2 * lengthJ M B j ^ (-s) := by
  have h0 : ∀ k, 0 ≤ lengthJ M B k ^ (-s) := fun k =>
    Real.rpow_nonneg (zero_le_one.trans ((lengthJ_mono (one_le_two.trans hB)).2 k)) _
  set r : ℝ := lengthJ M B j ^ (-s) with hr
  have hr0 : 0 ≤ r := h0 j
  have hr1 : r < 1 := lt_of_le_of_lt h (by norm_num)
  have hle : ∀ i, lengthJ M B (j + i) ^ (-s) ≤ r ^ (i + 1) := by
    intro i
    have hpow : ((i + 1 : ℕ) : ℝ) ≤ B ^ i := by
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
      exact h2.trans (pow_le_pow_left₀ zero_le_two hB _)
    rw [hr, QD.Lib.BulkInterval.lengthJ_eq_exp, QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_nat_mul, Real.exp_le_exp, pow_add]
    have hc : 0 ≤ (M : ℝ) ^ Numbers.lengthExp * B ^ j * s :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _) (pow_nonneg (zero_le_two.trans hB) _)) hs
    linarith only [mul_le_mul_of_nonneg_left hpow hc]
  have hg : Summable (fun i : ℕ => r ^ (i + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hf : Summable (fun i => lengthJ M B (j + i) ^ (-s)) := Summable.of_nonneg_of_le (fun i => h0 _) hle hg
  refine ⟨hf, (hf.tsum_le_tsum hle hg).trans ?_⟩
  simp only [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_comm 2 r]
  refine mul_le_mul_of_nonneg_left ?_ hr0
  rw [inv_le_comm₀ (sub_pos.2 hr1) two_pos]
  linarith only [h]

/-- **Successive endpoints** (proof of Proposition 15.2): a function which moves by at most `e n` on `[a (n+1), a n]` moves
by at most `∑ e`
between `a 0` and any `η ∈ (0, a 0]`. -/
lemma norm_sub_le_tsum {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) (a e : ℕ → ℝ) (haa : Antitone a)
    (hlim : Tendsto a atTop (𝓝 0)) (hes : Summable e) (he : ∀ n, 0 ≤ e n)
    (h : ∀ n η, a (n + 1) ≤ η → η ≤ a n → ‖f η - f (a n)‖ ≤ e n) {η : ℝ} (hη : 0 < η) (hη0 : η ≤ a 0) :
    ‖f η - f (a 0)‖ ≤ ∑' n, e n := by
  have key : ∀ n η, a n ≤ η → η ≤ a 0 → ‖f η - f (a 0)‖ ≤ ∑ i ∈ Finset.range n, e i := by
    intro n
    induction n with
    | zero =>
      intro η h1 h2
      rw [le_antisymm h2 h1]
      simp
    | succ n ih =>
      intro η h1 h2
      rw [Finset.sum_range_succ]
      by_cases hn : a n ≤ η
      · exact (ih η hn h2).trans (le_add_of_nonneg_right (he n))
      rw [add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (a n)) _).trans
        (add_le_add (h n η h1 (not_le.1 hn).le) (ih (a n) le_rfl (haa (Nat.zero_le n))))
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hη).exists
  exact (key n η hn hη0).trans (hes.sum_le_tsum _ fun i _ => he i)

/-- **The uniform Cauchy criterion** (proof of Proposition 15.2): the limit at `0+` exists and obeys the bound of the
first level. -/
lemma exists_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : ℝ → E) (a b : ℕ → ℝ) (ha : ∀ m, 0 < a m)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ m η, 0 < η → η ≤ a m → ‖f η - f (a m)‖ ≤ b m) :
    ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) ∧ ‖L - f (a 0)‖ ≤ b 0 := by
  have hc : Cauchy (map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨m, hm⟩ := (hb.eventually_lt_const (half_pos hε)).exists
    refine ⟨f '' Set.Ioc 0 (a m), image_mem_map (Ioc_mem_nhdsGT (ha m)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f (a m)) _).trans_lt ?_
    rw [norm_sub_rev (f (a m))]
    linarith only [h m s hs.1 hs.2, h m t ht.1 ht.2, hm]
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  have hL' : Tendsto f (𝓝[>] 0) (𝓝 L) := hL
  refine ⟨L, hL', le_of_tendsto (hL'.sub_const _).norm ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (ha 0)] with η hη using h 0 η hη.1 hη.2

/-- The source lies in the cube of side `n` about it, at distance at least `n/3` from its complement. -/
lemma centred_cube (x : Site) {n : ℕ} (hn : 1 ≤ n) :
    x ∈ cubeCenteredAt (fun i => (x i : ℝ)) n ∧
      ∀ y : Site, y ∉ cubeCenteredAt (fun i => (x i : ℝ)) n → (n : ℝ) / 3 ≤ supDist x y := by
  set d : Fin 3 → ℤ := fun i => ⌊(x i : ℝ) - ((n : ℝ) - 1) / 2⌋ with hd
  have hdx : ∀ i, 2 * d i ≤ 2 * x i - n + 1 ∧ 2 * x i - n + 1 < 2 * d i + 2 := by
    intro i
    have h1 := Int.floor_le ((x i : ℝ) - ((n : ℝ) - 1) / 2)
    have h2 := Int.lt_floor_add_one ((x i : ℝ) - ((n : ℝ) - 1) / 2)
    change (d i : ℝ) ≤ _ at h1
    change _ < (d i : ℝ) + 1 at h2
    constructor
    · have h : ((2 * d i : ℤ) : ℝ) ≤ ((2 * x i - n + 1 : ℤ) : ℝ) := by
        push_cast
        linarith only [h1]
      exact_mod_cast h
    · have h : ((2 * x i - n + 1 : ℤ) : ℝ) < ((2 * d i + 2 : ℤ) : ℝ) := by
        push_cast
        linarith only [h2]
      exact_mod_cast h
  have hmem : ∀ y : Site, y ∈ cubeCenteredAt (fun i => (x i : ℝ)) n ↔ ∀ i, d i ≤ y i ∧ y i ≤ d i + n - 1 := by
    intro y
    simp only [cubeCenteredAt, cube, box, Finset.mem_Icc, Pi.le_def, ← forall_and]
    refine forall_congr' fun i => ?_
    change d i - 1 + 1 ≤ y i ∧ y i ≤ d i - 1 + n ↔ _
    omega
  refine ⟨(hmem x).2 fun i => ?_, fun y hy => ?_⟩
  · have := hdx i
    omega
  · rw [hmem] at hy
    obtain ⟨i, hi⟩ := not_forall.1 hy
    have h1 : (x i - y i).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have h2 : n ≤ 2 * supDist x y := by
      have := hdx i
      omega
    have h3 : (n : ℝ) ≤ 2 * (supDist x y : ℝ) := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
    linarith only [h3, h4]

/-- The conditions on the length `J` used in the proof. -/
lemma eventually_length {D ν₀ cc : ℝ} (hD : 0 < D) (hν : ν₀ < 1 / 4) (hcc : 0 < cc) (C Cb Cc : ℝ) : ∀ᶠ J : ℝ in atTop,
    2 ≤ J ∧ J ^ (-D) ≤ 1 / 2 ∧ J ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 ∧ 4 * C ≤ J ^ (1 / 4 - ν₀) ∧
      2 * |Cb| * (2 + Real.log 2) ≤ J ∧ 80 * |Cb| * Real.log J ≤ J ∧
      16 * Cc * (J ^ (186 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) ≤ 1 := by
  have hlog : ∀ᶠ J : ℝ in atTop, 80 * |Cb| * Real.log J ≤ J := by
    filter_upwards [QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (80 * |Cb|) one_pos] with J hJ
    rwa [Real.rpow_one] at hJ
  have hexp : ∀ᶠ J : ℝ in atTop, 16 * Cc * ((J ^ (27 : ℝ)) ^ (186 / 27 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) ≤ 1 := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (186 / 27) (cc / 3) (div_pos hcc three_pos)).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27))).const_mul (16 * Cc)
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_rpow_neg_atTop hD).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_rpow_atTop (sub_pos.2 hν)).eventually_ge_atTop (4 * C), eventually_ge_atTop (2 * |Cb| * (2 + Real.log 2)),
    hlog, hexp] with J h2 hD' hq hC hCb hl he
  refine ⟨h2, hD', hq, hC, hCb, hl, ?_⟩
  rw [← Real.rpow_mul (zero_le_two.trans h2)] at he
  norm_num at he ⊢
  exact he

/-- `b_n ≤ J` on a cube of side at most `2J^{40}`. -/
lemma cutBound_le {Cb J : ℝ} {n M : ℕ} (hM : 1 ≤ M) (hJ : 1 ≤ J) (hn1 : 1 ≤ n) (hn2 : (n : ℝ) ≤ 2 * J ^ (40 : ℝ))
    (h1 : 2 * |Cb| * (2 + Real.log 2) ≤ J) (h2 : 80 * |Cb| * Real.log J ≤ J) : cutBound Cb n M ≤ J := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hl : Real.log n ≤ Real.log 2 + 40 * Real.log J := by
    have h := Real.log_le_log hn0 hn2
    rwa [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hJ0 _).ne', Real.log_rpow hJ0] at h
  have hsq : √(Real.log n / M) ≤ 1 + Real.log n := by
    refine Real.sqrt_le_iff.2 ⟨by linarith only [hl0], ?_⟩
    have h : Real.log n / M ≤ Real.log n := div_le_self hl0 (by exact_mod_cast hM)
    nlinarith only [h, hl0]
  unfold cutBound
  refine (mul_le_mul_of_nonneg_right (le_abs_self Cb) (add_nonneg zero_le_one (Real.sqrt_nonneg _))).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (show 1 + √(Real.log n / M) ≤ 2 + Real.log 2 + 40 * Real.log J by
    linarith only [hsq, hl]) (abs_nonneg Cb)
  linarith only [h3, h1, h2]

/-- **The right side of (15.1)** at `η_J`, at distance `n/3` in a cube of side `n ≍ J^{40}` (proof of
Proposition 15.2). -/
lemma far_small {Cc cc bn J : ℝ} {n : ℕ} (hCc : 0 < Cc) (hcc : 0 < cc) (hJ : 1 ≤ J) (hn1 : J ^ (40 : ℝ) ≤ n)
    (hn2 : (n : ℝ) ≤ 2 * J ^ (40 : ℝ)) (hb0 : 0 ≤ bn) (hbJ : bn ≤ J)
    (hexp : 16 * Cc * (J ^ (186 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) ≤ 1) :
    Cc * (n : ℝ) ^ 4 * bn * etaOf J ^ (-2 : ℤ) * Real.exp (-(cc * ((n : ℝ) / 3) * etaOf J / bn)) ≤
      J ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  rcases hb0.eq_or_lt with hb | hb
  · rw [← hb, mul_zero, zero_mul, zero_mul]
    exact Real.rpow_nonneg hJ0.le _
  have hη : etaOf J ^ (-2 : ℤ) = J ^ (24 : ℝ) := by
    rw [etaOf, ← Real.rpow_intCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have hn4 : (n : ℝ) ^ 4 ≤ 16 * J ^ (160 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn2 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hJ0.le]
    norm_num
  have hE : Real.exp (-(cc * ((n : ℝ) / 3) * etaOf J / bn)) ≤ Real.exp (-(cc / 3) * J ^ (27 : ℝ)) := by
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, le_div_iff₀ hb]
    refine (mul_le_mul_of_nonneg_left hbJ (mul_nonneg (div_pos hcc three_pos).le (Real.rpow_nonneg hJ0.le _))).trans ?_
    have e : J ^ (27 : ℝ) * J = J ^ (40 : ℝ) * etaOf J := by
      rw [etaOf, ← Real.rpow_add hJ0]
      conv_lhs => arg 2; rw [← Real.rpow_one J]
      rw [← Real.rpow_add hJ0]
      norm_num
    have h := mul_le_mul_of_nonneg_right hn1 (show 0 ≤ etaOf J from Real.rpow_nonneg hJ0.le _)
    rw [← e] at h
    linarith only [mul_le_mul_of_nonneg_left h (div_pos hcc three_pos).le]
  have hη0 : 0 ≤ etaOf J ^ (-2 : ℤ) := hη ▸ Real.rpow_nonneg hJ0.le _
  have hA : Cc * (n : ℝ) ^ 4 * bn * etaOf J ^ (-2 : ℤ) ≤ Cc * (16 * J ^ (160 : ℝ)) * J * J ^ (24 : ℝ) := by
    rw [← hη]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hn4 hCc.le) hbJ hb.le ?_) hη0
    exact mul_nonneg hCc.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hJ0.le _))
  refine (mul_le_mul hA hE (Real.exp_pos _).le ?_).trans ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg hCc.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hJ0.le _))) hJ0.le)
      (Real.rpow_nonneg hJ0.le _)
  have e : J ^ (160 : ℝ) * J * J ^ (24 : ℝ) = J ^ (186 : ℝ) * J ^ (-1 : ℝ) := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one J]
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    norm_num
  have e2 : Cc * (16 * J ^ (160 : ℝ)) * J * J ^ (24 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ)) =
      16 * Cc * (J ^ (186 : ℝ) * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) * J ^ (-1 : ℝ) := by
    linear_combination (16 * Cc * Real.exp (-(cc / 3) * J ^ (27 : ℝ))) * e
  rw [e2]
  refine (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hJ0.le _)).trans ?_
  rw [one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)

end QD.PBoundary
