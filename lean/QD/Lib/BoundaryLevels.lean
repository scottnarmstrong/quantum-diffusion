module

public import QD.Defs.M10.Strip
public import QD.Lib.BulkInterval
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the passage to the boundary from the bounds of all later levels

proof of Proposition 15.2: the sum over the levels `J_k`, `k ≥ j`; the successive endpoints between `η_J` and `η`; the
uniform Cauchy criterion as `η ↓ 0`. The lemmas of Proposition 15.2 (`QD.Proofs.PBoundary`), moved unchanged for `BoundaryAsClaim`.
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace QD.Lib.BoundaryLevels

variable {M : ℕ}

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

/-- **(15.2) for one block** (proof of Proposition 15.2): from the strip bounds at every level `k ≥ j` for a function of the
height. -/
lemma boundary_of_levels {B C₁ : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ C₁) (j : ℕ) (f : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (hq : lengthJ M B j ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hstep : ∀ k, j ≤ k → ∀ η : ℝ, etaOf (lengthJ M B k ^ B) ≤ η → η ≤ etaOf (lengthJ M B k) →
      ‖f η - f (etaOf (lengthJ M B k))‖ ≤ C₁ * lengthJ M B k ^ (-(1 / 4 : ℝ))) :
    ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) ∧
      ‖L - f (etaOf (lengthJ M B j))‖ ≤ 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ etaOf (lengthJ M B j) →
        ‖f η - f (etaOf (lengthJ M B j))‖ ≤ 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hmono, h1⟩ := lengthJ_mono (M := M) (one_le_two.trans hB)
  have h0 : ∀ k, 0 < lengthJ M B k := fun k => one_pos.trans_le (h1 k)
  have hqm : ∀ m, lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := fun m =>
    (Real.rpow_le_rpow_of_nonpos (h0 j) (hmono (Nat.le_add_right j m)) (by norm_num)).trans hq
  have h12 : ∀ m, lengthJ M B (j + m) ^ (-12 : ℝ) ≤ 1 / 2 := fun m =>
    (Real.rpow_le_rpow_of_exponent_le (h1 _) (by norm_num)).trans (hqm m)
  have ha : ∀ k, 0 < etaOf (lengthJ M B k) := fun k => Real.rpow_pos_of_pos (h0 k) _
  have haa : Antitone fun k => etaOf (lengthJ M B k) := fun k l hkl =>
    Real.rpow_le_rpow_of_nonpos (h0 k) (hmono hkl) (by norm_num)
  have hstart : ∀ m η, 0 < η → η ≤ etaOf (lengthJ M B (j + m)) →
      ‖f η - f (etaOf (lengthJ M B (j + m)))‖ ≤ C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ))) := by
    intro m η hη hη0
    have ht := tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 1 / 4) (j + m) (hqm m)
    have ht12 := tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 12) (j + m) (h12 m)
    have hlim : Tendsto (fun n => etaOf (lengthJ M B (j + m + n))) atTop (𝓝 0) := ht12.1.tendsto_atTop_zero
    refine (norm_sub_le_tsum f (fun n => etaOf (lengthJ M B (j + m + n)))
      (fun n => C₁ * lengthJ M B (j + m + n) ^ (-(1 / 4 : ℝ)))
      (fun k l hkl => haa (Nat.add_le_add_left hkl _)) hlim (ht.1.mul_left C₁)
      (fun n => mul_nonneg hC (Real.rpow_nonneg (h0 _).le _))
      (fun n t ht1 ht2 => hstep (j + m + n) ((Nat.le_add_right j m).trans (Nat.le_add_right _ n)) t ht1 ht2)
      hη hη0).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ht.2 hC
  have hb : Tendsto (fun m => C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have ht := (tail_levels (M := M) hB (by norm_num : (0 : ℝ) ≤ 1 / 4) j hq).1.tendsto_atTop_zero
    simpa only [mul_zero] using (ht.const_mul 2).const_mul C₁
  obtain ⟨L, hL, hLb⟩ := exists_limit f (fun m => etaOf (lengthJ M B (j + m)))
    (fun m => C₁ * (2 * lengthJ M B (j + m) ^ (-(1 / 4 : ℝ)))) (fun m => ha _) hb hstart
  have e : C₁ * (2 * lengthJ M B j ^ (-(1 / 4 : ℝ))) = 2 * C₁ * lengthJ M B j ^ (-(1 / 4 : ℝ)) := by ring
  exact ⟨L, hL, hLb.trans_eq e, fun η hη hη0 => (hstart 0 η hη hη0).trans_eq e⟩

end QD.Lib.BoundaryLevels
