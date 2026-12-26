module

public import QD.Lib.ErrorBoundSmall
public import QD.Defs.Setting.Inputs
public import QD.Defs.M9.Event
public import QD.Lib.GridBoxCells

/-!
# The bound `𝖾_j` is small and nonnegative; regularity forces `𝖺 ≥ 0`

§3.2: `𝖾_j = 2M^{-0.46} + C_𝖾 ∑_{i=1}^{j} ((log J_i)^{-0.47} + J_i^{-γ₃})`, with
`log J_i = M^{0.9} B^i`; for `B ≥ 1000` both sums are geometric.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma log_lengthJ (M : ℕ) (B : ℝ) (i : ℕ) : Real.log (lengthJ M B i) = (M : ℝ) ^ (0.9 : ℝ) * B ^ i := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, Real.log_exp, Numbers.lengthExp]

lemma errorBoundE_nonneg (M : ℕ) {B Ce : ℝ} (hB : 0 ≤ B) (hCe : 0 ≤ Ce) (γ₃ : ℝ) (j : ℕ) :
    0 ≤ errorBoundE M B Ce γ₃ j := by
  unfold errorBoundE
  have h1 : 0 ≤ 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) := by positivity
  refine add_nonneg h1 (mul_nonneg hCe (Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_))
  · rw [log_lengthJ]
    exact Real.rpow_nonneg (by positivity) _
  · rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact Real.rpow_nonneg (Real.exp_pos _).le _

/-- **`𝖾_j → 0` as `M → ∞`, uniformly in the level.** -/
lemma eventually_errorBoundE_le {B : ℝ} (hB : 1000 ≤ B) {γ₃ : ℝ} (hγ : 0 < γ₃) (Ce : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ j, errorBoundE M B Ce γ₃ j ≤ ε := by
  have hB0 : 0 < B := by linarith
  set ρ : ℝ := B ^ (-(0.47 : ℝ)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hB0.le _
  have hρ1 : ρ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ B ^ (0.47 : ℝ) := by
      have h2 : (2 : ℝ) ≤ 16 ^ (0.47 : ℝ) := by
        have e : (16 : ℝ) ^ (0.47 : ℝ) ≥ 16 ^ (0.25 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have e2 : (16 : ℝ) ^ (0.25 : ℝ) = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      exact h2.trans (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
    rw [hρ, Real.rpow_neg hB0.le]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.423 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun M : ℕ => Real.exp (-(γ₃ * (M : ℝ) ^ (0.9 : ℝ)))) atTop (𝓝 0) :=
    QD.Lib.ErrorBoundSmall.tendsto_exp_neg_length hγ
  have h3 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.46 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-(0.46 : ℝ)) + |Ce| * ((M : ℝ) ^ (-(0.423 : ℝ)) +
      2 * Real.exp (-(γ₃ * (M : ℝ) ^ (0.9 : ℝ))))) atTop (𝓝 (2 * 0 + |Ce| * (0 + 2 * 0))) :=
    (h3.const_mul 2).add ((h1.add (h2.const_mul 2)).const_mul _)
  have hlim0 : (2 * 0 + |Ce| * (0 + 2 * 0) : ℝ) = 0 := by ring
  rw [hlim0] at hlim
  filter_upwards [hlim.eventually_le_const hε, h2.eventually_le_const (u := 1 / 2) (by norm_num),
    eventually_ge_atTop 1] with M hM hr2 hM1 j
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  set r := Real.exp (-(γ₃ * (M : ℝ) ^ (0.9 : ℝ))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hterm1 : ∀ i : ℕ, Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) ≤ (M : ℝ) ^ (-(0.423 : ℝ)) * ρ ^ (i + 1) := by
    intro i
    rw [log_lengthJ, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM0.le, hρ,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← Real.rpow_mul hB0.le]
    norm_num
    rw [mul_comm (47 / 100 : ℝ)]
  have hsum1 : ∑ i ∈ Finset.range j, Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) ≤ (M : ℝ) ^ (-(0.423 : ℝ)) := by
    refine (Finset.sum_le_sum fun i _ => hterm1 i).trans ?_
    rw [← Finset.mul_sum]
    have := QD.Lib.ErrorBoundSmall.sum_pow_succ_le_two_mul hρ0 hρ1 j
    have hp : 0 ≤ (M : ℝ) ^ (-(0.423 : ℝ)) := by positivity
    calc (M : ℝ) ^ (-(0.423 : ℝ)) * ∑ i ∈ Finset.range j, ρ ^ (i + 1) ≤ (M : ℝ) ^ (-(0.423 : ℝ)) * (2 * ρ) :=
          mul_le_mul_of_nonneg_left this hp
      _ ≤ (M : ℝ) ^ (-(0.423 : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) hp
      _ = _ := mul_one _
  have hsum2 : ∑ i ∈ Finset.range j, lengthJ M B (i + 1) ^ (-γ₃) ≤ 2 * r := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (QD.Lib.ErrorBoundSmall.sum_pow_succ_le_two_mul hr0 hr2 j)
    exact (QD.Lib.ErrorBoundSmall.lengthJ_rpow_neg_le M (by linarith) hγ.le (i + 1)).trans
      (pow_le_pow_of_le_one hr0 (hr2.trans (by norm_num)) (Nat.le_succ _))
  have hnn : 0 ≤ ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) + lengthJ M B (i + 1) ^ (-γ₃)) := by
    refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
    · rw [log_lengthJ]
      exact Real.rpow_nonneg (by positivity) _
    · rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
      exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hsum : ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) + lengthJ M B (i + 1) ^ (-γ₃)) ≤
      (M : ℝ) ^ (-(0.423 : ℝ)) + 2 * r := by
    rw [Finset.sum_add_distrib]
    exact add_le_add hsum1 hsum2
  unfold errorBoundE
  rw [Numbers.initialErrorExp, Numbers.gluingIncrementExp]
  exact (add_le_add le_rfl (mul_le_mul (le_abs_self Ce) hsum hnn (abs_nonneg _))).trans hM

/-- On the event of Definition 3.1, the bound `𝖺` is nonnegative (a root mean square is). -/
lemma a_nonneg_of_regularG2 {S : Matrix Λ Λ ℝ} {Cemp J E a : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {𝒢 : Finpartition Λ} (h : RegularG2 S Cemp J E a H g) (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢) (hell : 0 < ellOf J)
    (hne : Λ.Nonempty) : 0 ≤ a := by
  obtain ⟨x, hx⟩ := hne
  have hQ := 𝒢.part_mem.2 hx
  have h1 := (h _ (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hell h𝒢 hQ)).1
  exact (Real.sqrt_nonneg _).trans h1

lemma entrywiseConj_entrywiseConj (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : entrywiseConj (entrywiseConj H) = H := by
  ext u v
  simp [entrywiseConj]

/-- A set whose complement has probability at most `1/2` has probability more than `1/4` (no measurability needed). -/
lemma quarter_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) {x y : ℝ}
    (hx : x ≤ 1 / 4) (hy : y ≤ 1 / 4) (h : P sᶜ ≤ ENNReal.ofReal x + ENNReal.ofReal y) : 1 / 4 < P s := by
  have h1 : (1 : ℝ≥0∞) ≤ P s + P sᶜ := by
    rw [← measure_univ (μ := P), ← Set.union_compl_self s]
    exact measure_union_le _ _
  have h2 : ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal (1 / 2) := by
    calc ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add (ENNReal.ofReal_le_ofReal hx) (ENNReal.ofReal_le_ofReal hy)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  by_contra hlt
  push Not at hlt
  have h3 : P s + P sᶜ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := by
    refine add_le_add ?_ (h.trans h2)
    rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h3
  have h4 := h1.trans h3
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h4
  norm_num at h4

end QD.M9Corrected
