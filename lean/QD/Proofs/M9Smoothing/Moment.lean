module

public import QD.Proofs.M9Smoothing.Variance
public import QD.Proofs.M9Smoothing.Trace
public import QD.Lib.PairIncrement
public import QD.Lib.Walk

/-!
# The high-moment bound

"For the bulk term apply the variance inequality for independent replacements to `X^p` and use symmetry" and "The first
inequality follows by revealing the groups successively and applying Jensen's inequality to the independent copy; the second
follows from the spectral formula for `x^p - y^p`" (proof of Lemma 14.12). A bounded Hermitian matrix function `Y` of
the coordinates which changes sign under a measure preserving map has, for odd `p`, `E tr Y^{2p}` controlled by the probability
that the sum of squares of the replacement differences exceeds `κ`.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.PairIncrement
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Smoothing

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_le_card_mul {A : Matrix n n ℂ} {c : ℝ} (hA : ‖A‖ ≤ c) : A.trace.re ≤ Fintype.card n * c := by
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => (QD.Lib.Walk.norm_entry_le_norm A i i).trans hA).trans_eq ?_
  simp

/-- `κ λ^{2p-2} ≤ (λ^{2p} + (2κ)^p)/2`. -/
lemma mul_pow_le_half {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) {q : ℕ} :
    κ * x ^ q ≤ (x ^ (q + 1) + (2 * κ) ^ (q + 1)) / 2 := by
  have h2 : 0 ≤ 2 * κ := by linarith
  rcases le_total (2 * κ) x with h | h
  · have h1 : 2 * κ * x ^ q ≤ x ^ (q + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h (pow_nonneg hx _)
    have h3 := pow_nonneg h2 (q + 1)
    linarith
  · have h1 : 2 * κ * x ^ q ≤ (2 * κ) ^ (q + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) h2
    have h3 := pow_nonneg hx (q + 1)
    linarith

/-- `κ tr Y^{2p-2} ≤ (tr Y^{2p})/2 + (dim) (2κ)^p / 2`. -/
lemma mul_trace_pow_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 ≤ κ) {p : ℕ} (hp : 0 < p) :
    κ * (A ^ (2 * p - 2)).trace.re ≤ ((A ^ (2 * p)).trace.re + Fintype.card n * (2 * κ) ^ p) / 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (q + 1) - 2 = 2 * q := by omega
  rw [e1, trace_pow_re hA, trace_pow_re hA, Finset.mul_sum]
  have e2 : (Fintype.card n : ℝ) * (2 * κ) ^ (q + 1) = ∑ _i : n, (2 * κ) ^ (q + 1) := by
    simp
  rw [e2, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_mul, pow_mul]
  exact mul_pow_le_half hκ (sq_nonneg _)

variable {ι K : Type*} [Fintype ι] [DecidableEq K] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

lemma measM_pow {α : Type*} [MeasurableSpace α] {Y : α → Matrix n n ℂ} (hY : MeasM Y) (k : ℕ) :
    MeasM fun a => Y a ^ k := by
  induction k with
  | zero => exact fun i j => by simp
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hY

omit [DecidableEq n] in
lemma measurable_trace_re {α : Type*} [MeasurableSpace α] {Y : α → Matrix n n ℂ} (hY : MeasM Y) :
    Measurable fun a => (Y a).trace.re :=
  Complex.measurable_re.comp (Finset.measurable_sum _ fun i _ => hY i i)

lemma integrable_trace {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {Y : α → Matrix n n ℂ}
    (hY : MeasM Y) {c : ℝ} (hc : ∀ a, ‖Y a‖ ≤ c) : Integrable (fun a => (Y a).trace.re) μ := by
  refine Integrable.of_bound (measurable_trace_re hY).aestronglyMeasurable (Fintype.card n * c) (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, trace_le_card_mul (hc a)⟩
  have h := trace_le_card_mul (A := -Y a) (c := c) (by rw [norm_neg]; exact hc a)
  rw [trace_neg, Complex.neg_re] at h
  linarith

section Moment

variable {Y : (ι → ℝ) → Matrix n n ℂ} {C : ℝ} {p : ℕ}

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- A power of a matrix which is odd under a measure preserving map has mean zero. -/
lemma integral_entry_pow_eq_zero (hm : MeasM Y) (hp : Odd p) {σ : (ι → ℝ) → (ι → ℝ)}
    (hσ : MeasurePreserving σ (Measure.pi ν) (Measure.pi ν)) (hσY : ∀ v, Y (σ v) = -Y v) (i j : n) :
    ∫ v, (Y v ^ p) i j ∂Measure.pi ν = 0 := by
  have h : ∫ v, (Y (σ v) ^ p) i j ∂Measure.pi ν = ∫ v, (Y v ^ p) i j ∂Measure.pi ν := by
    conv_rhs => rw [← hσ.map_eq]
    exact (integral_map hσ.measurable.aemeasurable (by
      rw [hσ.map_eq]
      exact (measM_pow hm p i j).aestronglyMeasurable)).symm
  have e : ∀ v, (Y (σ v) ^ p) i j = -(Y v ^ p) i j := fun v => by
    rw [hσY, hp.neg_pow, Matrix.neg_apply]
  simp only [e, integral_neg] at h
  exact neg_eq_self.1 h

variable (gr : ι → K)

/-- The `k`-th replacement difference. -/
def repDiff (Y : (ι → ℝ) → Matrix n n ℂ) (k : K) (z : (ι → ℝ) × (ι → ℝ)) : Matrix n n ℂ :=
  Y z.1 - Y (mix (fun i => gr i = k) z.1 z.2)

/-- The sum of the squares of the replacement differences. -/
def repSq (Y : (ι → ℝ) → Matrix n n ℂ) (s : Finset K) (z : (ι → ℝ) × (ι → ℝ)) : Matrix n n ℂ :=
  ∑ k ∈ s, repDiff gr Y k z * repDiff gr Y k z

omit [Fintype n] [DecidableEq n] [Fintype ι] in
lemma measEntries_repDiff (hm : MeasM Y) (k : K) : MeasM fun z => repDiff gr Y k z :=
  MeasM.sub (fun i j => (hm i j).comp measurable_fst) fun i j => (hm i j).comp (measurable_mix _)

omit [Fintype ι] in
lemma norm_repDiff_le (hC : ∀ v, ‖Y v‖ ≤ C) (k : K) (z : (ι → ℝ) × (ι → ℝ)) : ‖repDiff gr Y k z‖ ≤ 2 * C :=
  (norm_sub_le _ _).trans (by linarith [hC z.1, hC (mix (fun i => gr i = k) z.1 z.2)])

/-- The variance inequality applied to the entries of `Y^p`, with the two spectral halves made equal by the exchange of the
group. -/
lemma integral_trace_le_repSq (hm : MeasM Y) (hH : ∀ v, (Y v).IsHermitian) (hC : ∀ v, ‖Y v‖ ≤ C) (hp : Odd p)
    {σ : (ι → ℝ) → (ι → ℝ)} (hσ : MeasurePreserving σ (Measure.pi ν) (Measure.pi ν)) (hσY : ∀ v, Y (σ v) = -Y v)
    (s : Finset K) (hs : ∀ i, gr i ∈ s) :
    ∫ v, (Y v ^ (2 * p)).trace.re ∂Measure.pi ν ≤
      (p : ℝ) ^ 2 * ∫ z, (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re ∂(Measure.pi ν).prod (Measure.pi ν) := by
  set μ := (Measure.pi ν).prod (Measure.pi ν) with hμ
  have p0 : 0 < p := hp.pos
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hpow : ∀ v, ‖Y v ^ p‖ ≤ C ^ p := fun v => (norm_pow_le' _ p0).trans (pow_le_pow_left₀ (norm_nonneg _) (hC v) p)
  -- entrywise variance inequality
  have hent : ∀ i j, ∫ v, ‖(Y v ^ p) i j‖ ^ 2 ∂Measure.pi ν ≤ 1 / 2 * ∑ k ∈ s,
      ∫ z, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ∂μ := fun i j =>
    variance_le gr (f := fun v => (Y v ^ p) i j) (C := C ^ p) (measM_pow hm p i j)
      (fun v => (QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (hpow v)) (integral_entry_pow_eq_zero hm hp hσ hσY i j) s hs
  have iL : ∀ i j, Integrable (fun v => ‖(Y v ^ p) i j‖ ^ 2) (Measure.pi ν) := fun i j => by
    refine Integrable.of_bound ((measM_pow hm p i j).norm.pow_const 2).aestronglyMeasurable ((C ^ p) ^ 2)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (hpow v)) 2
  have iR : ∀ k i j, Integrable
      (fun z => ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2) μ := fun k i j => by
    refine Integrable.of_bound ((((measM_pow hm p i j).comp measurable_fst).sub
      ((measM_pow hm p i j).comp (measurable_mix _))).norm.pow_const 2).aestronglyMeasurable ((C ^ p + C ^ p) ^ 2)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
      ((QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (hpow _)) ((QD.Lib.Walk.norm_entry_le_norm _ _ _).trans (hpow _)))) 2
  have hL : ∫ v, (Y v ^ (2 * p)).trace.re ∂Measure.pi ν = ∑ i, ∑ j, ∫ v, ‖(Y v ^ p) i j‖ ^ 2 ∂Measure.pi ν := by
    have e : ∀ v, (Y v ^ (2 * p)).trace.re = ∑ i, ∑ j, ‖(Y v ^ p) i j‖ ^ 2 := fun v => (frob_pow (hH v) p).symm
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iL i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => iL i j
  -- the group term
  have hk : ∀ k, ∑ i, ∑ j, ∫ z, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ∂μ ≤
      (p : ℝ) ^ 2 * (2 * ∫ z, (Y z.1 ^ (2 * p - 2) * (repDiff gr Y k z * repDiff gr Y k z)).trace.re ∂μ) := by
    intro k
    set F : (ι → ℝ) × (ι → ℝ) → ℝ :=
      fun z => (Y z.1 ^ (2 * p - 2) * (repDiff gr Y k z * repDiff gr Y k z)).trace.re with hF
    have mF : MeasM fun z => Y z.1 ^ (2 * p - 2) * (repDiff gr Y k z * repDiff gr Y k z) :=
      (measM_pow (fun i j => (hm i j).comp measurable_fst) _).mul
        ((measEntries_repDiff gr hm k).mul (measEntries_repDiff gr hm k))
    have iF : Integrable F μ := by
      refine integrable_trace mF (c := C ^ (2 * p - 2) * (2 * C * (2 * C))) fun z => ?_
      have h1 : ‖Y z.1 ^ (2 * p - 2)‖ ≤ C ^ (2 * p - 2) := by
        rcases Nat.eq_zero_or_pos (2 * p - 2) with h | h
        · rw [h, pow_zero, pow_zero]
          rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hs | hs
          · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]
            exact zero_le_one
          · exact norm_one.le
        · exact (norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) (hC _) _)
      refine (norm_mul_le _ _).trans (mul_le_mul h1 ((norm_mul_le _ _).trans ?_) (norm_nonneg _) (pow_nonneg C0 _))
      exact mul_le_mul (norm_repDiff_le gr hC k z) (norm_repDiff_le gr hC k z) (norm_nonneg _) (by linarith)
    have iFs : Integrable (fun z => F (swapOn (fun i => gr i = k) z)) μ :=
      (measurePreserving_swapOn (ν := ν) _).integrable_comp_of_integrable iF
    have hsw : ∫ z, F (swapOn (fun i => gr i = k) z) ∂μ = ∫ z, F z ∂μ := by
      have h := measurePreserving_swapOn (ν := ν) (fun i => gr i = k)
      conv_rhs => rw [hμ, ← h.map_eq]
      exact (integral_map h.measurable.aemeasurable (by
        rw [h.map_eq]
        exact (measurable_trace_re mF).aestronglyMeasurable)).symm
    have hpt : ∀ z, ∑ i, ∑ j, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ≤
        (p : ℝ) ^ 2 * (F z + F (swapOn (fun i => gr i = k) z)) := by
      intro z
      have h := frob_pow_sub_le (hH z.1) (hH (mix (fun i => gr i = k) z.1 z.2)) p0
      have e1 : mix (fun i => gr i = k) (swapOn (fun i => gr i = k) z).1 (swapOn (fun i => gr i = k) z).2 = z.1 := by
        funext i
        by_cases hi : gr i = k <;> simp [mix, swapOn, hi]
      have e2 : F (swapOn (fun i => gr i = k) z) =
          (Y (mix (fun i => gr i = k) z.1 z.2) ^ (2 * p - 2) *
            ((Y (mix (fun i => gr i = k) z.1 z.2) - Y z.1) * (Y (mix (fun i => gr i = k) z.1 z.2) - Y z.1))).trace.re := by
        simp only [hF, repDiff, e1]
        rfl
      rw [e2]
      exact h
    have iS : ∀ i j, Integrable
        (fun z => ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2) μ := iR k
    calc ∑ i, ∑ j, ∫ z, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ∂μ
        = ∫ z, ∑ i, ∑ j, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ∂μ := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iS i j]
          exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => iS i j).symm
      _ ≤ ∫ z, (p : ℝ) ^ 2 * (F z + F (swapOn (fun i => gr i = k) z)) ∂μ :=
          integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iS i j)
            ((iF.add iFs).const_mul _) hpt
      _ = (p : ℝ) ^ 2 * (2 * ∫ z, F z ∂μ) := by
          rw [integral_const_mul, integral_add iF iFs, hsw, two_mul]
  have iF : ∀ k, Integrable
      (fun z => (Y z.1 ^ (2 * p - 2) * (repDiff gr Y k z * repDiff gr Y k z)).trace.re) μ := fun k => by
    refine integrable_trace ((measM_pow (fun i j => (hm i j).comp measurable_fst) _).mul
        ((measEntries_repDiff gr hm k).mul (measEntries_repDiff gr hm k)))
      (c := ‖(1 : Matrix n n ℂ)‖ * C ^ (2 * p - 2) * (2 * C * (2 * C))) fun z => ?_
    have h1 : ‖Y z.1 ^ (2 * p - 2)‖ ≤ ‖(1 : Matrix n n ℂ)‖ * C ^ (2 * p - 2) := by
      have h : ∀ m : ℕ, ‖Y z.1 ^ m‖ ≤ ‖(1 : Matrix n n ℂ)‖ * C ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, ← mul_assoc]
          exact (norm_mul_le _ _).trans (mul_le_mul ih (hC _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (pow_nonneg C0 _)))
      exact h _
    refine (norm_mul_le _ _).trans (mul_le_mul h1 ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg C0 _)))
    exact mul_le_mul (norm_repDiff_le gr hC k z) (norm_repDiff_le gr hC k z) (norm_nonneg _) (by linarith)
  have hR : ∫ z, (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re ∂μ =
      ∑ k ∈ s, ∫ z, (Y z.1 ^ (2 * p - 2) * (repDiff gr Y k z * repDiff gr Y k z)).trace.re ∂μ := by
    rw [← integral_finsetSum _ fun k _ => iF k]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [repSq, Finset.mul_sum, trace_sum, Complex.re_sum]
  have hsum : ∑ i, ∑ j, ∫ v, ‖(Y v ^ p) i j‖ ^ 2 ∂Measure.pi ν ≤ 1 / 2 * ∑ k ∈ s, ∑ i, ∑ j,
      ∫ z, ‖(Y z.1 ^ p) i j - (Y (mix (fun i => gr i = k) z.1 z.2) ^ p) i j‖ ^ 2 ∂μ := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j).trans_eq ?_
    simp only [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hL, hR]
  refine hsum.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by norm_num)).trans_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The trace moment bound, in terms of the probability that the sum of squares exceeds `κ`. -/
lemma integral_trace_pow_le (hm : MeasM Y) (hH : ∀ v, (Y v).IsHermitian) (hC : ∀ v, ‖Y v‖ ≤ C) (hp : Odd p)
    {σ : (ι → ℝ) → (ι → ℝ)} (hσ : MeasurePreserving σ (Measure.pi ν) (Measure.pi ν)) (hσY : ∀ v, Y (σ v) = -Y v)
    (s : Finset K) (hs : ∀ i, gr i ∈ s) {κ : ℝ} (hκ : 0 ≤ κ) {Bad : Set ((ι → ℝ) × (ι → ℝ))} (hBm : MeasurableSet Bad)
    (hgood : ∀ z ∉ Bad, (((κ : ℂ)) • (1 : Matrix n n ℂ) - repSq gr Y s z).PosSemidef) :
    ∫ v, (Y v ^ (2 * p)).trace.re ∂Measure.pi ν ≤ Fintype.card n * (2 * (p : ℝ) ^ 2 * κ) ^ p +
      2 * (p : ℝ) ^ 2 * (Fintype.card n * (C ^ (2 * p - 2) * (s.card * (2 * C * (2 * C))))) *
        ((Measure.pi ν).prod (Measure.pi ν)).real Bad := by
  set μ := (Measure.pi ν).prod (Measure.pi ν) with hμ
  set b : ℝ := Fintype.card n * (C ^ (2 * p - 2) * (s.card * (2 * C * (2 * C)))) with hb
  have p0 : 0 < p := hp.pos
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have b0 : 0 ≤ b := by positivity
  have hκ' : 0 ≤ (p : ℝ) ^ 2 * κ := by positivity
  have hpow : ∀ v (m : ℕ), 0 < m → ‖Y v ^ m‖ ≤ C ^ m := fun v m h =>
    (norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) (hC v) m)
  have hpow' : ∀ v (m : ℕ), ‖Y v ^ m‖ ≤ ‖(1 : Matrix n n ℂ)‖ * C ^ m := by
    intro v m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (hC _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg C0 _)))
  have mS : MeasM fun z => repSq gr Y s z := fun i j => by
    have e : ∀ z, repSq gr Y s z i j = ∑ k ∈ s, (repDiff gr Y k z * repDiff gr Y k z) i j := fun z => by
      rw [repSq, Matrix.sum_apply]
    simp only [e]
    exact Finset.measurable_sum _ fun k _ => (measEntries_repDiff gr hm k).mul (measEntries_repDiff gr hm k) i j
  have nS : ∀ z, ‖repSq gr Y s z‖ ≤ s.card * (2 * C * (2 * C)) := fun z => by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans
      (mul_le_mul (norm_repDiff_le gr hC k z) (norm_repDiff_le gr hC k z) (norm_nonneg _) (by linarith))
  have mR : MeasM fun z : (ι → ℝ) × (ι → ℝ) => Y z.1 ^ (2 * p - 2) * repSq gr Y s z :=
    (measM_pow (fun i j => (hm i j).comp measurable_fst) _).mul mS
  have iR : Integrable (fun z => (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re) μ :=
    integrable_trace mR (c := ‖(1 : Matrix n n ℂ)‖ * C ^ (2 * p - 2) * (s.card * (2 * C * (2 * C)))) fun z =>
      (norm_mul_le _ _).trans (mul_le_mul (hpow' _ _) (nS z) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg C0 _)))
  have i2p : Integrable (fun v => (Y v ^ (2 * p)).trace.re) (Measure.pi ν) :=
    integrable_trace (measM_pow hm _) (c := C ^ (2 * p)) fun v => hpow v _ (by omega)
  have i2p' : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => (Y z.1 ^ (2 * p)).trace.re) μ := i2p.comp_fst _
  set D : ℝ := Fintype.card n * (2 * ((p : ℝ) ^ 2 * κ)) ^ p with hD
  have hpt : ∀ z, (p : ℝ) ^ 2 * (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re ≤
      ((Y z.1 ^ (2 * p)).trace.re + D) / 2 + Bad.indicator (fun _ => (p : ℝ) ^ 2 * b) z := by
    intro z
    have D0 : 0 ≤ D := by positivity
    have t0 : 0 ≤ (Y z.1 ^ (2 * p)).trace.re := by
      rw [← frob_pow (hH z.1)]
      exact frob_nonneg _
    by_cases hz : z ∈ Bad
    · rw [Set.indicator_of_mem hz]
      have h1 : (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re ≤ b := by
        refine trace_le_card_mul ?_
        rcases Nat.eq_zero_or_pos (2 * p - 2) with h | h
        · rw [h, pow_zero, pow_zero, one_mul, one_mul]
          exact nS z
        · exact (norm_mul_le _ _).trans (mul_le_mul (hpow _ _ h) (nS z) (norm_nonneg _) (pow_nonneg C0 _))
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (p : ℝ))
      linarith
    · rw [Set.indicator_of_notMem hz, add_zero]
      have hev : Even (2 * p - 2) := ⟨p - 1, by omega⟩
      have h1 : (Y z.1 ^ (2 * p - 2) * repSq gr Y s z).trace.re ≤ κ * (Y z.1 ^ (2 * p - 2)).trace.re := by
        have e2 : 2 * p - 2 = 2 * (p - 1) := by omega
        have h := trace_pow_mul_nonneg (hH z.1) (p - 1) (hgood z hz)
        rw [← e2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
          smul_eq_mul, Complex.re_ofReal_mul] at h
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_trace_pow_le (hH z.1) hκ' p0
  have hiI : Integrable (Bad.indicator fun _ => (p : ℝ) ^ 2 * b) μ := (integrable_const _).indicator hBm
  have hi1 : Integrable (fun z => ((Y z.1 ^ (2 * p)).trace.re + D) / 2) μ :=
    (i2p'.add (integrable_const _)).div_const 2
  have h1 := integral_trace_le_repSq gr hm hH hC hp hσ hσY s hs
  rw [← integral_const_mul] at h1
  have h2 := h1.trans ((integral_mono (iR.const_mul _) (hi1.add hiI) hpt).trans_eq (integral_add hi1 hiI))
  rw [integral_div, integral_add i2p' (integrable_const _), integral_indicator_const _ hBm, integral_const,
    probReal_univ, one_smul, smul_eq_mul] at h2
  have e1 : ∫ z, (Y z.1 ^ (2 * p)).trace.re ∂μ = ∫ v, (Y v ^ (2 * p)).trace.re ∂Measure.pi ν := by
    rw [hμ, integral_fun_fst fun v => (Y v ^ (2 * p)).trace.re, probReal_univ, one_smul]
  rw [e1] at h2
  have e2 : D = Fintype.card n * (2 * (p : ℝ) ^ 2 * κ) ^ p := by
    rw [hD, mul_assoc 2]
  rw [← e2]
  linarith

end Moment

end QD.M9Smoothing
