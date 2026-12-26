module

public import QD.Statements.M2.M2Maximal
public import QD.Lib.Ito
public import QD.Lib.MatrixNorms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Persistence, Step 4: the martingale of an unnormalized test, peeled along the doublings of its normalization

Proposition 8.11. The paper bounds the normalized martingale `Y_m = ∫ Ξ⁻¹ dN` of each test by
Doob's maximal inequality for its exponential martingales (Lemma 6.6). Here the unnormalized martingale `N` (the one
Itô's formula gives) is bounded directly: the interval is cut at the times where the deterministic factor `ξ` of the
normalization `Ξ = c ξ` (`c > 0` known at the start) doubles, Lemma 6.6 is applied on each piece with the threshold
`x c 2^j ξ(s₀)`, and the pieces are summed. With the variances `V_j` of the pieces, `∑_j exp(-a/V_j) ≤ exp(-a/∑V_j)` when
`∑V_j ≤ a`, so the number of pieces does not enter. On the complementary event `|N_s - N_{s₀}| ≤ 2 x Ξ_s` on the interval.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.Persist

/-! ### Sums of exponentials -/

/-- `exp(-a/c) ≤ (c/V) exp(-a/V)` for `0 < c ≤ V ≤ a`. -/
lemma exp_neg_div_le {a c V : ℝ} (hc : 0 < c) (hcV : c ≤ V) (hVa : V ≤ a) :
    Real.exp (-(a / c)) ≤ c / V * Real.exp (-(a / V)) := by
  have hV : 0 < V := hc.trans_le hcV
  have hlog : Real.log (V / c) ≤ V / c - 1 := Real.log_le_sub_one_of_pos (div_pos hV hc)
  have hkey : V / c - 1 ≤ a / c - a / V := by
    have e : a / c - a / V = a / V * (V / c - 1) := by field_simp
    have h1 : 1 ≤ a / V := (one_le_div hV).2 hVa
    have h2 : 0 ≤ V / c - 1 := by rw [sub_nonneg, one_le_div hc]; exact hcV
    rw [e]; nlinarith
  have hcV' : c / V = Real.exp (-Real.log (V / c)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hV hc), inv_div]
  rw [hcV', ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- `∑_j exp(-a/c_j) ≤ exp(-a/V)` for positive `c_j` with `∑ c_j ≤ V ≤ a`. -/
lemma sum_exp_neg_div_le {K : ℕ} (c : ℕ → ℝ) {a V : ℝ} (hc : ∀ j < K, 0 < c j)
    (hsum : ∑ j ∈ Finset.range K, c j ≤ V) (hVa : V ≤ a) :
    ∑ j ∈ Finset.range K, Real.exp (-(a / c j)) ≤ Real.exp (-(a / V)) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (Real.exp_pos _).le
  have hV : 0 < V := (Finset.sum_pos (fun j hj => hc j (Finset.mem_range.1 hj)) (by simp [hK.ne'])).trans_le hsum
  have hcV : ∀ j < K, c j ≤ V := fun j hj =>
    (Finset.single_le_sum (fun i hi => (hc i (Finset.mem_range.1 hi)).le) (Finset.mem_range.2 hj)).trans hsum
  calc ∑ j ∈ Finset.range K, Real.exp (-(a / c j))
      ≤ ∑ j ∈ Finset.range K, c j / V * Real.exp (-(a / V)) :=
        Finset.sum_le_sum fun j hj => exp_neg_div_le (hc j (Finset.mem_range.1 hj)) (hcV j (Finset.mem_range.1 hj)) hVa
    _ = (∑ j ∈ Finset.range K, c j) / V * Real.exp (-(a / V)) := by rw [← Finset.sum_mul, Finset.sum_div]
    _ ≤ 1 * Real.exp (-(a / V)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_one hV]
        exact hsum
    _ = Real.exp (-(a / V)) := one_mul _

/-! ### The pieces -/

/-- The start of the `j`-th piece: the first time in `[s₀, s₁]` at which `ξ ≥ 2^j ξ(s₀)`, and `s₁` if there is none. -/
noncomputable def pieceStart (ξ : ℝ → ℝ) (s₀ s₁ : ℝ≥0) (j : ℕ) : ℝ≥0 :=
  sInf ({t : ℝ≥0 | s₀ ≤ t ∧ t ≤ s₁ ∧ 2 ^ j * ξ s₀ ≤ ξ t} ∪ {s₁})

section Pieces

variable {ξ : ℝ → ℝ} {s₀ s₁ : ℝ≥0}

lemma pieceStart_le (j : ℕ) : pieceStart ξ s₀ s₁ j ≤ s₁ :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

lemma le_pieceStart (hs : s₀ ≤ s₁) (j : ℕ) : s₀ ≤ pieceStart ξ s₀ s₁ j := by
  refine le_csInf ⟨s₁, Or.inr rfl⟩ fun t ht => ?_
  rcases ht with ht | ht
  · exact ht.1
  · rw [Set.mem_singleton_iff.1 ht]; exact hs

lemma pieceStart_zero (hs : s₀ ≤ s₁) : pieceStart ξ s₀ s₁ 0 = s₀ :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) (Or.inl ⟨le_rfl, hs, by simp⟩)) (le_pieceStart hs 0)

lemma pieceStart_mono (hξ0 : 0 < ξ s₀) {i j : ℕ} (hij : i ≤ j) : pieceStart ξ s₀ s₁ i ≤ pieceStart ξ s₀ s₁ j := by
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨s₁, Or.inr rfl⟩ fun t ht => ?_
  rcases ht with ht | ht
  · refine Or.inl ⟨ht.1, ht.2.1, le_trans ?_ ht.2.2⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) hξ0.le
  · exact Or.inr ht

/-- Before the start of the `j`-th piece, `ξ < 2^j ξ(s₀)`. -/
lemma lt_of_lt_pieceStart {j : ℕ} {t : ℝ≥0} (ht0 : s₀ ≤ t) (ht : t < pieceStart ξ s₀ s₁ j) :
    ξ t < 2 ^ j * ξ s₀ := by
  by_contra h
  push Not at h
  have ht1 : t ≤ s₁ := ht.le.trans (pieceStart_le j)
  have hmem : t ∈ ({t : ℝ≥0 | s₀ ≤ t ∧ t ≤ s₁ ∧ 2 ^ j * ξ s₀ ≤ ξ t} ∪ {s₁}) := Or.inl ⟨ht0, ht1, h⟩
  exact (csInf_le (OrderBot.bddBelow _) hmem).not_gt ht

/-- After the start of the `j`-th piece, `ξ ≥ 2^j ξ(s₀)`. -/
lemma le_of_pieceStart_lt (hξ : MonotoneOn ξ (Icc (s₀ : ℝ) s₁)) {j : ℕ} {t : ℝ≥0} (ht : pieceStart ξ s₀ s₁ j < t)
    (ht1 : t ≤ s₁) : 2 ^ j * ξ s₀ ≤ ξ t := by
  obtain ⟨e, he, het⟩ := exists_lt_of_csInf_lt ⟨s₁, Or.inr rfl⟩ ht
  rcases he with he | he
  · refine he.2.2.trans (hξ (show (e : ℝ) ∈ Icc (s₀ : ℝ) s₁ from ⟨NNReal.coe_le_coe.2 he.1, NNReal.coe_le_coe.2 he.2.1⟩)
      (show (t : ℝ) ∈ Icc (s₀ : ℝ) s₁ from ⟨NNReal.coe_le_coe.2 (he.1.trans het.le), NNReal.coe_le_coe.2 ht1⟩)
      (NNReal.coe_le_coe.2 het.le))
  · rw [Set.mem_singleton_iff.1 he] at het
    exact absurd ht1 (not_le.2 het)

/-- Past the doublings, the pieces have reached `s₁`. -/
lemma pieceStart_eq_of_lt (hξ : MonotoneOn ξ (Icc (s₀ : ℝ) s₁)) {j : ℕ} (hj : ξ s₁ < 2 ^ j * ξ s₀) :
    pieceStart ξ s₀ s₁ j = s₁ := by
  refine le_antisymm (pieceStart_le j) (le_csInf ⟨s₁, Or.inr rfl⟩ fun t ht => ?_)
  rcases ht with ht | ht
  · exfalso
    have := hξ (show (t : ℝ) ∈ Icc (s₀ : ℝ) s₁ from ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2.1⟩)
      (show (s₁ : ℝ) ∈ Icc (s₀ : ℝ) s₁ from ⟨NNReal.coe_le_coe.2 (ht.1.trans ht.2.1), le_rfl⟩)
      (NNReal.coe_le_coe.2 ht.2.1)
    linarith [ht.2.2]
  · rw [Set.mem_singleton_iff.1 ht]

/-- **Pathwise peeling.** If on each piece `j < K` the path moves by at most `y 2^j` from the start of the piece, and the pieces
reach `s₁` at `K`, then `|f(s) - f(s₀)| ≤ 2 y ξ(s)/ξ(s₀)` on `[s₀, s₁]`. -/
lemma peel_path (hs : s₀ ≤ s₁) (hξ0 : 0 < ξ s₀) (hξ : MonotoneOn ξ (Icc (s₀ : ℝ) s₁)) {K : ℕ}
    (hK : pieceStart ξ s₀ s₁ K = s₁) (f : ℝ≥0 → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hf : ∀ j < K, ∀ s : ℝ≥0, pieceStart ξ s₀ s₁ j ≤ s → s ≤ pieceStart ξ s₀ s₁ (j + 1) →
      |f s - f (pieceStart ξ s₀ s₁ j)| ≤ y * 2 ^ j) :
    ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → |f s - f s₀| ≤ 2 * y * (ξ s / ξ s₀) := by
  set a := pieceStart ξ s₀ s₁ with ha
  have ha0 : a 0 = s₀ := pieceStart_zero hs
  -- the starts of the pieces
  have hstart : ∀ j ≤ K, |f (a j) - f s₀| ≤ y * (2 ^ j - 1) := by
    intro j hj
    induction j with
    | zero => simp [ha0]
    | succ j ih =>
      have h1 := hf j (by omega) (a (j + 1)) (pieceStart_mono hξ0 (Nat.le_succ j)) le_rfl
      have h2 := ih (by omega)
      calc |f (a (j + 1)) - f s₀| ≤ |f (a (j + 1)) - f (a j)| + |f (a j) - f s₀| := abs_sub_le _ _ _
        _ ≤ y * 2 ^ j + y * (2 ^ j - 1) := add_le_add h1 h2
        _ = y * (2 ^ (j + 1) - 1) := by ring
  intro s hs0 hs1
  rcases eq_or_lt_of_le hs0 with h | h
  · rw [← h, sub_self, abs_zero]
    rw [div_self hξ0.ne', mul_one]
    positivity
  -- the piece containing `s`
  have hex : ∃ j, s ≤ a (j + 1) := ⟨K, hs1.trans (hK ▸ pieceStart_mono hξ0 (Nat.le_succ K))⟩
  classical
  let j := Nat.find hex
  have hj : s ≤ a (j + 1) := Nat.find_spec hex
  have hjlt : a j < s := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, ha0]; exact h
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact not_le.1 this
  have hjK : j < K := by
    by_contra hc
    push Not at hc
    have : a K ≤ a j := pieceStart_mono hξ0 hc
    rw [hK] at this
    exact absurd (hjlt.trans_le hs1) (not_lt.2 this)
  have h1 := hf j hjK s hjlt.le hj
  have h2 := hstart j hjK.le
  have hξs : 2 ^ j * ξ s₀ ≤ ξ s := le_of_pieceStart_lt hξ hjlt hs1
  calc |f s - f s₀| ≤ |f s - f (a j)| + |f (a j) - f s₀| := abs_sub_le _ _ _
    _ ≤ y * 2 ^ j + y * (2 ^ j - 1) := add_le_add h1 h2
    _ ≤ 2 * y * 2 ^ j := by nlinarith
    _ ≤ 2 * y * (ξ s / ξ s₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ hξ0]
        exact hξs

end Pieces

end QD.Persist
