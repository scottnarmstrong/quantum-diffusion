module

public import QD.Proofs.Schatten.Sum

/-!
# The case analysis of the splits (Step 3 and Step 4)

proof of Lemma 8.18-486: the pure split carrying the tested factor is leading; a split with `k₂ ≠ 0` gains `γ_{|k₂|}⁻¹ ≤ h⁻¹`;
the pure split with the tested factor at the other end gains from `w_k ≤ 24(1 + C_w)h²` and the order-zero bound; a mixed split with
`k₂ = 0` gains from the order of its factors, or (with jumps, `|k| > q_*`) has small coefficients.
-/

@[expose] public section

namespace QD.Schatten

/-- The bound of a split for the row concatenation. -/
noncomputable def rowB (C : ℝ) (γ : ℕ → ℝ) (w N : (Fin 3 → ℕ) → ℝ) (k : Fin 3 → ℕ) (x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) : ℝ :=
  √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w (k - x.1 - x.2)) * N x.1

/-- The bound of a split for the column concatenation. -/
noncomputable def colB (C : ℝ) (γ : ℕ → ℝ) (w N : (Fin 3 → ℕ) → ℝ) (k : Fin 3 → ℕ) (x : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) : ℝ :=
  √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w x.1) * N (k - x.1 - x.2)

lemma sub_eq_self_iff {k j : Fin 3 → ℕ} (h : j ≤ k) : k - j = k ↔ j = 0 := by
  constructor
  · intro e
    funext i
    have := congrFun e i
    have := h i
    simp only [Pi.sub_apply] at *
    change j i = 0
    omega
  · intro e
    rw [e, tsub_zero]

lemma sub_eq_zero_iff' {k j : Fin 3 → ℕ} (h : j ≤ k) : k - j = 0 ↔ j = k := by
  constructor
  · intro e
    funext i
    have := congrFun e i
    have := h i
    simp only [Pi.sub_apply, Pi.zero_apply] at *
    omega
  · intro e
    rw [e, tsub_self]

lemma one_le_mia {j : Fin 3 → ℕ} (h : j ≠ 0) : 1 ≤ multiIndexAbs j := by
  by_contra hc
  exact h (mia_eq_zero.1 (by omega))

lemma gamma_inv_sq_le {γ : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (hγh : ∀ n, 1 ≤ n → h ≤ γ n) {j : Fin 3 → ℕ} (hj : j ≠ 0) :
    (γ (multiIndexAbs j) ^ 2)⁻¹ ≤ (h ^ 2)⁻¹ := by
  have := hγh _ (one_le_mia hj)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le this 2)

section Common

variable {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : γ 0 = 1) {h : ℝ} (hh : 0 < h) (hγh : ∀ n, 1 ≤ n → h ≤ γ n)
  {C : ℝ} (hC : 0 ≤ C) {w N : (Fin 3 → ℕ) → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hN0 : ∀ j, 0 ≤ N j)
  {Wt Wr Wh Nt N0 Nall Nmix : ℝ} {q : ℕ}
  (hWt : ∀ j, w j ≤ Wt) (hWr : ∀ j, w j ≤ Wr) (hWh : ∀ j, q ≤ multiIndexAbs j → w j ≤ Wh)
  {k : Fin 3 → ℕ} (hk : k ≠ 0) (hkq : q ≤ multiIndexAbs k)
  (hNt : N k ≤ Nt) (hNz : N 0 ≤ N0) (hNall : ∀ j, j ≤ k → N j ≤ Nall)
  (hNmix : ∀ j, j ≤ k → multiIndexAbs j < q → N j ≤ Nmix)

include hγ hγ0 hh hγh hC hw0 hN0 hWt hWr hWh hk hkq hNt hNz hNall hNmix in
/-- **The row concatenation, summed over the splits.** -/
lemma row_sum_le :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * rowB C γ w N k x ≤
      √(C * Wt) * Nt + ((√(C * (h ^ 2)⁻¹ * Wr) * Nall + √(C * Wh) * N0 +
        (if multiIndexAbs k ≤ q then √(C * Wt) * Nmix else 0)) * threeS γ k +
        (if multiIndexAbs k ≤ q then 0 else √(C * Wr) * Nall) * threeM γ k) := by
  have hγ0' : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by rw [mia_eq_zero.2 rfl, hγ0]; norm_num
  have hNall0 : 0 ≤ Nall := (hN0 0).trans (hNall 0 (zero_le))
  have hNz0 : 0 ≤ N0 := (hN0 0).trans hNz
  have hx₀ : (⟨k, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) ∈ splits k := mem_splits.2 ⟨le_rfl, zero_le⟩
  have hc₀ : splitCoeff γ (⟨k, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).1 (⟨k, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).2
      (k - (⟨k, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).1 - (⟨k, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).2) = 1 := by
    simp only [tsub_self]
    exact splitCoeff_lead hγ hγ0 k
  refine sum_split_le_lead hγ k _ ⟨k, 0⟩ hx₀ hc₀ ?_ ?_ ?_ ?_
  · refine add_nonneg (add_nonneg (by positivity) (by positivity)) ?_
    split_ifs with hq
    · have : 0 ≤ Nmix := (hN0 0).trans (hNmix 0 (zero_le) (by
        rw [mia_eq_zero.2 rfl]
        exact lt_of_lt_of_le (one_le_mia hk) hq))
      positivity
    · exact le_rfl
  · split_ifs <;> positivity
  · simp only [rowB, tsub_self, hγ0']
    rw [mul_one]
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWt 0) hC)) hNt (hN0 k) (Real.sqrt_nonneg _)
  · intro x hx hne
    obtain ⟨h1, h2, h3⟩ := splits_le hx
    have hsum := splits_parts hx
    have hδ1 : 0 ≤ √(C * Wh) * N0 := by positivity
    have hδ2 : 0 ≤ if multiIndexAbs k ≤ q then √(C * Wt) * Nmix else 0 := by
      split_ifs with hq
      · have : 0 ≤ Nmix := (hN0 0).trans (hNmix 0 (zero_le) (by
          rw [mia_eq_zero.2 rfl]
          exact lt_of_lt_of_le (one_le_mia hk) hq))
        positivity
      · exact le_rfl
    have hK0 : 0 ≤ if IsPure k x then (0 : ℝ) else (if multiIndexAbs k ≤ q then 0 else √(C * Wr) * Nall) := by
      split_ifs <;> positivity
    have hδ0 : 0 ≤ √(C * (h ^ 2)⁻¹ * Wr) * Nall := by positivity
    unfold rowB
    by_cases hx2 : x.2 = 0
    · by_cases hx1 : x.1 = 0
      · -- the pure split `(0, 0, k)`
        have e3 : k - x.1 - x.2 = k := by rw [hx1, hx2, tsub_zero, tsub_zero]
        rw [e3, hx2, hγ0', mul_one, hx1]
        have : √(C * w k) * N 0 ≤ √(C * Wh) * N0 :=
          mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWh k hkq) hC)) hNz (hN0 0) (Real.sqrt_nonneg _)
        linarith
      · -- a mixed split with `k₂ = 0`
        have hx1k : x.1 ≠ k := by
          intro e
          apply hne
          rcases x with ⟨a, b⟩
          simp only at e hx2
          rw [e, hx2]
        have hnp : ¬ IsPure k x := by
          rintro (e | e | e)
          · exact hx1k e
          · exact hk (e ▸ hx2)
          · rw [hx2, tsub_zero, sub_eq_self_iff h1] at e
            exact hx1 e
        rw [ite_eq_right hnp]
        rw [hx2, hγ0', mul_one]
        by_cases hq : multiIndexAbs k ≤ q
        · rw [ite_eq_left hq, ite_eq_left hq, add_zero]
          have hlt : multiIndexAbs x.1 < q := lt_of_lt_of_le (mia_lt h1 hx1k) hq
          have : √(C * w (k - x.1 - 0)) * N x.1 ≤ √(C * Wt) * Nmix :=
            mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWt _) hC)) (hNmix _ h1 hlt) (hN0 _)
              (Real.sqrt_nonneg _)
          linarith
        · rw [ite_eq_right hq, ite_eq_right hq, add_zero]
          have : √(C * w (k - x.1 - 0)) * N x.1 ≤ √(C * Wr) * Nall :=
            mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWr _) hC)) (hNall _ h1) (hN0 _)
              (Real.sqrt_nonneg _)
          linarith
    · -- a split with `k₂ ≠ 0`
      have hg := gamma_inv_sq_le hh hγh hx2
      have : √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w (k - x.1 - x.2)) * N x.1 ≤
          √(C * (h ^ 2)⁻¹ * Wr) * Nall := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (hNall _ h1) (hN0 _) (Real.sqrt_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg hC) (hWr _) (hw0 _) (by positivity)
      linarith

include hγ hγ0 hh hγh hC hw0 hN0 hWt hWr hWh hk hkq hNt hNz hNall hNmix in
/-- **The column concatenation, summed over the splits.** -/
lemma col_sum_le :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * colB C γ w N k x ≤
      √(C * Wt) * Nt + ((√(C * (h ^ 2)⁻¹ * Wr) * Nall + √(C * Wh) * N0 +
        (if multiIndexAbs k ≤ q then √(C * Wt) * Nmix else 0)) * threeS γ k +
        (if multiIndexAbs k ≤ q then 0 else √(C * Wr) * Nall) * threeM γ k) := by
  have hγ0' : (γ (multiIndexAbs (0 : Fin 3 → ℕ)) ^ 2)⁻¹ = 1 := by rw [mia_eq_zero.2 rfl, hγ0]; norm_num
  have hNall0 : 0 ≤ Nall := (hN0 0).trans (hNall 0 (zero_le))
  have hNz0 : 0 ≤ N0 := (hN0 0).trans hNz
  have hx₀ : (⟨0, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ) ∈ splits k := mem_splits.2 ⟨zero_le, zero_le⟩
  have hc₀ : splitCoeff γ (⟨0, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).1 (⟨0, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).2
      (k - (⟨0, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).1 - (⟨0, 0⟩ : Σ _ : Fin 3 → ℕ, Fin 3 → ℕ).2) = 1 := by
    simp only [tsub_zero]
    exact splitCoeff_lead' hγ hγ0 k
  refine sum_split_le_lead hγ k _ ⟨0, 0⟩ hx₀ hc₀ ?_ ?_ ?_ ?_
  · refine add_nonneg (add_nonneg (by positivity) (by positivity)) ?_
    split_ifs with hq
    · have : 0 ≤ Nmix := (hN0 0).trans (hNmix 0 (zero_le) (by
        rw [mia_eq_zero.2 rfl]
        exact lt_of_lt_of_le (one_le_mia hk) hq))
      positivity
    · exact le_rfl
  · split_ifs <;> positivity
  · simp only [colB, tsub_zero, hγ0']
    rw [mul_one]
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWt 0) hC)) hNt (hN0 k) (Real.sqrt_nonneg _)
  · intro x hx hne
    obtain ⟨h1, h2, h3⟩ := splits_le hx
    have hsum := splits_parts hx
    have hδ1 : 0 ≤ √(C * Wh) * N0 := by positivity
    have hδ2 : 0 ≤ if multiIndexAbs k ≤ q then √(C * Wt) * Nmix else 0 := by
      split_ifs with hq
      · have : 0 ≤ Nmix := (hN0 0).trans (hNmix 0 (zero_le) (by
          rw [mia_eq_zero.2 rfl]
          exact lt_of_lt_of_le (one_le_mia hk) hq))
        positivity
      · exact le_rfl
    have hK0 : 0 ≤ if IsPure k x then (0 : ℝ) else (if multiIndexAbs k ≤ q then 0 else √(C * Wr) * Nall) := by
      split_ifs <;> positivity
    have hδ0 : 0 ≤ √(C * (h ^ 2)⁻¹ * Wr) * Nall := by positivity
    unfold colB
    by_cases hx2 : x.2 = 0
    · have hx3eq : k - x.1 - x.2 = k - x.1 := by rw [hx2, tsub_zero]
      by_cases hx3 : k - x.1 = 0
      · -- the pure split `(k, 0, 0)`
        have hx1 : x.1 = k := (sub_eq_zero_iff' h1).1 hx3
        rw [hx3eq, hx3, hx2, hγ0', mul_one, hx1]
        have : √(C * w k) * N 0 ≤ √(C * Wh) * N0 :=
          mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWh k hkq) hC)) hNz (hN0 0) (Real.sqrt_nonneg _)
        linarith
      · -- a mixed split with `k₂ = 0`
        have hx1 : x.1 ≠ 0 := by
          intro e
          apply hne
          rcases x with ⟨a, b⟩
          simp only at e hx2
          rw [e, hx2]
        have hx3k : k - x.1 ≠ k := fun e => hx1 ((sub_eq_self_iff h1).1 e)
        have hnp : ¬ IsPure k x := by
          rintro (e | e | e)
          · exact hx3 ((sub_eq_zero_iff' h1).2 e)
          · exact hk (e ▸ hx2)
          · rw [hx2, tsub_zero] at e
            exact hx3k e
        rw [ite_eq_right hnp]
        rw [hx3eq, hx2, hγ0', mul_one]
        have hle : k - x.1 ≤ k := tsub_le_self
        by_cases hq : multiIndexAbs k ≤ q
        · rw [ite_eq_left hq, ite_eq_left hq, add_zero]
          have hlt : multiIndexAbs (k - x.1) < q := lt_of_lt_of_le (mia_lt hle hx3k) hq
          have : √(C * w x.1) * N (k - x.1) ≤ √(C * Wt) * Nmix :=
            mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWt _) hC)) (hNmix _ hle hlt) (hN0 _)
              (Real.sqrt_nonneg _)
          linarith
        · rw [ite_eq_right hq, ite_eq_right hq, add_zero]
          have : √(C * w x.1) * N (k - x.1) ≤ √(C * Wr) * Nall :=
            mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hWr _) hC)) (hNall _ hle) (hN0 _)
              (Real.sqrt_nonneg _)
          linarith
    · -- a split with `k₂ ≠ 0`
      have hg := gamma_inv_sq_le hh hγh hx2
      have : √(C * (γ (multiIndexAbs x.2) ^ 2)⁻¹ * w x.1) * N (k - x.1 - x.2) ≤
          √(C * (h ^ 2)⁻¹ * Wr) * Nall := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (hNall _ h3) (hN0 _) (Real.sqrt_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg hC) (hWr _) (hw0 _) (by positivity)
      linarith

end Common

/-- **The martingale, summed over the splits.** -/
lemma mart_sum_le {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {op : (Fin 3 → ℕ) → ℝ} (hop : ∀ j, 0 ≤ op j) {δ O : ℝ} {q : ℕ}
    {k : Fin 3 → ℕ} (hhalf : ∀ j, j ≤ k → 2 * multiIndexAbs j ≤ q → op j ≤ δ) (hall : ∀ j, j ≤ k → op j ≤ O) :
    ∑ x ∈ splits k, splitCoeff γ x.1 x.2 (k - x.1 - x.2) * min (op x.1) (op (k - x.1 - x.2)) ≤
      δ * threeS γ k + (if multiIndexAbs k ≤ q then 0 else O) * threeM γ k := by
  refine sum_split_le hγ k _ fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := splits_le hx
  have hsum := splits_parts hx
  have habs : multiIndexAbs x.1 + multiIndexAbs (k - x.1 - x.2) ≤ multiIndexAbs k := by
    have := congrArg multiIndexAbs hsum
    rw [QD.Lib.multiIndexAbs_add, QD.Lib.multiIndexAbs_add] at this
    omega
  have hδ : 0 ≤ δ := (hop 0).trans (hhalf 0 (zero_le) (by rw [mia_eq_zero.2 rfl]; omega))
  have hK : 0 ≤ if IsPure k x then (0 : ℝ) else (if multiIndexAbs k ≤ q then 0 else O) := by
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact (hop 0).trans (hall 0 (zero_le))
  by_cases hq : multiIndexAbs k ≤ q
  · have : min (op x.1) (op (k - x.1 - x.2)) ≤ δ := by
      by_cases h : 2 * multiIndexAbs x.1 ≤ q
      · exact (min_le_left _ _).trans (hhalf _ h1 h)
      · exact (min_le_right _ _).trans (hhalf _ h3 (by omega))
    linarith
  · by_cases hp : IsPure k x
    · have hz : x.1 = 0 ∨ k - x.1 - x.2 = 0 := by
        rcases hp with e | e | e
        · right
          rw [e, tsub_self, zero_tsub]
        · left
          have := congrArg multiIndexAbs hsum
          rw [QD.Lib.multiIndexAbs_add, QD.Lib.multiIndexAbs_add, e] at this
          exact mia_eq_zero.1 (by omega)
        · left
          have := congrArg multiIndexAbs hsum
          rw [QD.Lib.multiIndexAbs_add, QD.Lib.multiIndexAbs_add, e] at this
          exact mia_eq_zero.1 (by omega)
      have h0 : op 0 ≤ δ := hhalf 0 (zero_le) (by rw [mia_eq_zero.2 rfl]; omega)
      rcases hz with e | e
      · have := min_le_left (op x.1) (op (k - x.1 - x.2))
        rw [e] at this ⊢
        linarith
      · have := min_le_right (op x.1) (op (k - x.1 - x.2))
        rw [e] at this ⊢
        linarith
    · rw [ite_eq_right hp, ite_eq_right hq]
      have := (min_le_left (op x.1) (op (k - x.1 - x.2))).trans (hall _ h1)
      linarith

end QD.Schatten
