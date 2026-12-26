module

public import QD.Proofs.Persist.ChainProb
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Persistence: one normalized test across all the pieces, with the union bound

Proposition 8.11 (Step 2, (8.32) across the corrections) and (Step 4, the union
over the pieces). Given, on every piece `[a, b]` between the corrections, the damped comparison outside an event of
conditional probability `ε` (the form of `QD.Persist.Setup.fourth_piece`, `column_piece`, `block_piece`, `schatten_piece`,
with `F` a primitive of the error, `Ypc` the value before the jump at a correction), outside an event of conditional
probability `(|T| + 1) ε` the comparison holds from `s_in` at every time `t ≤ τ`, with the absolute jumps at the corrections
`u ≤ t`.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace QD.Persist

/-- The jumps at the piece ends before a time, and at the time itself, are among the jumps at the corrections up to it. -/
lemma sum_jumps_le {t : ℕ → ℝ≥0} {j K : ℕ} (hjK : j < K) (hmono : ∀ i i', i < i' → i' ≤ K → t i < t i')
    {T : Finset ℝ≥0} {D : ℝ≥0 → ℝ} (hD0 : ∀ u, 0 ≤ D u) (hDT : ∀ u, u ∉ T → D u = 0) {s : ℝ≥0}
    (h1 : t j ≤ s) :
    ∑ i ∈ range j, D (t (i + 1)) + (if t j < s then D s else 0) ≤ ∑ u ∈ T with u ≤ s, D u := by
  classical
  let S := (range j).image fun i => t (i + 1)
  have hinj : Set.InjOn (fun i => t (i + 1)) (range j) := by
    intro i hi i' hi' he
    simp only [coe_range, Set.mem_Iio] at hi hi'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hmono (i + 1) (i' + 1) (by omega) (by omega)).ne he
    · exact (hmono (i' + 1) (i + 1) (by omega) (by omega)).ne he.symm
  have hS : ∑ i ∈ range j, D (t (i + 1)) = ∑ u ∈ S, D u := (sum_image fun i hi i' hi' he => hinj hi hi' he).symm
  have hSle : ∀ u ∈ S, u ≤ t j := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    rcases (show i + 1 ≤ j by simp only [mem_range] at hi; omega).lt_or_eq with h | h
    · exact (hmono _ _ h (by omega)).le
    · rw [h]
  -- the sum over a set of times `≤ s` is at most the sum over the corrections `≤ s`
  have hsub : ∀ U : Finset ℝ≥0, (∀ u ∈ U, u ≤ s) → ∑ u ∈ U, D u ≤ ∑ u ∈ T with u ≤ s, D u := by
    intro U hU
    rw [← sum_filter_of_ne (p := fun u => u ∈ T) (fun u _ h => by by_contra hn; exact h (hDT u hn))]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hD0 u
    rw [mem_filter] at hu ⊢
    exact ⟨hu.2, hU u hu.1⟩
  rw [hS]
  by_cases hlt : t j < s
  · simp only [hlt, ↓reduceIte]
    rw [add_comm, ← sum_insert (fun h => (hSle s h).not_gt hlt)]
    refine hsub _ fun u hu => ?_
    rcases mem_insert.1 hu with rfl | hu
    · exact le_rfl
    · exact (hSle u hu).trans h1
  · simp only [hlt, ↓reduceIte, add_zero]
    exact hsub _ fun u hu => (hSle u hu).trans h1

/-- **One normalized test across all the pieces.** -/
theorem chain_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {sIn sFin : ℝ≥0} (hsIF : sIn < sFin)
    {T : Finset ℝ≥0} (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) {Y Ypc : ℝ≥0 → Ω → ℝ}
    (hYpc : ∀ u ω, u ∉ T → Ypc u ω = Y u ω) {ξ : ℝ → ℝ}
    (hξ0 : ∀ u : ℝ≥0, sIn ≤ u → u ≤ sFin → 0 < ξ u)
    (hξ : ∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ sFin → ξ u ≤ ξ u') {F : ℝ → ℝ} (hF : Monotone F) {cf x : ℝ}
    (hx : 0 ≤ x) {τ : Ω → ℝ} {A : Set Ω} {ε : ℝ≥0∞}
    (hpiece : ∀ a b : ℝ≥0, sIn ≤ a → a < b → b ≤ sFin → (∀ u ∈ T, ¬ (a < u ∧ u < b)) →
      P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ τ ω ∧
        ξ a / ξ t * Y a ω + cf * (1 - ξ a / ξ t) + (F t - F a) + 2 * x < Ypc t ω}) ≤ ε * P A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : ℝ) ≤ τ ω ∧
      ξ sIn / ξ t * Y sIn ω + cf * (1 - ξ sIn / ξ t) + ((F t - F sIn) + 2 * x * (T.card + 1) +
        ∑ u ∈ T with u ≤ t, |Y u ω - Ypc u ω|) < Y t ω}) ≤ ((T.card + 1 : ℕ) : ℝ≥0∞) * ε * P A := by
  classical
  let t : ℕ → ℝ≥0 := pieceTime sIn sFin T
  let K := pieceCount sIn sFin T
  have ht0 : t 0 = sIn := pieceTime_zero hsIF hT
  have htK : t K = sFin := pieceTime_count hsIF hT
  have hmono : Monotone t := pieceTime_monotone hsIF hT
  have hsm : ∀ i i', i < i' → i' ≤ K → t i < t i' := fun i i' h h' => pieceTime_strictMono h h' hsIF
  let Bad : ℕ → Set Ω := fun j => A ∩ {ω | ∃ s : ℝ≥0, t j < s ∧ s ≤ t (j + 1) ∧ (s : ℝ) ≤ τ ω ∧
    ξ (t j) / ξ s * Y (t j) ω + cf * (1 - ξ (t j) / ξ s) + (F s - F (t j)) + 2 * x < Ypc s ω}
  have hBad : ∀ j ∈ range K, P (Bad j) ≤ ε * P A := by
    intro j hj
    rw [mem_range] at hj
    exact hpiece (t j) (t (j + 1)) (ht0 ▸ hmono (Nat.zero_le j)) (hsm j (j + 1) (by omega) (by omega))
      (htK ▸ hmono (show j + 1 ≤ K by omega)) (not_mem_between hj hsIF)
  have hsub : A ∩ {ω | ∃ t' : ℝ≥0, sIn ≤ t' ∧ t' ≤ sFin ∧ (t' : ℝ) ≤ τ ω ∧
      ξ sIn / ξ t' * Y sIn ω + cf * (1 - ξ sIn / ξ t') + ((F t' - F sIn) + 2 * x * (T.card + 1) +
        ∑ u ∈ T with u ≤ t', |Y u ω - Ypc u ω|) < Y t' ω} ⊆ ⋃ j ∈ range K, Bad j := by
    rintro ω ⟨hωA, t', h1, h2, h3, hbad⟩
    by_contra hω
    simp only [Set.mem_iUnion, not_exists] at hω
    have hgood : ∀ j < K, ∀ s : ℝ≥0, t j < s → s ≤ t (j + 1) → (s : ℝ) ≤ τ ω →
        Ypc s ω ≤ ξ (t j) / ξ s * Y (t j) ω + cf * (1 - ξ (t j) / ξ s) + (F s - F (t j)) + 2 * x := by
      intro j hj s hs1 hs2 hs3
      by_contra hn
      exact hω j (mem_range.2 hj) ⟨hωA, s, hs1, hs2, hs3, not_le.1 hn⟩
    let D : ℝ≥0 → ℝ := fun u => |Y u ω - Ypc u ω|
    have hD0 : ∀ u, 0 ≤ D u := fun u => abs_nonneg _
    have hDT : ∀ u, u ∉ T → D u = 0 := fun u hu => by simp only [D, hYpc u ω hu, sub_self, abs_zero]
    have hYD : ∀ u, Y u ω ≤ Ypc u ω + D u := fun u => by
      have := le_abs_self (Y u ω - Ypc u ω)
      simp only [D]
      linarith
    have hξ0' : ∀ s : ℝ≥0, t 0 ≤ s → s ≤ t K → 0 < ξ s := fun s a b => hξ0 s (ht0 ▸ a) (htK ▸ b)
    have hξ' : ∀ s s' : ℝ≥0, t 0 ≤ s → s ≤ s' → s' ≤ t K → ξ s ≤ ξ s' :=
      fun s s' a b c => hξ s s' (ht0 ▸ a) b (htK ▸ c)
    obtain ⟨hA, hB⟩ := chain_det (Y := fun u => Y u ω) (Ypc := fun u => Ypc u ω) hmono hξ0' hξ' hD0 hYD hF hx hgood
    obtain ⟨j, hj, hj1, hj2⟩ := exists_piece hsIF hT h1 h2
    have hj1' : t j ≤ t' := hj1
    have hj2' : t' ≤ t (j + 1) := hj2
    have hJ := sum_jumps_le (t := t) hj hsm hD0 hDT hj1'
    have hjr : (j : ℝ) + 1 ≤ T.card + 1 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hj
      have hKc : (K : ℝ) ≤ T.card + 1 := by exact_mod_cast pieceCount_le
      push_cast at this
      linarith
    rw [ht0] at hA hB
    by_cases hlt : t j < t'
    · have hb := hB j hj t' hlt hj2' h3
      simp only [hlt, ↓reduceIte] at hJ
      have h2x : 2 * x * j + 2 * x ≤ 2 * x * (T.card + 1) := by nlinarith
      linarith
    · have heq : t j = t' := le_antisymm hj1' (not_lt.1 hlt)
      simp only [hlt, ↓reduceIte, add_zero] at hJ
      have ha := hA j hj.le (by rw [heq]; exact h3)
      rw [heq] at ha
      have h2x : 2 * x * j ≤ 2 * x * (T.card + 1) := by nlinarith
      linarith
  calc P (A ∩ _) ≤ P (⋃ j ∈ range K, Bad j) := measure_mono hsub
    _ ≤ ∑ j ∈ range K, P (Bad j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range K, ε * P A := sum_le_sum hBad
    _ = (K : ℝ≥0∞) * (ε * P A) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((T.card + 1 : ℕ) : ℝ≥0∞) * ε * P A := by
      rw [mul_assoc]
      exact mul_le_mul_left (by exact_mod_cast pieceCount_le) _

end QD.Persist
