module

public import QD.Proofs.Persist.ChainUnion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Persistence: one normalized test across the pieces of a window

Proposition 8.11 (Step 2, (8.32)) and ("(8.32) is used only within these
windows"). `QD.Persist.chain_prob` on a window `[s₁, w]` (from `s_in` to the first correction after which `k` is not tested, or a
doubling interval for the Schatten test of the continuation), in the form produced by the `*_piece` lemmas: the error is
`K ∫ h²` and the value before the jump at the end `b ∈ T` of a piece is `Ypre b`. The corrections of the window are
`T_w = {u ∈ T : s₁ < u ≤ w}`.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace QD.Persist

/-- The error primitive `K ∫_{s₁}^{t} h²`, with `t` clamped to `[s₁, w]` so that it is monotone on all of `ℝ`. -/
noncomputable def errPrim (K : ℝ) (hf : ℝ → ℝ) (s₁ w : ℝ) (t : ℝ) : ℝ :=
  K * ∫ s in s₁..max s₁ (min t w), hf s ^ 2

lemma errPrim_sub {K : ℝ} {hf : ℝ → ℝ} {s₁ w : ℝ} (hint : IntervalIntegrable (fun s => hf s ^ 2) volume s₁ w)
    {a t : ℝ} (ha : s₁ ≤ a) (hat : a ≤ t) (ht : t ≤ w) :
    errPrim K hf s₁ w t - errPrim K hf s₁ w a = K * ∫ s in a..t, hf s ^ 2 := by
  unfold errPrim
  rw [min_eq_left ht, min_eq_left (hat.trans ht), max_eq_right ha, max_eq_right (ha.trans hat), ← mul_sub,
    intervalIntegral.integral_interval_sub_left]
  · refine hint.mono_set ?_
    rw [Set.uIcc_of_le (ha.trans (hat.trans ht)), Set.uIcc_of_le (ha.trans hat)]
    exact Set.Icc_subset_Icc le_rfl ht
  · refine hint.mono_set ?_
    rw [Set.uIcc_of_le (ha.trans (hat.trans ht)), Set.uIcc_of_le ha]
    exact Set.Icc_subset_Icc le_rfl (hat.trans ht)

lemma errPrim_mono {K : ℝ} (hK : 0 ≤ K) {hf : ℝ → ℝ} {s₁ w : ℝ} (hsw : s₁ ≤ w)
    (hint : IntervalIntegrable (fun s => hf s ^ 2) volume s₁ w) : Monotone (errPrim K hf s₁ w) := by
  intro t t' htt'
  have h1 : s₁ ≤ max s₁ (min t w) := le_max_left _ _
  have h2 : max s₁ (min t w) ≤ max s₁ (min t' w) := max_le_max le_rfl (min_le_min htt' le_rfl)
  have h3 : max s₁ (min t' w) ≤ w := max_le hsw (min_le_right _ _)
  have key := errPrim_sub (K := K) hint h1 h2 h3
  have e1 : errPrim K hf s₁ w (max s₁ (min t w)) = errPrim K hf s₁ w t := by
    unfold errPrim
    rw [min_eq_left (max_le hsw (min_le_right _ _)), max_eq_right h1]
  have e2 : errPrim K hf s₁ w (max s₁ (min t' w)) = errPrim K hf s₁ w t' := by
    unfold errPrim
    rw [min_eq_left h3, max_eq_right (h1.trans h2)]
  rw [e1, e2] at key
  have : 0 ≤ K * ∫ s in max s₁ (min t w)..max s₁ (min t' w), hf s ^ 2 :=
    mul_nonneg hK (intervalIntegral.integral_nonneg h2 fun s _ => sq_nonneg _)
  linarith

/-- **One normalized test across the pieces of a window `[s₁, w]`.** -/
theorem chain_window {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {s₁ w : ℝ≥0} (hw : s₁ < w)
    (T : Finset ℝ≥0) {Y Ypre : ℝ≥0 → Ω → ℝ} {ξ : ℝ → ℝ}
    (hξ0 : ∀ u : ℝ≥0, s₁ ≤ u → u ≤ w → 0 < ξ u)
    (hξ : ∀ u u' : ℝ≥0, s₁ ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') {hf : ℝ → ℝ}
    (hint : IntervalIntegrable (fun s => hf s ^ 2) volume s₁ w) {cf K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    {τ : Ω → ℝ} {A : Set Ω} {ε : ℝ≥0∞}
    (hpiece : ∀ a b : ℝ≥0, s₁ ≤ a → a < b → b ≤ w → (∀ u ∈ T, ¬ (a < u ∧ u < b)) →
      P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ τ ω ∧
        ξ a / ξ t * Y a ω + cf * (1 - ξ a / ξ t) + K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x <
          (if t = b ∧ b ∈ T then Ypre b ω else Y t ω)}) ≤ ε * P A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₁ ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ τ ω ∧
      ξ s₁ / ξ t * Y s₁ ω + cf * (1 - ξ s₁ / ξ t) + (K * (∫ s in (s₁ : ℝ)..t, hf s ^ 2) +
        2 * x * ((T.filter fun u => s₁ < u ∧ u ≤ w).card + 1) +
        ∑ u ∈ (T.filter fun u => s₁ < u ∧ u ≤ w) with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      (((T.filter fun u => s₁ < u ∧ u ≤ w).card + 1 : ℕ) : ℝ≥0∞) * ε * P A := by
  classical
  set Tw := T.filter fun u => s₁ < u ∧ u ≤ w with hTw
  have hTw' : ∀ u ∈ Tw, s₁ < u ∧ u ≤ w := fun u hu => (mem_filter.1 hu).2
  have hw' : (s₁ : ℝ) ≤ w := NNReal.coe_le_coe.2 hw.le
  let F := errPrim K hf s₁ w
  let Ypc : ℝ≥0 → Ω → ℝ := fun u ω => if u ∈ Tw then Ypre u ω else Y u ω
  have hYpc : ∀ u ω, u ∉ Tw → Ypc u ω = Y u ω := fun u ω hu => by simp only [Ypc, hu, ↓reduceIte]
  have hmain := chain_prob (P := P) hw hTw' (Y := Y) (Ypc := Ypc) hYpc hξ0 hξ (errPrim_mono hK hw' hint) (cf := cf) hx
    (τ := τ) (A := A) (ε := ε) (fun a b ha hab hb hT => by
      refine le_trans (measure_mono ?_) (hpiece a b ha hab hb fun u hu h => hT u (mem_filter.2 ⟨hu, ?_, ?_⟩) h)
      · rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
        refine ⟨hωA, t, h1, h2, h3, ?_⟩
        have ha' : (s₁ : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
        have hat : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 h1.le
        have htw : (t : ℝ) ≤ w := NNReal.coe_le_coe.2 (h2.trans hb)
        rw [errPrim_sub hint ha' hat htw] at hbad
        convert hbad using 1
        simp only [Ypc]
        by_cases htb : t = b
        · subst htb
          by_cases hbT : t ∈ T
          · have : t ∈ Tw := mem_filter.2 ⟨hbT, lt_of_le_of_lt ha h1, hb⟩
            simp [hbT, this]
          · have : t ∉ Tw := fun h => hbT (mem_filter.1 h).1
            simp [hbT, this]
        · have : t ∉ Tw := fun h => hT t h ⟨h1, lt_of_le_of_ne h2 htb⟩
          simp [htb, this]
      · exact lt_of_le_of_lt ha h.1
      · exact h.2.le.trans hb)
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
  refine ⟨hωA, t, h1, h2, h3, ?_⟩
  have e1 : F t - F s₁ = K * ∫ s in (s₁ : ℝ)..t, hf s ^ 2 :=
    errPrim_sub hint le_rfl (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2)
  have e2 : ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypc u ω| = ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypre u ω| :=
    sum_congr rfl fun u hu => by simp only [Ypc, (mem_filter.1 hu).1, ↓reduceIte]
  rw [e1, e2]
  exact hbad

end QD.Persist
