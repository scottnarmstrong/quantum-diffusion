module

public import QD.Proofs.Tails.Prob
public import QD.Defs.Model.Lattice

/-!
# Proposition 20.1: pieces of the assembly

The choice of a calculus at each sample (a failing one if there is one), the choice of the exponents of Step 1, and the
probability of the complement of the event of Step 2.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Tails

/-- **A failing calculus at each sample.** To bound the probability that some calculus fails, it suffices to bound, for every
selection of a calculus at each sample where one exists, the probability that the selected one fails or none exists. -/
lemma select_reduce {Ω X : Type*} [MeasurableSpace Ω] [Nonempty X] (P : Measure Ω) (cal good : Ω → X → Prop)
    (bound : ℝ≥0∞)
    (h : ∀ Φf : Ω → X, (∀ w, (∃ y, cal w y) → cal w (Φf w)) →
      ∃ B : Set Ω, P B ≤ bound ∧ ∀ w ∉ B, (∃ y, cal w y) ∧ good w (Φf w)) :
    P {w | ¬ ((∃ y, cal w y) ∧ ∀ y, cal w y → good w y)} ≤ bound := by
  classical
  let Φf : Ω → X := fun w =>
    if h₁ : ∃ y, cal w y ∧ ¬ good w y then h₁.choose else if h₂ : ∃ y, cal w y then h₂.choose
      else Classical.arbitrary X
  have hsel : ∀ w, (∃ y, cal w y) → cal w (Φf w) := by
    intro w h₂
    by_cases h₁ : ∃ y, cal w y ∧ ¬ good w y
    · have e : Φf w = h₁.choose := dite_eq_left h₁
      rw [e]
      exact h₁.choose_spec.1
    · have e : Φf w = h₂.choose := by
        change dite _ _ _ = _
        rw [dite_eq_right h₁]
        exact dite_eq_left h₂
      rw [e]
      exact h₂.choose_spec
  have hfail : ∀ w, (∃ y, cal w y ∧ ¬ good w y) → ¬ good w (Φf w) := by
    intro w h₁
    have e : Φf w = h₁.choose := dite_eq_left h₁
    rw [e]
    exact h₁.choose_spec.2
  obtain ⟨B, hPB, hB⟩ := h Φf hsel
  refine (measure_mono fun w hw => ?_).trans hPB
  by_contra hwB
  obtain ⟨hex, hgood⟩ := hB w hwB
  exact hw ⟨hex, fun y hy => by_contra fun hy' => hfail w ⟨y, hy, hy'⟩ hgood⟩

/-- **The exponents of Step 1**: a mesh exponent `b` and an order `k` of (Lemma 20.4) with the constraints of
`step_one`. -/
lemma exists_params (ε m N D : ℝ) (hε : 0 < ε) (hm : 0 ≤ m) :
    ∃ b k : ℕ, 1 ≤ b ∧ m + 1 ≤ 2 * b ∧ N + 7 ≤ 4 * b ∧ 1 ≤ (2 * k : ℝ) - m - 1 - 3 * b ∧
      6 * b + N + 4 + D ≤ ε * ((2 * k : ℝ) - m - 1 - 3 * b) := by
  set b : ℕ := ⌈max (m + 1) (N + 7)⌉₊ + 1 with hb
  have hb' : max (m + 1) (N + 7) + 1 ≤ (b : ℝ) := by
    rw [hb]
    push_cast
    linarith [Nat.le_ceil (max (m + 1) (N + 7))]
  have h1 := le_max_left (m + 1) (N + 7)
  have h2 := le_max_right (m + 1) (N + 7)
  set X : ℝ := max 1 ((6 * b + N + 4 + D) / ε) with hX
  set k : ℕ := ⌈m + 1 + 3 * b + X⌉₊ with hk
  have hk' : m + 1 + 3 * b + X ≤ (k : ℝ) := Nat.le_ceil _
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXe : 6 * b + N + 4 + D ≤ ε * X := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 ((6 * b + N + 4 + D) / ε)) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hκ : X ≤ (2 * k : ℝ) - m - 1 - 3 * b := by linarith
  refine ⟨b, k, ?_, by linarith, by linarith, by linarith, ?_⟩
  · rw [hb]
    exact Nat.le_add_left 1 _
  · exact hXe.trans (mul_le_mul_of_nonneg_left hκ hε.le)

/-- **The probability of the complement of the event of Step 2**, with the moment order `m₁`. -/
lemma step_two_numeric {r C₀ C νt m₁ D : ℝ} (hr : 1 ≤ r) (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hm₁ : D + 3 ≤ νt / 100 * m₁) :
    ((siteBox (C₀ * r)).card : ℝ) * (C / (r ^ (νt / 100)) ^ m₁) ≤ (2 * C₀ + 3) ^ 3 * C * r ^ (-D) := by
  have hr0 : 0 < r := by linarith
  have hS : ((siteBox (C₀ * r)).card : ℝ) ≤ (2 * C₀ + 3) ^ 3 * r ^ (3 : ℝ) := by
    refine (card_siteBox_le (by positivity)).trans ?_
    rw [show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3
  rw [← Real.rpow_mul hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
  have hp : r ^ (3 : ℝ) * r ^ (-(νt / 100 * m₁)) ≤ r ^ (-D) := by
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc ((siteBox (C₀ * r)).card : ℝ) * (C * r ^ (-(νt / 100 * m₁)))
      ≤ (2 * C₀ + 3) ^ 3 * r ^ (3 : ℝ) * (C * r ^ (-(νt / 100 * m₁))) := by gcongr
    _ = (2 * C₀ + 3) ^ 3 * C * (r ^ (3 : ℝ) * r ^ (-(νt / 100 * m₁))) := by ring
    _ ≤ (2 * C₀ + 3) ^ 3 * C * r ^ (-D) := by gcongr

/-- A basis vector is supported at its site. -/
lemma basisVec_support {M : ℕ} (x₀ : Site) (o : Fin M) :
    ∀ a, (basisVec x₀ o : Hil M) a ≠ 0 → a.1 = x₀ := by
  intro a ha
  by_contra hne
  apply ha
  rw [basisVec, lp.single_apply_ne]
  intro e
  exact hne (by rw [e])

end QD.Tails
