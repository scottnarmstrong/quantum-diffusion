module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Lemma 14.20: chains of the triangle inequality

The chains used to pass the repeated and conjugate errors from the cube at `z₀ = E + iJ^{-10}` and from the corrected
branches of the subcubes to the positive branch at `E`.
-/

@[expose] public section

namespace QD.M9Full

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Four links, the middle two with the weight `τ`. -/
lemma chain4 {X' X Xt K K₀ : V} {τ a b c d : ℝ} (hτ : 0 < τ) (h1 : ‖X' - X‖ ≤ a) (h2 : τ * ‖X - Xt‖ ≤ b)
    (h3 : τ * ‖Xt - K‖ ≤ c) (h4 : ‖K₀ - K‖ ≤ d) : ‖X' - K₀‖ ≤ a + (b + c) / τ + d := by
  have e : X' - K₀ = (X' - X) + ((X - Xt) + (Xt - K)) - (K₀ - K) := by abel
  have h23 : ‖X - Xt‖ + ‖Xt - K‖ ≤ (b + c) / τ := by
    rw [le_div_iff₀ hτ]; linarith
  rw [e]
  calc ‖(X' - X) + ((X - Xt) + (Xt - K)) - (K₀ - K)‖
      ≤ ‖X' - X‖ + (‖X - Xt‖ + ‖Xt - K‖) + ‖K₀ - K‖ := by
        have h5 := norm_sub_le ((X' - X) + ((X - Xt) + (Xt - K))) (K₀ - K)
        have h6 := norm_add_le (X' - X) ((X - Xt) + (Xt - K))
        have h7 := norm_add_le (X - Xt) (Xt - K)
        linarith
    _ ≤ a + (b + c) / τ + d := by linarith

/-- Three links with the weight `τ`. -/
lemma chain3 {X X₁ K₁ K : V} {τ a b d : ℝ} (hτ : 0 ≤ τ) (h1 : ‖X - X₁‖ ≤ a) (h2 : ‖X₁ - K₁‖ ≤ b)
    (h3 : ‖K₁ - K‖ ≤ d) : τ * ‖X - K‖ ≤ τ * (a + b + d) := by
  have e : X - K = (X - X₁) + (X₁ - K₁) + (K₁ - K) := by abel
  refine mul_le_mul_of_nonneg_left ?_ hτ
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- A sum of three nonnegative terms bounds each of the last two. -/
lemma parts_of_sum {a b c η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ η) : b ≤ η ∧ c ≤ η :=
  ⟨by linarith, by linarith⟩

end QD.M9Full
