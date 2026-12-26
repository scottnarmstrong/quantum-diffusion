module

public import QD.Proofs.DelmotteOscillation.Energy
public import QD.Lib.Nash

/-!
# Balls and the Faber–Krahn inequality on `ℤ³`

* `ball x n`: the `ℓ^∞` ball `{z : |x - z|_∞ ≤ n}` as a box.
* `faber_krahn`: a function supported in a set of `N` sites satisfies `‖g‖₂⁶ ≤ 2²¹ N² G(g)³`, from the Nash inequality of
  `QD.Lib.Nash` with the side `m ≈ (4N)^{1/3}`.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash

namespace QD.DelmotteOscillation

/-- The `ℓ^∞` ball of radius `n` about `x`. -/
def ball (x : Site) (n : ℕ) : Finset Site :=
  box (fun i => x i - n) (fun i => x i + n)

lemma mem_ball_iff {x z : Site} {n : ℕ} : z ∈ ball x n ↔ supDist x z ≤ n :=
  mem_ball x z n

/-- **Faber–Krahn.** -/
lemma faber_krahn {g : Site → ℝ} (hg : g.HasFiniteSupport) (U : Finset Site) (hU : ∀ z, g z ≠ 0 → z ∈ U) :
    (∑ᶠ z, g z ^ 2) ^ 3 ≤ 2 ^ 21 * (U.card : ℝ) ^ 2 * grad g ^ 3 := by
  classical
  have hS : ∑ᶠ z, g z ^ 2 = ∑ z ∈ U, g z ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun z hz => hU z (by simpa using hz)
  have hA : ∑ᶠ z, |g z| = ∑ z ∈ U, |g z| :=
    finsum_eq_sum_of_support_subset _ fun z hz => hU z (by simpa using hz)
  have hG0 : 0 ≤ grad g := finsum_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS0 : 0 ≤ ∑ᶠ z, g z ^ 2 := finsum_nonneg fun z => sq_nonneg _
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · have : ∑ᶠ z, g z ^ 2 = 0 := by rw [hS, Finset.card_eq_zero.1 h0, Finset.sum_empty]
    rw [this, h0]
    simp
  set N := U.card with hNdef
  have hex : ∃ m : ℕ, 4 * N ≤ m ^ 3 := ⟨4 * N, Nat.le_self_pow (by norm_num) _⟩
  set m := Nat.find hex with hmdef
  have hm : 4 * N ≤ m ^ 3 := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm
      simp at hm
      omega
    · exact h
  have hm2 : m ^ 3 ≤ 32 * N := by
    have hmin : ¬ 4 * N ≤ (m - 1) ^ 3 := Nat.find_min hex (by omega)
    push Not at hmin
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      rw [this]
      omega
    · have : m ≤ 2 * (m - 1) := by omega
      calc m ^ 3 ≤ (2 * (m - 1)) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * (m - 1) ^ 3 := by ring
        _ ≤ 32 * N := by linarith
  have hmR3 : (4 * N : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hm
  have hmR3' : (m : ℝ) ^ 3 ≤ 32 * N := by exact_mod_cast hm2
  have hnash := nash hg hm1
  have hCS : (∑ᶠ z, |g z|) ^ 2 ≤ N * ∑ᶠ z, g z ^ 2 := by
    rw [hA, hS]
    have := sq_sum_le_card_mul_sum_sq (s := U) (f := fun z => |g z|)
    simpa [sq_abs] using this
  have hpos3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have h2 : 2 / (m : ℝ) ^ 3 * (∑ᶠ z, |g z|) ^ 2 ≤ (∑ᶠ z, g z ^ 2) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos3 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right hmR3 hS0]
  have h3 : ∑ᶠ z, g z ^ 2 ≤ 12 * (m : ℝ) ^ 2 * grad g := by linarith
  have h4 := pow_le_pow_left₀ hS0 h3 3
  have h5 : ((m : ℝ) ^ 3) ^ 2 ≤ (32 * N) ^ 2 := pow_le_pow_left₀ hpos3.le hmR3' 2
  have h6 := mul_nonneg (sq_nonneg (N : ℝ)) (pow_nonneg hG0 3)
  calc (∑ᶠ z, g z ^ 2) ^ 3 ≤ (12 * (m : ℝ) ^ 2 * grad g) ^ 3 := h4
    _ = 1728 * ((m : ℝ) ^ 3) ^ 2 * grad g ^ 3 := by ring
    _ ≤ 1728 * (32 * N) ^ 2 * grad g ^ 3 := by gcongr
    _ ≤ 2 ^ 21 * (N : ℝ) ^ 2 * grad g ^ 3 := by nlinarith

end QD.DelmotteOscillation
