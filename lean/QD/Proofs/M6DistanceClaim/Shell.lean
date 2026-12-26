module

public import QD.Defs.M6.Profiles
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `M6DistanceClaim`: shell summation of a displaced profile

`∑_y |x - y|_∞^k f_h(x, y) ≤ 54 L^{k+2}` with `L = C_pr q h ≥ 1` and `q ≥ k + 3` (§10.4, "shell summation").
-/

public section

open Finset

namespace QD.M6DistanceClaim

/-- `∑_{j<N} (L + j)^{-2} ≤ (L - 1/2)⁻¹ - (L + N - 1/2)⁻¹` for `L ≥ 1`. -/
lemma sum_inv_sq_le {L : ℝ} (hL : 1 ≤ L) (N : ℕ) :
    ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ (L - 1 / 2)⁻¹ - (L + N - 1 / 2)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h1 : 0 < L + N - 1 / 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
    have h2 : (((L + N) ^ 2)⁻¹ : ℝ) ≤ (L + N - 1 / 2)⁻¹ - (L + (N + 1 : ℕ) - 1 / 2)⁻¹ := by
      push_cast
      rw [inv_sub_inv h1.ne' (by linarith), show L + (N + 1 : ℝ) - 1 / 2 - (L + N - 1 / 2) = 1 by ring, one_div]
      exact inv_anti₀ (mul_pos h1 (by linarith)) (by nlinarith)
    linarith

/-- The displaced profile sum over the shells. -/
lemma sum_displaced_profile {Cpr q h : ℝ} (k : ℕ) (hL : 1 ≤ Cpr * q * h) (hq : (k : ℝ) + 3 ≤ q)
    (T : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) :
    ∑ y ∈ T, (supDist x y : ℝ) ^ k * M6.sqProfile Cpr q h x y ≤ 54 * (Cpr * q * h) ^ (k + 2) := by
  set L := Cpr * q * h with hLdef
  have hL0 : 0 < L := by linarith
  set F : ℕ → ℝ := fun j => (j : ℝ) ^ k * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (pow_nonneg j.cast_nonneg _) (mul_nonneg
    (inv_nonneg.2 (by positivity)) (Real.rpow_nonneg (by positivity) _))
  have e : ∑ y ∈ T, (supDist x y : ℝ) ^ k * M6.sqProfile Cpr q h x y = ∑ y ∈ T, F (supDist y x) :=
    sum_congr rfl fun y _ => by rw [hF, M6.sqProfile, QD.Lib.SupDist.supDist_comm y x, hLdef]
  rw [e]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le T x F hF0
  refine hN.trans ?_
  have hterm : ∀ j : ℕ, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤ 27 * L ^ (k + 3) * ((L + j) ^ 2)⁻¹ := by
    intro j
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have hu : 1 ≤ 1 + (j : ℝ) / L := by have := div_nonneg hj hL0.le; linarith
    have hpow : (1 + (j : ℝ) / L) ^ (-q) ≤ ((1 + (j : ℝ) / L) ^ (k + 3))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hu (by push_cast; linarith)
    have hLj : 1 + (j : ℝ) / L = (L + j) / L := by field_simp
    have hjk : (j : ℝ) ^ k ≤ (1 + j) ^ k := pow_le_pow_left₀ hj (by linarith) k
    calc 27 * (1 + (j : ℝ)) ^ 2 * F j
        ≤ 27 * (1 + (j : ℝ)) ^ 2 * ((1 + j) ^ k * ((1 + (j : ℝ))⁻¹ * ((1 + (j : ℝ) / L) ^ (k + 3))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hjk (mul_le_mul_of_nonneg_left hpow
            (inv_nonneg.2 (by positivity))) (mul_nonneg (inv_nonneg.2 (by positivity))
            (Real.rpow_nonneg (by positivity) _)) (by positivity)) (by positivity)
      _ = 27 * (1 + (j : ℝ)) ^ (k + 1) * L ^ (k + 3) * (((L + j)) ^ (k + 3))⁻¹ := by
          rw [hLj, div_pow, inv_div]
          field_simp
          ring
      _ ≤ 27 * (L + j) ^ (k + 1) * L ^ (k + 3) * (((L + j)) ^ (k + 3))⁻¹ := by
          gcongr
      _ = 27 * L ^ (k + 3) * ((L + j) ^ 2)⁻¹ := by
          have : (0 : ℝ) < L + j := by linarith
          field_simp
          ring
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← mul_sum]
  have hs := sum_inv_sq_le (by linarith : (1 : ℝ) ≤ L) N
  have h1 : (L - 1 / 2)⁻¹ ≤ 2 / L := by
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]; linarith
  have h2 : 0 ≤ (L + N - 1 / 2)⁻¹ := inv_nonneg.2 (by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith)
  calc 27 * L ^ (k + 3) * ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ 27 * L ^ (k + 3) * (2 / L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 54 * L ^ (k + 2) := by field_simp; ring

end QD.M6DistanceClaim
