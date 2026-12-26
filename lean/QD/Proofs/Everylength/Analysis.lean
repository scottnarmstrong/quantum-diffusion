module

public import QD.Defs.M6.Profiles
public import QD.Lib.Schur
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import QD.Lib.HeightLength

/-!
# Profiles of Proposition 12.4: monotonicity in the length and Schur's test on `p_h²`

Paper: proof of Proposition 12.4 ("by Schur's test on the entry estimate ... the row and column sums of `p_h²` are bounded
by `C h²`, by sums over shells").
-/

public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)}

lemma profile_nonneg' {Cpr q h : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hh : 0 ≤ h) (x y : Fin 3 → ℤ) :
    0 ≤ profile Cpr q h x y := by
  unfold profile
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

/-- The profile increases with the length. -/
lemma profile_mono_length {Cpr q h h' : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (hhh : h ≤ h') (x y : Fin 3 → ℤ) :
    profile Cpr q h x y ≤ profile Cpr q h' x y := by
  unfold profile
  have h' : 0 < h' := hh.trans_le hhh
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  gcongr

/-- `∑_{j < N} (L + j)^{-2} ≤ 2/L - 2/(L + N)`. -/
lemma sum_inv_sq_shift_le {L : ℝ} (hL : 1 ≤ L) (N : ℕ) :
    ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ 2 / L - 2 / (L + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : (0 : ℝ) < L + N := by positivity
    have h2 : (0 : ℝ) < L + N + 1 := by positivity
    have key : ((L + N) ^ 2)⁻¹ ≤ 2 / (L + N) - 2 / (L + N + 1) := by
      have e : 2 / (L + N) - 2 / (L + N + 1) = 2 / ((L + N) * (L + N + 1)) := by
        field_simp
        ring
      rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ L + N := le_add_of_le_of_nonneg hL (Nat.cast_nonneg _)
      nlinarith
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith

/-- One shell of the sum of `p_h²`. -/
lemma shell_term_le {L q : ℝ} (hL : 1 ≤ L) (hq : 3 ≤ q) (j : ℕ) :
    27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)) ≤ 27 * L ^ 3 * ((L + j) ^ 2)⁻¹ := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + (j : ℝ) / L := le_add_of_nonneg_right (div_nonneg hj hL0.le)
  have h2 : (1 + (j : ℝ) / L) ^ (-q) ≤ ((1 + (j : ℝ) / L) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
  have h3 : 27 * (1 + (j : ℝ)) ^ 2 * ((1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q))
      = 27 * ((1 + j) * (1 + (j : ℝ) / L) ^ (-q)) := by
    field_simp
  have h4 : 1 + (j : ℝ) ≤ L + j := by linarith
  have e : L + (j : ℝ) = L * (1 + j / L) := by field_simp
  rw [h3]
  calc 27 * ((1 + j) * (1 + (j : ℝ) / L) ^ (-q)) ≤ 27 * ((L + j) * ((1 + (j : ℝ) / L) ^ 3)⁻¹) := by
        gcongr
    _ = 27 * L ^ 3 * ((L + j) ^ 2)⁻¹ := by
        rw [e]
        field_simp

/-- The row sums of `p_h²` are at most `54 (C_pr q h)²`. -/
lemma sum_sqProfile_le {Cpr q h : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 3 ≤ q) (x : Fin 3 → ℤ) :
    ∑ y : Λ, M6.sqProfile Cpr q h x y.1 ≤ 54 * (Cpr * q * h) ^ 2 := by
  set L := Cpr * q * h with hLdef
  have hL0 : 0 < L := one_pos.trans_le hL
  let F : ℕ → ℝ := fun j => (1 + (j : ℝ))⁻¹ * (1 + (j : ℝ) / L) ^ (-q)
  have hF : ∀ j, 0 ≤ F j := fun j =>
    mul_nonneg (inv_nonneg.2 (by positivity)) (Real.rpow_nonneg (by positivity) _)
  have e : ∑ y : Λ, M6.sqProfile Cpr q h x y.1 = ∑ w ∈ Λ, F (supDist w x) := by
    rw [← sum_coe_sort Λ fun w => F (supDist w x)]
    refine sum_congr rfl fun y _ => ?_
    rw [M6.sqProfile, Lib.SupDist.supDist_comm x y.1, ← hLdef]
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le Λ x F hF
  rw [e]
  refine hN.trans ((sum_le_sum fun j _ => shell_term_le hL hq j).trans ?_)
  rw [← mul_sum]
  have h1 : ∑ j ∈ range N, ((L + j) ^ 2)⁻¹ ≤ 2 / L :=
    (sum_inv_sq_shift_le hL N).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  ring

/-- Schur's test for entries bounded by `A p_h²`. -/
lemma matOpNorm_le_of_sqProfile {Cpr q h A : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 3 ≤ q) (hA : 0 ≤ A)
    (Z : Matrix Λ Λ ℂ) (hZ : ∀ x y : Λ, ‖Z x y‖ ≤ A * M6.sqProfile Cpr q h x.1 y.1) :
    matOpNorm Z ≤ A * (54 * (Cpr * q * h) ^ 2) := by
  have hsym : ∀ x y : Fin 3 → ℤ, M6.sqProfile Cpr q h x y = M6.sqProfile Cpr q h y x := by
    intro x y
    rw [M6.sqProfile, M6.sqProfile, Lib.SupDist.supDist_comm]
  have hrow : ∀ x : Λ, ∑ y : Λ, A * M6.sqProfile Cpr q h x.1 y.1 ≤ A * (54 * (Cpr * q * h) ^ 2) := by
    intro x
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sqProfile_le hL hq x.1) hA
  refine QD.Lib.Schur.norm_le_of_row_col_sum Z (by positivity) (fun x => ?_) (fun y => ?_)
  · exact (sum_le_sum fun y _ => hZ x y).trans (hrow x)
  · refine (sum_le_sum fun x _ => (hZ x y).trans_eq ?_).trans (hrow y)
    rw [hsym]

/-- The equal-sign distance from the entry estimate (proof of Proposition 12.4). -/
lemma distSame_le_of_sqProfile {Cpr q τ η A : ℝ} (hτ : 0 < τ + η) (hL : 1 ≤ Cpr * q * heightLength τ η) (hq : 3 ≤ q)
    (hA : 0 ≤ A) (X K : Matrix Λ Λ ℂ)
    (h : ∀ x y : Λ, ‖(X - K) x y‖ ≤ A * M6.sqProfile Cpr q (heightLength τ η) x.1 y.1) :
    distSame τ η X K ≤ 54 * (Cpr * q) ^ 2 * A := by
  have h1 := matOpNorm_le_of_sqProfile hL hq hA (X - K) h
  unfold distSame
  refine (mul_le_mul_of_nonneg_left h1 hτ.le).trans_eq ?_
  have h2 : heightLength τ η ^ 2 = (τ + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq hτ
  rw [mul_pow, h2]
  have := hτ.ne'
  field_simp

end QD.Everylength
