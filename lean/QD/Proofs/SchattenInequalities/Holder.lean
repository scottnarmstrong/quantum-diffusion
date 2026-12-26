module

public import QD.Proofs.SchattenInequalities.Ideal
public import QD.Proofs.SchattenInequalities.Tensor
public import Mathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality for products and for the trace

* `schattenNorm_mul_le_two_mul`: `‖AB‖_r ≤ 2^{1/r} ‖A‖_p ‖B‖_q` for `p, q ≥ 1`, `1/r = 1/p + 1/q`, from Weyl's inequality
  `s_{2i}(AB), s_{2i+1}(AB) ≤ s_i(A) s_i(B)` and Hölder's inequality for sequences with the conjugate exponents `p/r`, `q/r`;
* `schattenNorm_mul_le`: the same without the factor `2^{1/r}`, by applying the first to tensor powers;
* `norm_trace_mul_le`: `|Tr(AB)| ≤ ‖AB‖_1 ≤ ‖A‖_p ‖B‖_q` for conjugate `p, q`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k = ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The exponents `p/r`, `q/r` are Hölder conjugate when `1/r = 1/p + 1/q`. -/
theorem holderConjugate_div {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r) (h : 1 / r = 1 / p + 1 / q) :
    (p / r).HolderConjugate (q / r) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [Real.holderConjugate_iff]
  constructor
  · rw [one_lt_div hr]
    have h1 : 1 / p < 1 / r := by rw [h]; linarith [one_div_pos.mpr hq0]
    exact (one_div_lt_one_div hp0 hr).1 h1
  · rw [inv_div, inv_div]
    have h' : r * (1 / p + 1 / q) = 1 := by rw [← h]; field_simp
    rw [← h']
    ring

/-- **Hölder for products, with a constant**: `‖AB‖_r ≤ 2^{1/r} ‖A‖_p ‖B‖_q`. -/
theorem schattenNorm_mul_le_two_mul {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r) (h : 1 / r = 1 / p + 1 / q)
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    schattenNorm r (A * B) ≤ (2 : ℝ) ^ (1 / r) * (schattenNorm p A * schattenNorm q B) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  set N := Fintype.card m + Fintype.card n
  have hmN : Fintype.card m ≤ N := Nat.le_add_right _ _
  have hnN : Fintype.card n ≤ N := Nat.le_add_left _ _
  have hab := mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B)
  refine (Real.rpow_le_rpow_iff (schattenNorm_nonneg r _) (mul_nonneg (by positivity) hab) hr).1 ?_
  rw [Real.mul_rpow (by positivity) hab, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hr.ne', Real.rpow_one,
    schattenNorm_rpow_eq_sum_sv hr _ (hnN.trans (Nat.le_mul_of_pos_left N two_pos)), sum_range_two_mul]
  have hstep : ∀ i ∈ Finset.range N, sv (A * B) (2 * i) ^ r + sv (A * B) (2 * i + 1) ^ r ≤
      2 * (sv A i ^ r * sv B i ^ r) := by
    intro i _
    have h1 : sv (A * B) (2 * i) ≤ sv A i * sv B i := by
      rw [two_mul]
      exact sv_mul_add_le A B i i
    have h2 : sv (A * B) (2 * i + 1) ≤ sv A i * sv B i := (sv_antitone _ (Nat.le_succ _)).trans h1
    rw [← Real.mul_rpow (sv_nonneg A i) (sv_nonneg B i)]
    have := Real.rpow_le_rpow (sv_nonneg _ _) h1 hr.le
    have := Real.rpow_le_rpow (sv_nonneg _ _) h2 hr.le
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) (holderConjugate_div hp hq hr h)
    (f := fun i => sv A i ^ r) (g := fun i => sv B i ^ r) (fun i _ => Real.rpow_nonneg (sv_nonneg A i) r)
    (fun i _ => Real.rpow_nonneg (sv_nonneg B i) r)
  refine hH.trans (le_of_eq ?_)
  have hpow : ∀ (x : ℝ) (s : ℝ), 0 ≤ x → 0 < s → (x ^ r) ^ (s / r) = x ^ s := by
    intro x s hx _
    rw [← Real.rpow_mul hx, mul_div_cancel₀ s hr.ne']
  simp only [hpow _ p (sv_nonneg A _) hp0, hpow _ q (sv_nonneg B _) hq0]
  rw [← schattenNorm_rpow_eq_sum_sv hp0 A hmN, ← schattenNorm_rpow_eq_sum_sv hq0 B hnN,
    Real.mul_rpow (schattenNorm_nonneg p A) (schattenNorm_nonneg q B), ← Real.rpow_mul (schattenNorm_nonneg p A),
    ← Real.rpow_mul (schattenNorm_nonneg q B)]
  congr 2
  · field_simp
  · field_simp

/-- **Hölder for products**: `‖AB‖_r ≤ ‖A‖_p ‖B‖_q` for `p, q ≥ 1`, `r > 0`, `1/r = 1/p + 1/q`. -/
theorem schattenNorm_mul_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r) (h : 1 / r = 1 / p + 1 / q)
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B := by
  refine le_of_forall_pow_le_mul_pow (C := (2 : ℝ) ^ (1 / r)) (mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B)) fun k => ?_
  have hk := schattenNorm_mul_le_two_mul hp hq hr h (tensorPow A k) (tensorPow B k)
  rwa [← tensorPow_mul, schattenNorm_tensorPow, schattenNorm_tensorPow, schattenNorm_tensorPow, ← mul_pow] at hk

/-- **Trace Hölder**: `|Tr(AB)| ≤ ‖A‖_p ‖B‖_q` for `p, q ≥ 1` with `1/p + 1/q = 1`. -/
theorem norm_trace_mul_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : 1 / p + 1 / q = 1) (A : Matrix m n ℂ)
    (B : Matrix n m ℂ) : ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B :=
  (norm_trace_le_schattenNorm_one (A * B)).trans (schattenNorm_mul_le hp hq one_pos (by rw [h, div_one]) A B)

/-- **Trace Hölder, endpoint**: `|Tr(AB)| ≤ ‖A‖_1 ‖B‖`. -/
theorem norm_trace_mul_le_one (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ schattenNorm 1 A * ‖B‖ :=
  (norm_trace_le_schattenNorm_one (A * B)).trans (schattenNorm_mul_le_right one_pos A B)

end QD.SchattenInequalities
