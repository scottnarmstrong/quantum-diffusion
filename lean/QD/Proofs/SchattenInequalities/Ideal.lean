module

public import QD.Proofs.SchattenInequalities.Weyl
public import QD.Lib.SchattenOne

/-!
# The ideal property, `‖Z‖ ≤ ‖Z‖_p`, and `|Tr X| ≤ ‖X‖_1`

Consequences of the singular value bounds of `Weyl` for the Schatten norms, every exponent `p > 0`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm QD.Lib.SchattenOne

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Ideal property, left**: `‖AZ‖_p ≤ ‖A‖ ‖Z‖_p`. -/
theorem schattenNorm_mul_le_left {p : ℝ} (hp : 0 < p) (A : Matrix l m ℂ) (Z : Matrix m n ℂ) :
    schattenNorm p (A * Z) ≤ ‖A‖ * schattenNorm p Z := by
  refine (Real.rpow_le_rpow_iff (schattenNorm_nonneg p _)
    (mul_nonneg (norm_nonneg A) (schattenNorm_nonneg p Z)) hp).1 ?_
  rw [Real.mul_rpow (norm_nonneg A) (schattenNorm_nonneg p Z), schattenNorm_rpow_eq_sum_sv hp _ le_rfl,
    schattenNorm_rpow_eq_sum_sv hp Z le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Real.mul_rpow (norm_nonneg A) (sv_nonneg Z k)]
  exact Real.rpow_le_rpow (sv_nonneg _ k) (sv_mul_le_left A Z k) hp.le

/-- **Ideal property, right**: `‖ZB‖_p ≤ ‖Z‖_p ‖B‖`. -/
theorem schattenNorm_mul_le_right {p : ℝ} (hp : 0 < p) (Z : Matrix l m ℂ) (B : Matrix m n ℂ) :
    schattenNorm p (Z * B) ≤ schattenNorm p Z * ‖B‖ := by
  refine (Real.rpow_le_rpow_iff (schattenNorm_nonneg p _)
    (mul_nonneg (schattenNorm_nonneg p Z) (norm_nonneg B)) hp).1 ?_
  rw [Real.mul_rpow (schattenNorm_nonneg p Z) (norm_nonneg B),
    schattenNorm_rpow_eq_sum_sv hp _ (Nat.le_add_left (Fintype.card n) (Fintype.card m)),
    schattenNorm_rpow_eq_sum_sv hp Z (Nat.le_add_right (Fintype.card m) (Fintype.card n)), Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Real.mul_rpow (sv_nonneg Z k) (norm_nonneg B)]
  exact Real.rpow_le_rpow (sv_nonneg _ k) (sv_mul_le_right Z B k) hp.le

omit [DecidableEq m] in
/-- `‖Z‖ ≤ ‖Z‖_p` for `p > 0`. -/
theorem norm_le_schattenNorm {p : ℝ} (hp : 0 < p) (Z : Matrix m n ℂ) : ‖Z‖ ≤ schattenNorm p Z := by
  refine (norm_le_sv_zero Z).trans ?_
  rw [schattenNorm_eq_sum_sv hp Z (Nat.le_succ (Fintype.card n))]
  have h1 : sv Z 0 = (sv Z 0 ^ p) ^ (1 / p) := by
    rw [← Real.rpow_mul (sv_nonneg Z 0), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (Real.rpow_nonneg (sv_nonneg Z 0) p) ?_ (by positivity)
  exact Finset.single_le_sum (f := fun k => sv Z k ^ p) (fun k _ => Real.rpow_nonneg (sv_nonneg Z k) p)
    (Finset.mem_range.mpr (Nat.succ_pos _))

omit [DecidableEq m] in
/-- `|Tr X| ≤ ‖X‖_1`. -/
theorem norm_trace_le_schattenNorm_one (X : Matrix n n ℂ) : ‖X.trace‖ ≤ schattenNorm 1 X := by
  rw [schattenNorm_one_eq]
  exact norm_trace_le_sum_sqrt_gram X

end QD.SchattenInequalities
