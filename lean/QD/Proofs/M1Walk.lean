module

public import QD.Statements.M1.M1Walk
public import QD.Statements.P1.SPsdClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.Background.DelmotteHeatKernel
import QD.Proofs.M1Walk.Fold
import QD.Proofs.M1Walk.Poincare
import QD.Proofs.M1Walk.Sums
import QD.Lib.Shells
import QD.Lib.SupDist
import QD.Lib.Box
import QD.Lib.DirichletForms

/-!
# Lemma 5.5 

Step 1 is in `M1Walk/Poincare`, Step 2 (the folding) in `M1Walk/Fold`, and the sums of Step 3 in `M1Walk/Sums`. The scalar bounds
of `WalkScalarClaim` give the expansion of `K_s`; `SPsdClaim` and `MscEquationClaim` are not needed beyond it.
-/

public section

namespace QD.M1Walk

open Finset QD.Lib.Shells QD.Lib.SupDist QD.Lib.Box QD.Lib.DirichletForms QD.Lib.Folding
open scoped Matrix ComplexConjugate

section Stochastic

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
include hnn hrow

lemma stochastic_pow (k : ℕ) : (∀ x y, 0 ≤ (S ^ k) x y) ∧ ∀ x, ∑ y, (S ^ k) x y = 1 := by
  induction k with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ k ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (ih.1 x z) (hnn z y)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, hrow, mul_one]
      exact ih.2 x

lemma stochastic_pow_le_one (k : ℕ) (x y : n) : (S ^ k) x y ≤ 1 := by
  have h := stochastic_pow hnn hrow k
  rw [← h.2 x]
  exact single_le_sum (f := fun y => (S ^ k) x y) (fun z _ => h.1 x z) (mem_univ y)

/-- The entries of `(λ - sS)⁻¹` are bounded by the partial sums of the expansion. -/
lemma norm_resolvent_le {lam : ℂ} {s r B : ℝ} (hlam : 1 ≤ ‖lam‖) (hq : ‖(s : ℂ) / lam‖ ≤ r)
    (hr : r < 1) (hunit : IsUnit (lam • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)) (x y : n)
    (hB : ∀ N : ℕ, ∑ k ∈ range N, r ^ k * (S ^ k) x y ≤ B) :
    ‖(lam • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ x y‖ ≤ B := by
  set K := (lam • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ with hK
  set q : ℂ := (s : ℂ) / lam with hqdef
  set A : Matrix n n ℂ := q • cplx S with hA
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam
    linarith
  have hmul : (lam • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S) * K = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hfac : lam • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S = lam • (1 - A) := by
    rw [smul_sub, hA, smul_smul, hqdef, mul_div_cancel₀ _ hlam0]
  have hstep : K = lam⁻¹ • (1 : Matrix n n ℂ) + A * K := by
    rw [hfac, smul_mul_assoc, sub_mul, one_mul] at hmul
    rw [← hmul, inv_smul_smul₀ hlam0, sub_add_cancel]
  have hiter : ∀ N : ℕ, K = lam⁻¹ • (∑ j ∈ range N, A ^ j) + A ^ N * K := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have : A ^ N * K = lam⁻¹ • A ^ N + A ^ (N + 1) * K := by
        conv_lhs => rw [hstep]
        rw [mul_add, Matrix.mul_smul, mul_one, pow_succ, mul_assoc]
      rw [sum_range_succ, smul_add, add_assoc, ← this, ← ih]
  have hpow : ∀ (k : ℕ) (a b : n), (A ^ k) a b = q ^ k * (((S ^ k) a b : ℝ) : ℂ) := by
    intro k a b
    have h1 : cplx S = Complex.ofRealHom.mapMatrix S := rfl
    rw [hA, smul_pow, h1, ← map_pow]
    rfl
  have hS := stochastic_pow hnn hrow
  have hnorm : ∀ (k : ℕ) (a b : n), ‖(A ^ k) a b‖ = ‖q‖ ^ k * (S ^ k) a b := by
    intro k a b
    rw [hpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ((hS k).1 a b)]
  set M : ℝ := ∑ w, ‖K w y‖ with hM
  have hbound : ∀ N : ℕ, ‖K x y‖ ≤ B + ‖q‖ ^ N * M := by
    intro N
    conv_lhs => rw [hiter N]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_inv]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hlam)).trans ?_
      refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans (hB N))
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq k) ((hS k).1 x y)
    · rw [Matrix.mul_apply, hM, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      rw [norm_mul, hnorm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (stochastic_pow_le_one hnn hrow N x w)
  have htend : Filter.Tendsto (fun N : ℕ => B + ‖q‖ ^ N * M) Filter.atTop (nhds (B + 0 * M)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hq.trans_lt hr)).mul_const M).const_add B
  rw [zero_mul, add_zero] at htend
  exact ge_of_tendsto' htend hbound

end Stochastic

/-- The partial sums of `∑ r^k S^k_{xy}` under the heat bound, with `r = exp(-b/h²)`. -/
lemma partial_sum_le {a b C₀ CH K h : ℝ} {R n : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hCH : 0 < CH)
    (hhn : h ≤ C₀ * n) (hRn : R + 1 ≤ n)
    (hKs : ∀ N : ℕ, ∑ k ∈ Ico 1 N, (√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a / 2 * (R : ℝ) ^ 2 / k)) ≤ K / (1 + R))
    (u : ℕ → ℝ) (hu0 : u 0 ≤ if R = 0 then 1 else 0)
    (hu : ∀ k : ℕ, 1 ≤ k → u k ≤
      CH * ((1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ))) * Real.exp (-a * (R : ℝ) ^ 2 / k))
    (N : ℕ) :
    ∑ k ∈ range N, Real.exp (-(b / h ^ 2)) ^ k * u k ≤
      (1 + CH * (K + 2 * C₀ ^ 2 / b)) / (1 + R) * Real.exp (-(min a b) * R / h) := by
  set r : ℝ := Real.exp (-(b / h ^ 2)) with hr
  set c0 : ℝ := min a b with hc0
  have hc0a : c0 ≤ a := min_le_left _ _
  have hc0b : c0 ≤ b := min_le_right _ _
  set E : ℝ := Real.exp (-c0 * R / h) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h0 : r ^ 0 * u 0 ≤ E / (1 + R) := by
    rw [pow_zero, one_mul]
    refine hu0.trans ?_
    split_ifs with hR
    · simp [hE, hR]
    · positivity
  have hterm : ∀ k ∈ Ico 1 N, r ^ k * u k ≤ CH * E * ((√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a / 2 * (R : ℝ) ^ 2 / k))) +
      CH * E * (n : ℝ) ^ (-(3 : ℝ)) * Real.exp (-(b / (2 * h ^ 2) * k)) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    set X : ℝ := a * (R : ℝ) ^ 2 / k with hX
    set Y : ℝ := b / h ^ 2 * k with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hrk : r ^ k = Real.exp (-Y) := by
      rw [hr, ← Real.exp_nat_mul, hY]
      congr 1
      ring
    have hXY : c0 * R / h ≤ (X + Y) / 2 := by
      have h1 : c0 * ((R : ℝ) ^ 2 / k + k / h ^ 2) ≤ X + Y := by
        have e1 : X = a * ((R : ℝ) ^ 2 / k) := by
          rw [hX]
          ring
        have e2 : Y = b * (k / h ^ 2) := by
          rw [hY]
          ring
        rw [e1, e2, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hc0a (by positivity))
          (mul_le_mul_of_nonneg_right hc0b (by positivity))
      have h2 : 2 * ((R : ℝ) / h) ≤ (R : ℝ) ^ 2 / k + k / h ^ 2 := by
        have e : (R : ℝ) ^ 2 / k + k / h ^ 2 - 2 * (R / h) = ((R : ℝ) * h - k) ^ 2 / (k * h ^ 2) := by
          field_simp
          ring
        have : 0 ≤ ((R : ℝ) * h - k) ^ 2 / (k * h ^ 2) := by positivity
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c0 from le_min ha.le hb.le)
      have e : c0 * R / h = c0 * (R / h) := by ring
      linarith
    have key : ∀ Z : ℝ, Z ≤ (X + Y) / 2 → Real.exp (-Y) * Real.exp (-X) ≤ E * Real.exp (-Z) := by
      intro Z hZ
      rw [hE, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e : -c0 * R / h = -(c0 * R / h) := by ring
      linarith
    have k1 := key (a / 2 * (R : ℝ) ^ 2 / k) (by
      have e : a / 2 * (R : ℝ) ^ 2 / k = X / 2 := by
        rw [hX]
        ring
      linarith)
    have k2 := key (b / (2 * h ^ 2) * k) (by
      have e : b / (2 * h ^ 2) * k = Y / 2 := by
        rw [hY]
        ring
      linarith)
    have hp : (1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ (√(k : ℝ) ^ 3)⁻¹ := by
      have e : (k : ℝ) ^ (-(3 / 2 : ℝ)) = (√(k : ℝ) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hk0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hk0.le]
        norm_num
      rw [← e]
      exact Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by norm_num)
    have hn3 : 0 ≤ (n : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg hn0.le _
    have eX : -a * (R : ℝ) ^ 2 / k = -X := by
      rw [hX]
      ring
    calc r ^ k * u k ≤ r ^ k * (CH * ((1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ))) *
          Real.exp (-a * (R : ℝ) ^ 2 / k)) := mul_le_mul_of_nonneg_left (hu k hk.1) (by positivity)
      _ ≤ r ^ k * (CH * ((√(k : ℝ) ^ 3)⁻¹ + (n : ℝ) ^ (-(3 : ℝ))) * Real.exp (-X)) := by
          rw [eX]
          gcongr
      _ = CH * (√(k : ℝ) ^ 3)⁻¹ * (Real.exp (-Y) * Real.exp (-X)) +
            CH * (n : ℝ) ^ (-(3 : ℝ)) * (Real.exp (-Y) * Real.exp (-X)) := by
          rw [hrk]
          ring
      _ ≤ CH * (√(k : ℝ) ^ 3)⁻¹ * (E * Real.exp (-(a / 2 * (R : ℝ) ^ 2 / k))) +
            CH * (n : ℝ) ^ (-(3 : ℝ)) * (E * Real.exp (-(b / (2 * h ^ 2) * k))) :=
          add_le_add (mul_le_mul_of_nonneg_left k1 (by positivity)) (mul_le_mul_of_nonneg_left k2 (by positivity))
      _ = _ := by ring
  have hsub : range N ⊆ insert 0 (Ico 1 N) := by
    intro k hk
    rw [mem_range] at hk
    rw [mem_insert, mem_Ico]
    omega
  have hu_nonneg_sum : ∑ k ∈ range N, r ^ k * u k ≤ E / (1 + R) + ∑ k ∈ Ico 1 N,
      (CH * E * ((√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a / 2 * (R : ℝ) ^ 2 / k))) +
        CH * E * (n : ℝ) ^ (-(3 : ℝ)) * Real.exp (-(b / (2 * h ^ 2) * k))) := by
    cases N with
    | zero =>
      simp only [range_zero, sum_empty, Ico_eq_empty (show ¬ (1 : ℕ) < 0 by omega), add_zero]
      positivity
    | succ M =>
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
      exact add_le_add h0 (sum_le_sum hterm)
  refine hu_nonneg_sum.trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hgeo := sum_Ico_exp_le (show 0 < b / (2 * h ^ 2) by positivity) N
  have hn3 : (n : ℝ) ^ (-(3 : ℝ)) * (1 / (b / (2 * h ^ 2))) ≤ 2 * C₀ ^ 2 / b / (1 + R) := by
    have e : (n : ℝ) ^ (-(3 : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hn0.le]
      norm_num
    have h1 : h ^ 2 ≤ (C₀ * n) ^ 2 := pow_le_pow_left₀ hh.le hhn 2
    have h2 : (1 + R : ℝ) ≤ n := by
      have : 1 + R ≤ n := by omega
      exact_mod_cast this
    have h3 : h ^ 2 * (1 + R) ≤ C₀ ^ 2 * (n : ℝ) ^ 3 := by
      refine (mul_le_mul h1 h2 (by positivity) (sq_nonneg _)).trans_eq ?_
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have e2 : ((n : ℝ) ^ 3)⁻¹ * (1 / (b / (2 * h ^ 2))) * (1 + R) = 2 / b * (h ^ 2 * (1 + R) / (n : ℝ) ^ 3) := by
      field_simp
    have e3 : 2 * C₀ ^ 2 / b = 2 / b * C₀ ^ 2 := by ring
    rw [e2, e3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [div_le_iff₀ (by positivity)]
  have s1 := mul_le_mul_of_nonneg_left (hKs N) (show 0 ≤ CH * E by positivity)
  have s2 := mul_le_mul_of_nonneg_left hgeo
    (show 0 ≤ CH * E * (n : ℝ) ^ (-(3 : ℝ)) from mul_nonneg (by positivity) (Real.rpow_nonneg hn0.le _))
  have s3 := mul_le_mul_of_nonneg_left hn3 (show 0 ≤ CH * E by positivity)
  rw [← mul_assoc (CH * E) ((n : ℝ) ^ (-(3 : ℝ)))] at s3
  refine (add_le_add le_rfl (add_le_add s1 (s2.trans s3))).trans_eq ?_
  ring

/-- The column norms and the moments of a matrix with the pointwise bound (5.11). -/
lemma radial_bounds {C c h : ℝ} (hC : 0 < C) (hc : 0 < c) (hh : 1 / 2 ≤ h) (T : Finset (Fin 3 → ℤ))
    (y : Fin 3 → ℤ) (k : (Fin 3 → ℤ) → ℝ) (hk0 : ∀ w ∈ T, 0 ≤ k w)
    (hk : ∀ w ∈ T, k w ≤ C / (1 + (supDist w y : ℝ)) * Real.exp (-c * (supDist w y : ℝ) / h)) :
    √(∑ w ∈ T, k w ^ 2) ≤ C * √(27 * (2 + 1 / c)) * √h ∧
      ∀ m : ℝ, 0 ≤ m → ∑ w ∈ T, ((supDist w y : ℝ) / h) ^ m * k w ≤
        27 * C * (2 * m / c) ^ m * (2 + 4 / c) ^ 2 * h ^ 2 := by
  have hh0 : 0 < h := by linarith
  constructor
  · set F : ℕ → ℝ := fun j => ((1 + (j : ℝ)) ^ 2)⁻¹ * Real.exp (-(c / h * j)) with hF
    have hF0 : ∀ j, 0 ≤ F j := fun j => by positivity
    obtain ⟨N, hN⟩ := sum_radial_le T y F hF0
    have h1 : ∑ w ∈ T, k w ^ 2 ≤ C ^ 2 * ∑ w ∈ T, F (supDist w y) := by
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      refine (pow_le_pow_left₀ (hk0 w hw) (hk w hw) 2).trans ?_
      set d : ℝ := (supDist w y : ℝ) with hd
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have e : (C / (1 + d) * Real.exp (-c * d / h)) ^ 2 =
          C ^ 2 * (((1 + d) ^ 2)⁻¹ * Real.exp (-c * d / h) ^ 2) := by
        rw [mul_pow, div_pow, div_eq_mul_inv, mul_assoc]
      rw [e]
      change _ ≤ C ^ 2 * (((1 + d) ^ 2)⁻¹ * Real.exp (-(c / h * d)))
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h2 : 0 ≤ c / h * d := by positivity
      have e2 : ((2 : ℕ) : ℝ) * (-c * d / h) = -(c / h * d) - c / h * d := by
        push_cast
        ring
      linarith
    have h2 : ∑ w ∈ T, F (supDist w y) ≤ 27 * (2 + 1 / c) * h := by
      refine hN.trans ?_
      have e : ∀ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j = 27 * Real.exp (-(c / h * j)) := by
        intro j _
        have : (1 + (j : ℝ)) ^ 2 ≠ 0 := by positivity
        simp only [hF]
        field_simp
      rw [sum_congr rfl e, ← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((sum_range_exp_le (by positivity) N).trans ?_) (by norm_num)
      have e2 : 1 / (c / h) = 1 / c * h := by
        field_simp
      rw [e2]
      linarith
    have h3 : ∑ w ∈ T, k w ^ 2 ≤ C ^ 2 * (27 * (2 + 1 / c)) * h := by
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_)
      ring
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.le]
  · intro m hm
    set M : ℝ := (2 * m / c) ^ m with hM
    have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
    set F : ℕ → ℝ := fun j => ((j : ℝ) / h) ^ m * (C / (1 + (j : ℝ)) * Real.exp (-c * (j : ℝ) / h)) with hF
    have hF0 : ∀ j, 0 ≤ F j := fun j =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    obtain ⟨N, hN⟩ := sum_radial_le T y F hF0
    have h1 : ∑ w ∈ T, ((supDist w y : ℝ) / h) ^ m * k w ≤ ∑ w ∈ T, F (supDist w y) :=
      sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hk w hw) (Real.rpow_nonneg (by positivity) _)
    refine h1.trans (hN.trans ?_)
    have h2 : ∀ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤
        27 * C * M * ((1 + (j : ℝ)) * Real.exp (-(c * j / (2 * h)))) := by
      intro j _
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h3 := rpow_le_exp hc hm (show 0 ≤ (j : ℝ) / h by positivity)
      have e1 : 27 * (1 + (j : ℝ)) ^ 2 * F j =
          (27 * C * (1 + j) * Real.exp (-c * j / h)) * ((j : ℝ) / h) ^ m := by
        have : (1 + (j : ℝ)) ≠ 0 := by positivity
        simp only [hF]
        field_simp
      rw [e1]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      have e2 : Real.exp (-(c * j / (2 * h))) = Real.exp (-c * j / h) * Real.exp (c * (j / h) / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e2, ← hM]
      ring
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_linear_exp_le hc hh N) (by positivity)).trans_eq ?_
    ring

theorem proof : QD.SPsdClaim.Stmt → QD.MscEquationClaim.Stmt → QD.WalkScalarClaim.Stmt →
    QD.DelmotteHeatKernel.Stmt → QD.M1Walk.Stmt := by
  intro _ _ hW hD cstar hc0 hc12 a b ha hab hb A hA C₀ hC₀
  obtain ⟨CH, cH, hCH, hcH, hheat⟩ := heat hD cstar hc0 A hA
  obtain ⟨cw, Cw, hcw, -, hW⟩ := hW a b ha hab hb
  obtain ⟨K, hK, hKs⟩ := sum_heat_le (cH / 2) (by positivity)
  set C1 : ℝ := 1 + CH * (K + 2 * C₀ ^ 2 / cw) with hC1
  set c1 : ℝ := min cH cw with hc1
  have hC10 : 0 < C1 := by positivity
  have hc10 : 0 < c1 := lt_min hcH hcw
  set Ccol : ℝ := C1 * √(27 * (2 + 1 / c1)) with hCcol
  set C : ℝ := (CH + 1) + C1 + 2 * Ccol + 3 / cstar with hCdef
  set c : ℝ := min c1 (cstar / 6) with hcdef
  have hCcol0 : 0 ≤ Ccol := by positivity
  have h3c : 0 ≤ 3 / cstar := by positivity
  have hC0 : 0 < C := by positivity
  have hc00 : 0 < c := lt_min hc10 (by positivity)
  have hcc1 : c ≤ c1 := min_le_left _ _
  have hccH : c ≤ cH := hcc1.trans (min_le_left _ _)
  refine ⟨C, c, hC0, hc00, fun m => 27 * C1 * (2 * m / c1) ^ m * (2 + 4 / c1) ^ 2, ?_⟩
  intro Λ lo hi n hlo hΛ hside hasp cf hell hdeg S
  subst hΛ
  have h0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hell x j)
  have hn : 1 ≤ n := by
    have h1 := hside 0
    have h2 : lo 0 ≤ hi 0 := hlo 0
    unfold boxSide at h1
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hSnn : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg h0 hdeg
  have hSrow : ∀ x, ∑ y, S x y = 1 := Lib.Walk.walkMatrix_row_sum
  have hSsymm : ∀ x y, S x y = S y x := Lib.Walk.walkMatrix_symm
  have hH := hheat lo hi n hlo hn hasp cf hell hdeg
  have hn3 : 0 ≤ (n : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg hn0.le _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk x y
    refine (hH k hk x y).trans ?_
    have h1 : 0 ≤ (1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg h1 hn3)) ?_ (Real.exp_pos _).le
      (mul_nonneg hC0.le (add_nonneg h1 hn3))
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    gcongr
  · intro k x
    set u : ℝ := (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ)) with hu
    set v : ℝ := (n : ℝ) ^ (-(3 / 2 : ℝ)) with hv
    have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
    have hv0 : 0 ≤ v := Real.rpow_nonneg hn0.le _
    have hsymk : ∀ y, (S ^ k) y x = (S ^ k) x y := by
      intro y
      have h1 : S.transpose = S := Matrix.ext fun i j => hSsymm j i
      have h2 := congrFun (congrFun (Matrix.transpose_pow S k) x) y
      rw [h1] at h2
      exact h2
    have hsq : ∑ y, ((S ^ k) y x) ^ 2 = (S ^ (2 * k)) x x := by
      rw [two_mul, pow_add, Matrix.mul_apply]
      refine sum_congr rfl fun y _ => ?_
      rw [hsymk, sq]
    rw [hsq]
    have hCH1 : CH + 1 ≤ C := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCH1 (add_nonneg hu0 hv0))
    rw [Real.sqrt_le_left (mul_nonneg (by positivity) (add_nonneg hu0 hv0))]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hu1 : u = 1 := by
        rw [hu, hk]
        simp
      rw [hk, mul_zero, pow_zero, Matrix.one_apply_eq, hu1]
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    · refine (hH (2 * k) (by omega) x x).trans ?_
      rw [Lib.Walk.supDist_self]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        Real.exp_zero, mul_one]
      have hu2 : u ^ 2 = (1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        rw [hu, ← Real.rpow_mul_natCast (by positivity)]
        norm_num
      have hv2 : v ^ 2 = (n : ℝ) ^ (-(3 : ℝ)) := by
        rw [hv, ← Real.rpow_mul_natCast hn0.le]
        norm_num
      have h1 : (1 + ((2 * k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ u ^ 2 := by
        rw [hu2]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [← hv2]
      have h2 : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith [mul_nonneg hu0 hv0]
      have h3 : CH ≤ (CH + 1) ^ 2 := by nlinarith
      rw [mul_pow]
      exact mul_le_mul h3 ((add_le_add h1 le_rfl).trans h2) (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (sq_nonneg _)) (sq_nonneg _)
  · intro Q lo' hi' hlo' hQ hQΛ R hR f fQ
    refine (poincare cstar hc0 cf hell (box lo hi) Q lo' hi' hlo' hQ hQΛ R hR f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) ?_
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hSnn x y) (sq_nonneg _)
  · intro f hf
    have h := poincare cstar hc0 cf hell (box lo hi) (box lo hi) lo hi hlo rfl (subset_refl _) n
      (fun i => by exact_mod_cast hside i) f
    have hall : (univ.filter fun x : box lo hi => x.1 ∈ box lo hi) = univ :=
      filter_true_of_mem fun x _ => x.2
    simp only [hall, hf, zero_div, sub_zero] at h
    rw [dirichlet_eq S hSsymm hSrow f] at h
    set Z : ℝ := (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re with hZ
    set F : ℝ := ∑ x, ‖f x‖ ^ 2 with hF
    have hF0 : 0 ≤ F := sum_nonneg fun _ _ => sq_nonneg _
    have e : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn0.le]
      norm_num
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h1 : cstar / 6 * F ≤ (n : ℝ) ^ 2 * Z := by
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ cstar / 6 by positivity)
      refine this.trans_eq ?_
      field_simp
      ring
    rw [e, mul_comm c, mul_assoc, inv_mul_le_iff₀ hn2]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hF0).trans h1
  · intro E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ s hs0 hs1 hτ z₁ z₂ m₁ m₂ Kmat h hhn
    have hW2 := hW.2 E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂
    dsimp only at hW2
    obtain ⟨g1, g2, -⟩ := hW2 s hs0 hs1
    obtain ⟨hlam, hq⟩ := g1 hτ
    have hunit : IsUnit (walkLambda m₁ m₂ • (1 : Matrix (box lo hi) (box lo hi) ℂ) - (s : ℂ) • cplx S) :=
      ((g2 cstar hc0 hc12 (box lo hi) ⟨lo, hi, hlo, rfl⟩ cf hell hdeg).2.2.1 hτ).1
    have hh0 : 0 < h := Real.rpow_pos_of_pos hτ _
    have hhalf : 1 / 2 ≤ h := by
      have h1 : (1 - s) + η ≤ 4 := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos hτ h1 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
      have e : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), one_div]
      rw [e] at h2
      exact h2
    have hker : ∀ x y : box lo hi, ‖Kmat x y‖ ≤
        C1 / (1 + (supDist x.1 y.1 : ℝ)) * Real.exp (-c1 * (supDist x.1 y.1 : ℝ) / h) := by
      intro x y
      set R := supDist x.1 y.1 with hR
      have hRn : R + 1 ≤ n := by
        have : R ≤ n - 1 := by
          rw [hR]
          refine Finset.sup_le fun i _ => ?_
          have h1 := hside i
          have h2 := (mem_box_iff _ _ _).1 x.2 i
          have h3 := (mem_box_iff _ _ _).1 y.2 i
          unfold boxSide at h1
          omega
        omega
      have hr1 : Real.exp (-(cw / h ^ 2)) < 1 := by
        rw [Real.exp_lt_one_iff, neg_lt_zero]
        positivity
      refine norm_resolvent_le hSnn hSrow (by linarith) (hq.trans_eq (by rw [neg_div])) hr1 hunit x y ?_
      intro N
      refine partial_sum_le hcH hcw hh0 hCH hhn hRn (hKs R) (fun k => (S ^ k) x y) ?_
        (fun k hk => hH k hk x y) N
      rw [pow_zero, Matrix.one_apply]
      by_cases hxy : x = y
      · have : R = 0 := by rw [hR, hxy, Lib.Walk.supDist_self]
        rw [ite_eq_left hxy, ite_eq_left this]
      · rw [ite_eq_right hxy]
        split_ifs <;> norm_num
    have hdecay : ∀ d : ℕ, Real.exp (-c1 * (d : ℝ) / h) ≤ Real.exp (-c * (d : ℝ) / h) := by
      intro d
      rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      gcongr
    -- the radial bounds, for a column and for a row
    have hrad : ∀ (y : box lo hi) (g : box lo hi → ℝ), (∀ w, 0 ≤ g w) →
        (∀ w : box lo hi, g w ≤ C1 / (1 + (supDist w.1 y.1 : ℝ)) * Real.exp (-c1 * (supDist w.1 y.1 : ℝ) / h)) →
        √(∑ w, g w ^ 2) ≤ Ccol * √h ∧ ∀ m : ℝ, 0 ≤ m → ∑ w, ((supDist w.1 y.1 : ℝ) / h) ^ m * g w ≤
          27 * C1 * (2 * m / c1) ^ m * (2 + 4 / c1) ^ 2 * h ^ 2 := by
      intro y g hg0 hg
      set k : (Fin 3 → ℤ) → ℝ := fun w => if hw : w ∈ box lo hi then g ⟨w, hw⟩ else 0 with hk
      have hgk : ∀ w : box lo hi, g w = k w.1 := fun w => by simp [hk]
      have := radial_bounds hC10 hc10 hhalf (box lo hi) y.1 k
        (fun w hw => by
          rw [← hgk ⟨w, hw⟩]
          exact hg0 _)
        (fun w hw => by
          rw [← hgk ⟨w, hw⟩]
          exact hg ⟨w, hw⟩)
      refine ⟨?_, fun m hm => ?_⟩
      · simp_rw [hgk]
        rw [sum_coe_sort (box lo hi) (fun w => k w ^ 2)]
        exact this.1
      · simp_rw [hgk]
        rw [sum_coe_sort (box lo hi) (fun w => ((supDist w y.1 : ℝ) / h) ^ m * k w)]
        exact this.2 m hm
    have hcol : ∀ y : box lo hi, _ := fun y =>
      hrad y (fun w => ‖Kmat w y‖) (fun _ => norm_nonneg _) (fun w => hker w y)
    have hrow : ∀ x : box lo hi, _ := fun x =>
      hrad x (fun w => ‖Kmat x w‖) (fun _ => norm_nonneg _) (fun w => by
        rw [supDist_comm w.1]
        exact hker x w)
    refine ⟨hunit, ?_, ?_, ?_⟩
    · intro x y
      refine (hker x y).trans (mul_le_mul ?_ (hdecay _) (Real.exp_pos _).le (by positivity))
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · intro x y
      refine (add_le_add (hcol y).1 (hrow x).1).trans ?_
      have : 2 * Ccol ≤ C := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _))
      linarith
    · intro m hm
      refine ⟨fun x => ?_, fun y => (hcol y).2 m hm⟩
      have := (hrow x).2 m hm
      simp only [supDist_comm _ x.1] at this
      exact this

end QD.M1Walk
