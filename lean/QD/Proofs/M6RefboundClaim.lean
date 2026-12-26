module

public import QD.Statements.M6.M6RefboundClaim
public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.Walk
public import QD.Lib.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Text claim `M6RefboundClaim`: the reference `K_s^+` is bounded by the squared profile

§10.1. The upper bound is (5.11) on the cube. The entries are real and nonnegative by the
minimum principle for `λ - s S` with `λ = |msc|^{-2} > s`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M6RefboundClaim

variable {n : Type*} [Fintype n]

/-- The minimum principle: for a stochastic matrix `S` and `0 ≤ s < r`, `(r - s S) w ≥ 0` forces `w ≥ 0`. -/
lemma nonneg_of_sub_walk_nonneg {S : Matrix n n ℝ} (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    {r s : ℝ} (hs : 0 ≤ s) (hsr : s < r) (w : n → ℝ) (h : ∀ x, 0 ≤ r * w x - s * ∑ y, S x y * w y) (x : n) :
    0 ≤ w x := by
  obtain ⟨x₀, -, hmin⟩ := Finset.exists_min_image Finset.univ w ⟨x, Finset.mem_univ x⟩
  have h1 : w x₀ ≤ ∑ y, S x₀ y * w y := by
    calc w x₀ = ∑ y, S x₀ y * w x₀ := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ ∑ y, S x₀ y * w y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) (hnn x₀ y)
  have h2 : 0 ≤ (r - s) * w x₀ := by
    have h3 := mul_le_mul_of_nonneg_left h1 hs
    have h4 := h x₀
    linear_combination h3 + h4
  exact (nonneg_of_mul_nonneg_right h2 (sub_pos.2 hsr)).trans (hmin x (Finset.mem_univ x))

/-- The inverse of `r - s S`, for a stochastic `S` and `0 ≤ s < r`, has real nonnegative entries. -/
lemma inv_sub_walk_entry [DecidableEq n] {S : Matrix n n ℝ} (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    {r s : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hunit : IsUnit ((r : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S))
    (x y : n) :
    (((r : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ x y).im = 0 ∧
      0 ≤ (((r : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ x y).re := by
  set K := ((r : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ with hK
  have hmul : ((r : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S) * K = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have heq : ∀ z, (r : ℂ) * K z y - (s : ℂ) * ∑ w, (S z w : ℂ) * K w y = (1 : Matrix n n ℂ) z y := by
    intro z
    have h := congrFun (congrFun hmul z) y
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.mul_apply] at h
    exact h
  have hre : ∀ z, r * (K z y).re - s * ∑ w, S z w * (K w y).re = ((1 : Matrix n n ℂ) z y).re := by
    intro z
    have h := congrArg Complex.re (heq z)
    simpa only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] using h
  have him : ∀ z, r * (K z y).im - s * ∑ w, S z w * (K w y).im = 0 := by
    intro z
    have h := congrArg Complex.im (heq z)
    have h1 : ((1 : Matrix n n ℂ) z y).im = 0 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    simpa only [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_sum, h1] using h
  have hpos := nonneg_of_sub_walk_nonneg hnn hrow hs hsr (fun z => (K z y).im) (fun z => (him z).ge) x
  have hneg := nonneg_of_sub_walk_nonneg hnn hrow hs hsr (fun z => -(K z y).im) (fun z => by
    simp only [mul_neg, Finset.sum_neg_distrib]
    linear_combination him z) x
  refine ⟨le_antisymm (neg_nonneg.1 hneg) hpos, ?_⟩
  refine nonneg_of_sub_walk_nonneg hnn hrow hs hsr (fun z => (K z y).re) (fun z => ?_) x
  rw [hre z, Matrix.one_apply]
  split_ifs <;> simp

/-- The exponential is below the squared profile once `C_pr ≥ 1/c`. -/
lemma exp_div_le_sqProfile {c Cpr q h : ℝ} (hcC : 1 ≤ c * Cpr) (hCpr : 0 < Cpr) (hq : 1 ≤ q) (hh : 0 < h)
    (x y : Fin 3 → ℤ) :
    Real.exp (-c * (supDist x y : ℝ) / h) / (1 + (supDist x y : ℝ)) ≤ M6.sqProfile Cpr q h x y := by
  set d : ℝ := (supDist x y : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hq0 : 0 < q := one_pos.trans_le hq
  have hden : 0 < Cpr * q * h := mul_pos (mul_pos hCpr hq0) hh
  have hb : 0 < 1 + d / (Cpr * q * h) := add_pos_of_pos_of_nonneg one_pos (div_nonneg hd0 hden.le)
  unfold M6.sqProfile
  rw [← hd, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  rw [Real.rpow_def_of_pos hb, Real.exp_le_exp]
  have hlog : Real.log (1 + d / (Cpr * q * h)) ≤ d / (Cpr * q * h) := by
    have := Real.log_le_sub_one_of_pos hb
    linarith
  have h1 : Real.log (1 + d / (Cpr * q * h)) * q ≤ c * d / h := by
    refine (mul_le_mul_of_nonneg_right hlog hq0.le).trans ?_
    have h2 : d / (Cpr * q * h) * q = d / Cpr / h := by
      field_simp
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hh.le
    rw [div_le_iff₀ hCpr]
    have h3 := mul_le_mul_of_nonneg_right hcC hd0
    linear_combination h3
  have h4 : -c * d / h = -(c * d / h) := by ring
  rw [h4]
  linear_combination h1

/-- **Text claim `M6RefboundClaim`**, §10.1. -/
theorem proof : QD.M1Walk.Stmt → QD.WalkScalarClaim.Stmt → QD.M6RefboundClaim.Stmt := by
  intro h₁ h₂ a b' ha hab hb cstar hc0 hc12 A hA
  obtain ⟨C, c, hC, hc, Cm, h₁⟩ := h₁ cstar hc0 hc12 a b' ha hab hb 1 le_rfl A hA
  obtain ⟨c₂, C₂, -, -, -, h₂⟩ := h₂ a b' ha hab hb
  refine ⟨C, c, hC, hc, max 1 c⁻¹, le_max_left _ _, ?_⟩
  intro N Λ hΛ cd hcd hdeg E hEa hEb η hη0 hη1 s hs0 hs1 hτη S m h hhA
  have hh : 0 < h := Real.rpow_pos_of_pos hτη _
  have hN : 0 < N := by
    have h1 : 0 < A * (N : ℝ) := hh.trans_le hhA
    exact_mod_cast pos_of_mul_pos_right h1 hA.le
  obtain ⟨o, hΛ⟩ := hΛ
  set lo : Fin 3 → ℤ := fun i => o i + 1 with hlo
  set hi : Fin 3 → ℤ := fun i => o i + N with hhi
  have hle : lo ≤ hi := fun i => by
    simp only [hlo, hhi]
    omega
  have hbox : Λ = box lo hi := hΛ
  have hside : ∀ i, boxSide lo hi i = N := fun i => by
    simp only [boxSide, hlo, hhi]
    ring
  have hnn : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcd x j)
  have hker := (h₁ Λ lo hi N hle hbox (fun i => (hside i).le) (fun i => by rw [hside i]; simp) cd hcd hdeg).2.2.2.2
    E E η ⟨hEa, hEb⟩ ⟨hEa, hEb⟩ hη0 hη1 true false s hs0 hs1 hτη
  have hsc := (h₂ E E η ⟨hEa, hEb⟩ ⟨hEa, hEb⟩ hη0 hη1 true false s hs0 hs1).1
  have hm₂ : (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) = conj m := by
    change _ = conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
    split_ifs
    · rw [← QD.Lib.Semicircle.scStieltjes_conj]
      rfl
    · rfl
  simp only [ite_true, Bool.false_eq_true, ite_false] at hker hsc
  rw [hm₂] at hker hsc
  obtain ⟨hunit, hK, -⟩ := hker hhA
  change IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) at hunit
  have hlam : walkLambda m (conj m) = (((‖m‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [walkLambda, Complex.mul_conj']
    push_cast
    rfl
  have hr : 1 + η ≤ (‖m‖ ^ 2)⁻¹ := by
    have h1 := (hsc hτη).1
    change 1 + η ≤ ‖walkLambda m (conj m)‖ at h1
    rwa [hlam, Complex.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))] at h1
  have hentry : ∀ x y : Λ, (walkKernel S s m (conj m) x y).im = 0 ∧ 0 ≤ (walkKernel S s m (conj m) x y).re := by
    intro x y
    unfold walkKernel
    rw [hlam] at hunit ⊢
    exact inv_sub_walk_entry (QD.Lib.Walk.walkMatrix_nonneg hnn hdeg) QD.Lib.Walk.walkMatrix_row_sum hs0
      (by linarith) hunit x y
  have hbound : ∀ x y : Λ, (walkKernel S s m (conj m) x y).re ≤
      C / (1 + (supDist x.1 y.1 : ℝ)) * Real.exp (-c * (supDist x.1 y.1 : ℝ) / h) := fun x y =>
    (Complex.re_le_norm _).trans (hK x y)
  refine ⟨hunit, fun x y => ⟨(hentry x y).1, (hentry x y).2, hbound x y⟩, fun Cpr hCpr q hq x y => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_left _ _).trans hCpr
  have hCpr0 : 0 < Cpr := one_pos.trans_le hCpr1
  have hcC : 1 ≤ c * Cpr := by
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hCpr) hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h1
  refine (hbound x y).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_div_le_sqProfile hcC hCpr0 hq hh x.1 y.1) hC.le

end QD.M6RefboundClaim
