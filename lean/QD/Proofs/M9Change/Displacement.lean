module

public import QD.Defs.Setting.Inputs
public import QD.Statements.M9.M9MultiplierClaim
public import QD.Lib.CubeDist
public import QD.Lib.Schur
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Lemma 14.19: the change of the displacement errors

"The smooth multiplier argument of Lemma 14.18 gives a normalized change at most
`CJ^{-7+200γ₄/4}` on the cutoff, and the tails and (14.32) control its complement. Changing the normalizing length by the
factor `1+O(J^{-8})` is harmless for bounded displacement errors."
-/

public section

open scoped Matrix Matrix.Norms.L2Operator FourierTransform ContDiff

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The entries multiplied by the displacement `(x_k - y_k)^{200}`. -/
noncomputable def dispW (k : Fin 3) (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => (((x.1 k - y.1 k : ℤ) : ℂ)) ^ 200 * Y x y

lemma dispW_sub (k : Fin 3) (Y Z : Matrix Λ Λ ℂ) : dispW k (Y - Z) = dispW k Y - dispW k Z := by
  ext x y
  simp [dispW, mul_sub]

/-- `h^{-2}‖((x_k - y_k)/h)^{200}(X - K)‖ = (τ + η)^{101}‖(x_k - y_k)^{200}(X - K)‖`. -/
lemma displacementError_eq {τ η : ℝ} (h : 0 < τ + η) (k : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError τ η k X K = (τ + η) ^ 101 * ‖dispW k (X - K)‖ := by
  have hh : 0 < heightLength τ η := Real.rpow_pos_of_pos h _
  have hinv : (heightLength τ η)⁻¹ ^ 2 = τ + η := by
    rw [heightLength, ← Real.rpow_neg h.le, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
    norm_num
  have h2 : heightLength τ η ^ (-2 : ℝ) = τ + η := by
    rw [← hinv, Real.rpow_neg hh.le, inv_pow]
    norm_num
  have e : (Matrix.of fun x y : Λ => ((((x.1 k - y.1 k : ℤ) : ℂ) / (heightLength τ η : ℂ)) ^ Numbers.displacementPower *
      (X - K) x y)) = ((((heightLength τ η)⁻¹ ^ 200 : ℝ)) : ℂ) • dispW k (X - K) := by
    ext x y
    simp only [dispW, Numbers.displacementPower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_pow,
      Complex.ofReal_pow, Complex.ofReal_inv, inv_pow]
    ring
  have hn : matOpNorm (((((heightLength τ η)⁻¹ ^ 200 : ℝ)) : ℂ) • dispW k (X - K)) =
      (heightLength τ η)⁻¹ ^ 200 * ‖dispW k (X - K)‖ := by
    change ‖((((heightLength τ η)⁻¹ ^ 200 : ℝ)) : ℂ) • dispW k (X - K)‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hh.le) _)]
  rw [displacementError, e, hn, h2, show (heightLength τ η)⁻¹ ^ 200 = ((heightLength τ η)⁻¹ ^ 2) ^ 100 by
    rw [← pow_mul], hinv, ← mul_assoc, ← pow_succ']

/-- The smooth cutoff `u^{200}χ(u)` and its multiplier bound (`M9MultiplierClaim`). -/
lemma exists_cutoff (hmult : QD.M9MultiplierClaim.Stmt) :
    ∃ χ : ℝ → ℝ, (∀ t, 0 ≤ χ t) ∧ (∀ t, χ t ≤ 1) ∧ (∀ t, |t| ≤ 1 → χ t = 1) ∧
      ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
        ‖entryMultiplier (fun t => t ^ 200 * χ t) a i Y‖ ≤ Cψ * ‖Y‖ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := hmult.1
  refine ⟨f, fun t => f.nonneg, fun t => f.le_one, fun t ht => ?_, ?_⟩
  · refine f.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ht
  have hs : ContDiff ℝ ∞ fun t : ℝ => t ^ 200 * f t := (contDiff_id.pow 200).mul f.contDiff
  have hcs : HasCompactSupport fun t : ℝ => t ^ 200 * f t := f.hasCompactSupport.mul_left
  set I : ℝ := ∫ ξ, ‖𝓕 (fun t : ℝ => (((t ^ 200 * f t : ℝ)) : ℂ)) ξ‖
  refine ⟨|C * I|, abs_nonneg _, fun Λ a i Y ha => ?_⟩
  exact (hC _ hs hcs Λ a i Y ha).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

lemma lt_supDist_of_lt_abs {a : ℝ} {x y : Fin 3 → ℤ} {k : Fin 3} (h : a < |(((x k - y k : ℤ)) : ℝ)|) :
    a < (supDist x y : ℝ) := by
  refine h.trans_le ?_
  have h1 : (x k - y k).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ k)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

/-- **The displacement weight**: on the cutoff the multiplier bound, on its complement the absolute sums. -/
lemma norm_dispW_le {χ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ χ t) (h1 : ∀ t, χ t ≤ 1) (hone : ∀ t, |t| ≤ 1 → χ t = 1)
    {Cψ a n T : ℝ} (ha : 0 < a) (hn : 0 ≤ n) (hT : 0 ≤ T) {k : Fin 3} {Y : Matrix Λ Λ ℂ}
    (hmult : ‖entryMultiplier (fun t => t ^ 200 * χ t) a k Y‖ ≤ Cψ * ‖Y‖)
    (hside : ∀ x y : Λ, |(((x.1 k - y.1 k : ℤ)) : ℝ)| ≤ n)
    (hrow : ∀ x : Λ, ∑ y with a < (supDist x.1 y.1 : ℝ), ‖Y x y‖ ≤ T)
    (hcol : ∀ y : Λ, ∑ x with a < (supDist x.1 y.1 : ℝ), ‖Y x y‖ ≤ T) :
    ‖dispW k Y‖ ≤ a ^ 200 * (Cψ * ‖Y‖) + n ^ 200 * T := by
  set Z := entryMultiplier (fun t => t ^ 200 * χ t) a k Y with hZ
  set E : Matrix Λ Λ ℂ := dispW k Y - (((a ^ 200 : ℝ)) : ℂ) • Z with hE
  have hentry : ∀ x y : Λ, E x y =
      ((((((x.1 k - y.1 k : ℤ)) : ℝ)) ^ 200 *
        (1 - χ ((((x.1 k - y.1 k : ℤ)) : ℝ) / a)) : ℝ) : ℂ) * Y x y := by
    intro x y
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [hE, hZ, dispW, entryMultiplier, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    field_simp
  have hbound : ∀ x y : Λ, ‖E x y‖ ≤ if a < (supDist x.1 y.1 : ℝ) then n ^ 200 * ‖Y x y‖ else 0 := by
    intro x y
    rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set d : ℝ := (((x.1 k - y.1 k : ℤ)) : ℝ) with hd
    by_cases hda : |d| ≤ a
    · have : χ (d / a) = 1 := by
        refine hone _ ?_
        rwa [abs_div, abs_of_pos ha, div_le_one ha]
      rw [this, sub_self, mul_zero, abs_zero, zero_mul]
      split_ifs
      · exact mul_nonneg (pow_nonneg hn _) (norm_nonneg _)
      · exact le_rfl
    · rw [ite_eq_left (lt_supDist_of_lt_abs (k := k) (not_le.1 hda))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 : |1 - χ (d / a)| ≤ 1 := by
        rw [abs_le]
        have := h0 (d / a)
        have := h1 (d / a)
        constructor <;> linarith
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) h2).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hside x y) _)
  have hEn : ‖E‖ ≤ n ^ 200 * T := by
    refine QD.Lib.Schur.norm_le_of_row_col_sum E (mul_nonneg (pow_nonneg hn _) hT) (fun x => ?_) (fun y => ?_)
    · refine (Finset.sum_le_sum fun y _ => hbound x y).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow x) (pow_nonneg hn _)
    · refine (Finset.sum_le_sum fun x _ => hbound x y).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol y) (pow_nonneg hn _)
  have e : dispW k Y = (((a ^ 200 : ℝ)) : ℂ) • Z + E := by
    rw [hE]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hEn)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha.le _)]
  exact mul_le_mul_of_nonneg_left hmult (pow_nonneg ha.le _)

/-- The arithmetic of the change: two weights within the factor `P` of each other and a bounded old value. -/
lemma abs_mul_sub_mul_le {c c₀ v v₀ P C₁ δ₂ w : ℝ} (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) (hP : 1 ≤ P) (h1 : c ≤ P * c₀)
    (h2 : c₀ ≤ P * c) (hv₀ : 0 ≤ v₀) (h₀ : c₀ * v₀ ≤ C₁) (hvv : |v - v₀| ≤ w) (h₂ : c * w ≤ δ₂) :
    |c * v - c₀ * v₀| ≤ (P - 1) * C₁ + δ₂ := by
  have hP0 : 0 ≤ P - 1 := sub_nonneg.2 hP
  have hcc : |c - c₀| ≤ (P - 1) * c₀ := by
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have h3 : c₀ - c ≤ (P - 1) * c := by linarith
    rcases le_total c c₀ with h | h
    · have := mul_le_mul_of_nonneg_left h hP0
      linarith
    · have := mul_nonneg hP0 hc₀
      linarith
  have e : c * v - c₀ * v₀ = (c - c₀) * v₀ + c * (v - v₀) := by ring
  have hA : |(c - c₀) * v₀| ≤ (P - 1) * C₁ := by
    rw [abs_mul, abs_of_nonneg hv₀]
    refine (mul_le_mul_of_nonneg_right hcc hv₀).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ hP0
  have hB : |c * (v - v₀)| ≤ δ₂ := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hvv hc).trans h₂
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

lemma pow_add_le_factor {τ u a b : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u * τ)
    (m : ℕ) : (τ + a) ^ m ≤ (1 + u) ^ m * (τ + b) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by linarith) ?_ _
  have := mul_le_mul_of_nonneg_left (show τ ≤ τ + b by linarith) (show 0 ≤ 1 + u by linarith)
  linarith

/-- **The change of the normalizing length** and of the matrix, for a bounded displacement error. -/
lemma abs_disp_sub_le {τ η η₀ u C₁ δ₂ δ : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u * τ) (hη₀ : 0 ≤ η₀)
    (hη₀u : η₀ ≤ u * τ) (k : Fin 3) (X K X₀ K₀ : Matrix Λ Λ ℂ)
    (h₀ : displacementError τ η₀ k X₀ K₀ ≤ C₁)
    (h₂ : (τ + η) ^ 101 * ‖dispW k ((X - K) - (X₀ - K₀))‖ ≤ δ₂)
    (hsum : ((1 + u) ^ 101 - 1) * C₁ + δ₂ ≤ δ) :
    |displacementError τ η k X K - displacementError τ η₀ k X₀ K₀| ≤ δ := by
  have hτη : 0 < τ + η := by linarith
  have hτη₀ : 0 < τ + η₀ := by linarith
  rw [displacementError_eq hτη₀] at h₀
  rw [displacementError_eq hτη, displacementError_eq hτη₀]
  refine le_trans (abs_mul_sub_mul_le (pow_nonneg hτη.le _) (pow_nonneg hτη₀.le _)
    (one_le_pow₀ (le_add_of_nonneg_right hu)) (pow_add_le_factor hτ hu hη hη₀ hηu _)
    (pow_add_le_factor hτ hu hη₀ hη hη₀u _) (norm_nonneg _) h₀ ?_ h₂) hsum
  rw [dispW_sub k (X - K)]
  exact abs_norm_sub_norm_le _ _

end QD.M9Change
