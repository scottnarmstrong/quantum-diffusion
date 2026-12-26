module

public import QD.Defs.M1.Lattice
public import QD.Lib.RelNormForms
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: the Dirichlet form, sums over overlapping sets, and bounds for sesquilinear forms

`Re ⟨f, (1 - S) f⟩` as half the Dirichlet form of a symmetric stochastic matrix (proof of Lemma 5.5), the sum of
a nonnegative function over sets of bounded overlap, and the Cauchy-Schwarz bounds for a positive semidefinite form and for a
Hermitian form squeezed between `±kΦ`.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open QD.Lib.RelNormForms

namespace QD.Lib.DirichletForms

open Finset

/-- `Re ⟨f, (1 - S) f⟩` is half the Dirichlet form. -/
lemma dirichlet_eq {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (f : n → ℂ) :
    ∑ x, ∑ y, S x y * ‖f x - f y‖ ^ 2 = 2 * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re := by
  have h1 : (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re =
      ∑ x, ‖f x‖ ^ 2 - ∑ x, ∑ y, S x y * (f x * conj (f y)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    congr 1
    · unfold dotProduct
      rw [Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    · unfold dotProduct Matrix.mulVec dotProduct
      rw [Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun y _ => ?_
      change (conj (f x) * ((S x y : ℂ) * f y)).re = _
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
  have h2 : ∑ x, ∑ y, S x y * ‖f x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hrow, one_mul]
  have h3 : ∑ x, ∑ y, S x y * ‖f y‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
    rw [sum_comm]
    simp_rw [hsymm _ (_ : n)]
    rw [← h2]
  have h4 : ∀ x y, S x y * ‖f x - f y‖ ^ 2 =
      S x y * ‖f x‖ ^ 2 + S x y * ‖f y‖ ^ 2 - 2 * (S x y * (f x * conj (f y)).re) := by
    intro x y
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    ring
  simp_rw [h4, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [h1, h2, h3]
  ring

section Overlap

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A sum over sets of overlap at most `m` is at most `m` times the sum over their union. -/
lemma sum_overlap {ι : Type*} [Fintype ι] {Q : ι → Finset (Fin 3 → ℤ)} {m : ℕ} (hQ : ∀ i, Q i ⊆ Λ)
    (hm : HasOverlapAtMost m Q) (w : (Fin 3 → ℤ) → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ i, ∑ z ∈ Q i, w z ≤ m * ∑ z ∈ Λ, w z := by
  have h1 : ∀ i, ∑ z ∈ Q i, w z = ∑ z ∈ Λ, if z ∈ Q i then w z else 0 := fun i => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hQ i)]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm z)) (hw z)

end Overlap

section Forms

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A positive semidefinite form is nonnegative. -/
lemma formRe_nonneg {Φ : Matrix n n ℂ} (hΦ : Φ.PosSemidef) (f : n → ℂ) : 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re :=
  hΦ.re_dotProduct_nonneg f

/-- The Cauchy-Schwarz inequality for a positive semidefinite form. -/
lemma norm_form_le_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) (f w : n → ℂ) :
    ‖star f ⬝ᵥ (A *ᵥ w)‖ ≤ formLen A f * formLen A w := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  have key : ∀ u v : n → ℂ, star u ⬝ᵥ ((star B * B) *ᵥ v) =
      inner ℂ (WithLp.toLp 2 (B *ᵥ u)) (WithLp.toLp 2 (B *ᵥ v)) := by
    intro u v
    rw [EuclideanSpace.inner_toLp_toLp, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_eq_conjTranspose, dotProduct_comm (B *ᵥ v), Matrix.star_mulVec]
  have hlen : ∀ u : n → ℂ, formLen (star B * B) u = ‖WithLp.toLp 2 (B *ᵥ u)‖ := by
    intro u
    rw [formLen, key, @norm_eq_sqrt_re_inner ℂ]
    rfl
  rw [key, hlen, hlen]
  exact norm_inner_le_norm _ _

/-- The bound for a Hermitian form squeezed between `±kΦ`. -/
lemma norm_form_le_of_sandwich {Φ D : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k) (h1 : ((k : ℂ) • Φ - D).PosSemidef)
    (h2 : ((k : ℂ) • Φ + D).PosSemidef) (f w : n → ℂ) :
    ‖star f ⬝ᵥ (D *ᵥ w)‖ ≤ k * formLen Φ f * formLen Φ w := by
  set A := (k : ℂ) • Φ + D with hA
  set B := (k : ℂ) • Φ - D with hB
  have hsum : ∀ u : n → ℂ, (star u ⬝ᵥ (A *ᵥ u)).re + (star u ⬝ᵥ (B *ᵥ u)).re =
      2 * k * (star u ⬝ᵥ (Φ *ᵥ u)).re := by
    intro u
    simp only [hA, hB, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  have hD : star f ⬝ᵥ (D *ᵥ w) = (star f ⬝ᵥ (A *ᵥ w) - star f ⬝ᵥ (B *ᵥ w)) / 2 := by
    simp only [hA, hB, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    ring
  have hcs : formLen A f * formLen A w + formLen B f * formLen B w ≤
      √(2 * k * (star f ⬝ᵥ (Φ *ᵥ f)).re) * √(2 * k * (star w ⬝ᵥ (Φ *ᵥ w)).re) := by
    have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
      (f := ![(star f ⬝ᵥ (A *ᵥ f)).re, (star f ⬝ᵥ (B *ᵥ f)).re])
      (g := ![(star w ⬝ᵥ (A *ᵥ w)).re, (star w ⬝ᵥ (B *ᵥ w)).re])
      (fun i => by fin_cases i <;> [exact formRe_nonneg h2 f; exact formRe_nonneg h1 f])
      (fun i => by fin_cases i <;> [exact formRe_nonneg h2 w; exact formRe_nonneg h1 w])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hsum, hsum] at h
    exact h
  have hlast : √(2 * k * (star f ⬝ᵥ (Φ *ᵥ f)).re) * √(2 * k * (star w ⬝ᵥ (Φ *ᵥ w)).re) =
      2 * k * formLen Φ f * formLen Φ w := by
    have h2k : 0 ≤ 2 * k := by positivity
    rw [Real.sqrt_mul h2k, Real.sqrt_mul h2k, formLen, formLen]
    linear_combination √(star f ⬝ᵥ (Φ *ᵥ f)).re * √(star w ⬝ᵥ (Φ *ᵥ w)).re * Real.mul_self_sqrt h2k
  rw [hD, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_form_le_of_posSemidef h2 f w) (norm_form_le_of_posSemidef h1 f w)).trans ?_
  refine hcs.trans (hlast.le.trans_eq ?_)
  ring

end Forms

end QD.Lib.DirichletForms
