module

public import QD.Statements.Background.HermiteOrthogonality
public import QD.Lib.GaussianPdfDeriv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Proof of the orthogonality of products of Hermite polynomials

One variable: Stein's identity `∫ x p dγ = ∫ p' dγ` for polynomials `p` (integration by parts) and the recursion
`H_{n+1} = X H_n - H_n'` give `∫ p H_n dγ = ∫ p^{(n)} dγ`. The product formula over independent coordinates concludes.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial QD.Lib.GaussianPdfDeriv

namespace QD.HermiteOrthogonality

private theorem integrable_eval (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    have h : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
      have hm : MemLp (id : ℝ → ℝ) (n : ℕ) (gaussianReal 0 1) := memLp_id_gaussianReal (n : NNReal)
      refine (integrable_norm_iff (by fun_prop)).1 ?_
      simpa only [norm_pow, id_eq] using hm.integrable_norm_pow'
    simp only [eval_monomial]
    exact h.const_mul a

private theorem integrable_eval_mul_pdf (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * gaussianPDFReal 0 1 x) := by
  have h := integrable_eval p
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF] using h

/-- Stein's identity for polynomials. -/
private theorem integral_X_mul (p : ℝ[X]) :
    ∫ x, (X * p).eval x ∂gaussianReal 0 1 = ∫ x, p.derivative.eval x ∂gaussianReal 0 1 := by
  have key : ∫ x : ℝ, p.eval x * (-x * gaussianPDFReal 0 1 x) =
      -∫ x : ℝ, p.derivative.eval x * gaussianPDFReal 0 1 x := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => p.eval x)
      (u' := fun x => p.derivative.eval x) (v := gaussianPDFReal 0 1)
      (v' := fun x => -x * gaussianPDFReal 0 1 x)
      (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_pdf x) ?_
      (integrable_eval_mul_pdf p.derivative) (integrable_eval_mul_pdf p)
    refine (integrable_eval_mul_pdf (X * p)).neg.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply, Pi.mul_apply, eval_mul, eval_X]
    ring
  have hl : ∫ x : ℝ, p.eval x * (-x * gaussianPDFReal 0 1 x) =
      -∫ x : ℝ, (X * p).eval x * gaussianPDFReal 0 1 x := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [eval_mul, eval_X]
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  exact neg_injective (hl.symm.trans key)

private noncomputable abbrev He (n : ℕ) : ℝ[X] := (hermite n).map (algebraMap ℤ ℝ)

private theorem integral_mul_He (n : ℕ) (p : ℝ[X]) :
    ∫ x, (p * He n).eval x ∂gaussianReal 0 1 =
      ∫ x, (derivative^[n] p).eval x ∂gaussianReal 0 1 := by
  induction n generalizing p with
  | zero => simp [He]
  | succ n ih =>
    have hrec : p * He (n + 1) = X * (p * He n) - p * (He n).derivative := by
      simp only [He, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]
      ring
    have hsplit : (p * He n).derivative = p.derivative * He n + p * (He n).derivative :=
      derivative_mul
    rw [Function.iterate_succ_apply, ← ih, hrec]
    simp only [eval_sub]
    rw [integral_sub (integrable_eval _) (integrable_eval _), integral_X_mul, hsplit]
    simp only [eval_add]
    rw [integral_add (integrable_eval _) (integrable_eval _), add_sub_cancel_right]

private theorem iterate_derivative_He {m n : ℕ} (h : m ≤ n) :
    derivative^[n] (He m) = if m = n then C (n.factorial : ℝ) else 0 := by
  have hdeg : (He m).natDegree = m := by
    rw [He, (hermite_monic m).natDegree_map, natDegree_hermite]
  split_ifs with hmn
  · subst hmn
    have hlead : (He m).coeff m = 1 := by
      rw [He, coeff_map, coeff_hermite_self, map_one]
    have h0 : (derivative^[m] (He m)).natDegree = 0 :=
      Nat.le_zero.1 ((natDegree_iterate_derivative (He m) m).trans (by rw [hdeg, Nat.sub_self]))
    rw [eq_C_of_natDegree_eq_zero h0, coeff_iterate_derivative, Nat.zero_add,
      Nat.descFactorial_self, hlead, nsmul_eq_mul, mul_one]
  · exact iterate_derivative_eq_zero (by rw [hdeg]; exact lt_of_le_of_ne h hmn)

private theorem integral_He_mul_He (m n : ℕ) :
    ∫ x, (He m * He n).eval x ∂gaussianReal 0 1 = if m = n then (n.factorial : ℝ) else 0 := by
  wlog h : m ≤ n generalizing m n
  · rw [mul_comm, this n m (le_of_not_ge h)]
    by_cases hmn : m = n
    · subst hmn; rfl
    · rw [ite_eq_right hmn, ite_eq_right (Ne.symm hmn)]
  rw [integral_mul_He, iterate_derivative_He h]
  split_ifs <;> simp

theorem proof : QD.HermiteOrthogonality.Stmt := by
  intro κ _ α β
  have hev : ∀ (n : ℕ) (x : ℝ), aeval x (hermite n) = (He n).eval x := fun n x => by
    rw [He, eval_map_algebraMap]
  have hfun : (fun x : κ → ℝ => (∏ i, aeval (x i) (hermite (α i))) * ∏ i, aeval (x i) (hermite (β i))) =
      fun x : κ → ℝ => ∏ i, (He (α i) * He (β i)).eval (x i) := by
    funext x
    rw [← Finset.prod_mul_distrib]
    simp only [hev, eval_mul]
  rw [hfun, stdGaussianVec]
  refine ⟨Integrable.fintype_prod (f := fun i t => (He (α i) * He (β i)).eval t)
    fun i => integrable_eval _, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun i t => (He (α i) * He (β i)).eval t)]
  simp only [integral_He_mul_He]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end QD.HermiteOrthogonality
