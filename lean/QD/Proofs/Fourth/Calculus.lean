module

public import QD.Defs.M3.Columns
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Derivatives of `∑ₓ pₓ²`

The first and second derivatives, in one direction, of `∑ₓ ‖Lₓ Z‖⁴` for real linear maps `Lₓ`; the column map
`Z ↦ Z_{x x₀} ψ`, whose squared norm is the weight `pₓ`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace QD.Fourth

variable {E V ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ξ]

/-- `∑ₓ ‖Lₓ Z‖⁴`. -/
noncomputable def sumQuartic (L : ξ → E →L[ℝ] V) (Z : E) : ℝ :=
  ∑ x, (‖L x Z‖ ^ 2) ^ 2

lemma contDiff_sumQuartic (L : ξ → E →L[ℝ] V) : ContDiff ℝ 2 (sumQuartic L) :=
  ContDiff.sum fun x _ => ((L x).contDiff.norm_sq ℝ).pow 2

lemma hasDerivAt_line (L : E →L[ℝ] V) (Z N : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L (Z + t • N)) (L N) t := by
  have h : (fun t : ℝ => L (Z + t • N)) = fun t => L Z + t • L N := by
    funext t
    rw [map_add, map_smul]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (L N)).const_add (L Z)

lemma fderiv_sumQuartic (L : ξ → E →L[ℝ] V) (Z N : E) :
    fderiv ℝ (sumQuartic L) Z N = ∑ x, 4 * ‖L x Z‖ ^ 2 * ⟪L x Z, L x N⟫_ℝ := by
  have hd : DifferentiableAt ℝ (sumQuartic L) (Z + (0 : ℝ) • N) :=
    (contDiff_sumQuartic L).differentiable two_ne_zero _
  have hline : HasDerivAt (fun t : ℝ => Z + t • N) N 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add Z
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => sumQuartic L (Z + t • N)) (∑ x, 4 * ‖L x Z‖ ^ 2 * ⟪L x Z, L x N⟫_ℝ) 0 := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h3 := ((hasDerivAt_line (L x) Z N 0).norm_sq).fun_pow 2
    simp only [zero_smul, add_zero] at h3
    refine h3.congr_deriv ?_
    push_cast
    ring
  have h4 := h1.unique h2
  rwa [zero_smul, add_zero] at h4

lemma fderiv_fderiv_sumQuartic (L : ξ → E →L[ℝ] V) (Z N : E) :
    fderiv ℝ (fderiv ℝ (sumQuartic L)) Z N N =
      ∑ x, (8 * ⟪L x Z, L x N⟫_ℝ ^ 2 + 4 * ‖L x Z‖ ^ 2 * ‖L x N‖ ^ 2) := by
  have hline : HasDerivAt (fun t : ℝ => Z + t • N) N 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add Z
  have hd : Differentiable ℝ (fderiv ℝ (sumQuartic L)) :=
    ((contDiff_sumQuartic L).fderiv_right (m := 1) (le_of_eq (by norm_num))).differentiable one_ne_zero
  set g : E → ℝ := fun y => fderiv ℝ (sumQuartic L) y N with hg
  have hflip : fderiv ℝ g Z N = fderiv ℝ (fderiv ℝ (sumQuartic L)) Z N N := by
    rw [hg, fderiv_clm_apply (hd Z) (differentiableAt_const N)]
    simp
  have hgd : DifferentiableAt ℝ g (Z + (0 : ℝ) • N) := (hd _).clm_apply (differentiableAt_const N)
  have h1 := hgd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => g (Z + t • N))
      (∑ x, (8 * ⟪L x Z, L x N⟫_ℝ ^ 2 + 4 * ‖L x Z‖ ^ 2 * ‖L x N‖ ^ 2)) 0 := by
    simp only [hg, fderiv_sumQuartic]
    refine HasDerivAt.fun_sum fun x _ => ?_
    have ha := hasDerivAt_line (L x) Z N 0
    have h3 := (ha.norm_sq.const_mul 4).mul (ha.inner ℝ (hasDerivAt_const (0 : ℝ) (L x N)))
    simp only [zero_smul, add_zero] at h3
    refine h3.congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    ring
  have h4 := h1.unique h2
  rw [zero_smul, add_zero, hflip] at h4
  exact h4

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The real linear map `Z ↦ Z_{x x₀} ψ`. -/
noncomputable def colMap (x₀ x : σ) (ψ : Fin M → ℂ) :
    ((σ × Fin M) → (σ × Fin M) → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => WithLp.toLp 2 (block (Matrix.of Z) x x₀ *ᵥ ψ)
      map_add' := fun Z Z' => by
        rw [← WithLp.toLp_add, ← Matrix.add_mulVec]
        rfl
      map_smul' := fun r Z => by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, ← Matrix.smul_mulVec]
        rfl }

omit [DecidableEq σ] in
lemma columnWeight_eq_norm_sq (x₀ x : σ) (ψ : Fin M → ℂ) (Z : (σ × Fin M) → (σ × Fin M) → ℂ) :
    M3.columnWeight (Matrix.of Z) x₀ ψ x = ‖colMap x₀ x ψ Z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

end QD.Fourth
