module

public import QD.Lib.RowsTestCore.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Lemma 18.6: the function `φ(t, b, y) = y (f_r + (1 - t) b)` of Itô's formula (proof of Lemma 18.6)

With `b = S X̄₁ f_r` (known at `s_b`) and `y = Y_t`, `φ(t, b, Y_t) = Y_t f̃_t` is the row against the adapted test. Itô's formula
for `φ` gives (18.15): `φ` is smooth, its derivative is explicit (`fderiv_phi`), and its second derivative vanishes along
the noise directions `(0, 0, v)` (`fderiv_fderiv_phi`), since `φ` is linear in `y`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair)

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `φ(t, b, y) = y (f_r + (1 - t) b)` (sums without conjugation). -/
noncomputable def phi (fr : Λ → ℂ) (p : ℝ × ((Λ → ℂ) × (Λ → ℂ))) : ℂ :=
  rowPair p.2.2 (fr + ((1 - p.1 : ℝ) : ℂ) • p.2.1)

lemma phi_eq (fr : Λ → ℂ) (p : ℝ × ((Λ → ℂ) × (Λ → ℂ))) :
    phi fr p = ∑ x, p.2.2 x * (fr x + ((1 - p.1 : ℝ) : ℂ) * p.2.1 x) := by
  simp [phi, rowPair]

/-- The time factor `1 - t` as a complex function of the state. -/
lemma hasFDerivAt_factor (p : ℝ × ((Λ → ℂ) × (Λ → ℂ))) :
    HasFDerivAt (fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => ((1 - q.1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-ContinuousLinearMap.fst ℝ ℝ ((Λ → ℂ) × (Λ → ℂ)))) p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub 1)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp p h
  simpa [Function.comp_def] using h2

/-- The derivative of `φ`. -/
lemma hasFDerivAt_phi (fr : Λ → ℂ) (p : ℝ × ((Λ → ℂ) × (Λ → ℂ))) :
    HasFDerivAt (phi fr) (∑ x : Λ, ((p.2.2 x) •
        (((1 - p.1 : ℝ) : ℂ) • ((ContinuousLinearMap.proj x : (Λ → ℂ) →L[ℝ] ℂ).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
          p.2.1 x • Complex.ofRealCLM.comp (-ContinuousLinearMap.fst ℝ ℝ ((Λ → ℂ) × (Λ → ℂ)))) +
        (fr x + ((1 - p.1 : ℝ) : ℂ) * p.2.1 x) • ((ContinuousLinearMap.proj x : (Λ → ℂ) →L[ℝ] ℂ).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))) p := by
  have e : phi fr = fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => ∑ x, q.2.2 x * (fr x + ((1 - q.1 : ℝ) : ℂ) * q.2.1 x) :=
    funext (phi_eq fr)
  rw [e]
  refine HasFDerivAt.fun_sum fun x _ => ?_
  have hy := ((ContinuousLinearMap.proj x : (Λ → ℂ) →L[ℝ] ℂ).comp ((ContinuousLinearMap.snd ℝ (Λ → ℂ) (Λ → ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((Λ → ℂ) × (Λ → ℂ))))).hasFDerivAt (x := p)
  have hb := ((ContinuousLinearMap.proj x : (Λ → ℂ) →L[ℝ] ℂ).comp ((ContinuousLinearMap.fst ℝ (Λ → ℂ) (Λ → ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((Λ → ℂ) × (Λ → ℂ))))).hasFDerivAt (x := p)
  have hm := (hasFDerivAt_factor p).mul hb
  have hs := (hm.const_add (fr x))
  exact hy.mul hs

/-- `φ` is smooth. -/
lemma contDiff_phi (fr : Λ → ℂ) : ContDiff ℝ 2 (phi fr) := by
  have e : phi fr = fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => ∑ x, q.2.2 x * (fr x + ((1 - q.1 : ℝ) : ℂ) * q.2.1 x) :=
    funext (phi_eq fr)
  rw [e]
  refine ContDiff.sum fun x _ => ?_
  have hy : ContDiff ℝ 2 fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => q.2.2 x :=
    (contDiff_apply ℝ ℂ x).comp (contDiff_snd.comp contDiff_snd)
  have hb : ContDiff ℝ 2 fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => q.2.1 x :=
    (contDiff_apply ℝ ℂ x).comp (contDiff_fst.comp contDiff_snd)
  have ht : ContDiff ℝ 2 fun q : ℝ × ((Λ → ℂ) × (Λ → ℂ)) => ((1 - q.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
  exact hy.mul (contDiff_const.add (ht.mul hb))

/-- **The derivative of `φ`**: `Dφ(t, b, y)(dt, db, dy) = dy (f_r + (1 - t) b) + y ((1 - t) db) - dt (y b)`. -/
lemma fderiv_phi (fr : Λ → ℂ) (p q : ℝ × ((Λ → ℂ) × (Λ → ℂ))) :
    fderiv ℝ (phi fr) p q = rowPair q.2.2 (fr + ((1 - p.1 : ℝ) : ℂ) • p.2.1) +
      rowPair p.2.2 (((1 - p.1 : ℝ) : ℂ) • q.2.1) - (q.1 : ℂ) * rowPair p.2.2 p.2.1 := by
  rw [(hasFDerivAt_phi fr p).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
    neg_apply, Complex.ofRealCLM_apply, smul_eq_mul, rowPair, Pi.add_apply, Pi.smul_apply, Complex.ofReal_neg]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **No second-order term along the noise**: `D²φ((0, 0, v), (0, 0, v)) = 0`. -/
lemma fderiv_fderiv_phi (fr : Λ → ℂ) (p : ℝ × ((Λ → ℂ) × (Λ → ℂ))) (v : Λ → ℂ) :
    fderiv ℝ (fderiv ℝ (phi fr)) p ((0 : ℝ), ((0 : Λ → ℂ), v)) ((0 : ℝ), ((0 : Λ → ℂ), v)) = 0 := by
  set w : ℝ × ((Λ → ℂ) × (Λ → ℂ)) := ((0 : ℝ), ((0 : Λ → ℂ), v)) with hw
  have hd : DifferentiableAt ℝ (fderiv ℝ (phi fr)) p :=
    (((contDiff_phi fr).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hconst : (fun t : ℝ => fderiv ℝ (phi fr) (p + t • w) w) = fun _ => fderiv ℝ (phi fr) p w := by
    funext t
    simp [fderiv_phi, hw, rowPair]
  rw [Function.comp_def, hconst] at h2
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) _)
  simpa using h3

end QD.Lib.RowsTestCore
