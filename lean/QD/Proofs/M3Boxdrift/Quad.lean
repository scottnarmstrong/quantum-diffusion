module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import QD.Defs.M3.Columns

/-!
# The time-weighted quadratic form of the box test and its derivatives

For a bounded bilinear form `B` on `V` and `c : ℝ`, the function `φ(u, A) = (c - u) B(A, A)` on `ℝ × V` is `C²`, with
`Dφ(u, A)(k, K) = (c - u)(B(A, K) + B(K, A)) - k B(A, A)` and `D²φ(u, A)(0, K)(0, K) = (c - u)(B(K, K) + B(K, K))`.
With `c = 1 + η`, `c - u = h⁻²` and `B = B_f`, the box form below, `φ(t, X⁺) = 𝖰_f` ((7.22), §7.3).

The box form `B_f(A, A') = ∑ₓ ⟪(Af)ₓ, (A'f)ₓ⟫_ℝ + ∑ₓ ⟪(Aᵀf)ₓ, (A'ᵀf)ₓ⟫_ℝ` has `B_f(A, A) = ‖Af‖² + ‖Aᵀf‖²`.
-/

public section

open scoped Matrix

namespace QD.M3Boxdrift

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `φ(u, A) = (c - u) B(A, A)`. -/
@[expose] def boxPhi (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (p : ℝ × V) : ℝ :=
  (c - p.1) * B p.2 p.2

lemma contDiff_boxPhi (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) : ContDiff ℝ 2 (boxPhi B c) :=
  (contDiff_const.sub contDiff_fst).mul ((B.contDiff.comp contDiff_snd).clm_apply contDiff_snd)

lemma hasFDerivAt_quad (B : V →L[ℝ] V →L[ℝ] ℝ) (p : ℝ × V) :
    HasFDerivAt (fun q : ℝ × V => B q.2 q.2)
      (B.precompR (ℝ × V) p.2 (ContinuousLinearMap.snd ℝ ℝ V) +
        B.precompL (ℝ × V) (ContinuousLinearMap.snd ℝ ℝ V) p.2) p :=
  B.hasFDerivAt_of_bilinear (hasFDerivAt_snd (p := p)) (hasFDerivAt_snd (p := p))

lemma fderiv_boxPhi (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (p k : ℝ × V) :
    fderiv ℝ (boxPhi B c) p k = (c - p.1) * (B p.2 k.2 + B k.2 p.2) - k.1 * B p.2 p.2 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub c).fun_mul (hasFDerivAt_quad B p)
  have e : fderiv ℝ (boxPhi B c) p = _ := h.fderiv
  rw [e]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

lemma fderiv_fderiv_boxPhi (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (p : ℝ × V) (v : V) :
    fderiv ℝ (fderiv ℝ (boxPhi B c)) p ((0 : ℝ), v) ((0 : ℝ), v) = (c - p.1) * (B v v + B v v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (boxPhi B c)) p :=
    (((contDiff_boxPhi B c).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) p)).fderiv
  have h2 : (fun q => fderiv ℝ (boxPhi B c) q ((0 : ℝ), v)) = fun q : ℝ × V => (c - q.1) * (B q.2 v + B v q.2) := by
    funext q
    rw [fderiv_boxPhi]
    ring
  have hlin : HasFDerivAt (fun q : ℝ × V => B q.2 v + B v q.2)
      ((B.flip v).comp (ContinuousLinearMap.snd ℝ ℝ V) + (B v).comp (ContinuousLinearMap.snd ℝ ℝ V)) p :=
    (((B.flip v).comp (ContinuousLinearMap.snd ℝ ℝ V)).hasFDerivAt.add
      ((B v).comp (ContinuousLinearMap.snd ℝ ℝ V)).hasFDerivAt)
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub c).fun_mul hlin
  rw [h2, h3.fderiv] at h1
  have h4 := DFunLike.congr_fun h1 ((0 : ℝ), v)
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.flip_apply, smul_eq_mul] at h4
  simp only [neg_zero, mul_zero, add_zero, zero_apply, map_zero, zero_add] at h4
  exact h4.symm

end Generic

section Box

variable {ι : Type*} [Fintype ι]

/-- `A ↦ (A f)ₓ`, real linear. -/
@[expose] def rowLin (f : ι → ℂ) (x : ι) : (ι → ι → ℂ) →ₗ[ℝ] ℂ where
  toFun A := ∑ y, A x y * f y
  map_add' A A' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- `A ↦ (Aᵀ f)ₓ`, real linear. -/
@[expose] def colLin (f : ι → ℂ) (x : ι) : (ι → ι → ℂ) →ₗ[ℝ] ℂ where
  toFun A := ∑ y, A y x * f y
  map_add' A A' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The box form `B_f(A, A') = ∑ₓ ⟪(Af)ₓ, (A'f)ₓ⟫_ℝ + ∑ₓ ⟪(Aᵀf)ₓ, (A'ᵀf)ₓ⟫_ℝ`. -/
@[expose] noncomputable def boxForm (f : ι → ℂ) : (ι → ι → ℂ) →L[ℝ] (ι → ι → ℂ) →L[ℝ] ℝ :=
  ∑ x, ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp (LinearMap.toContinuousLinearMap (rowLin f x))
      (LinearMap.toContinuousLinearMap (rowLin f x)) +
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp (LinearMap.toContinuousLinearMap (colLin f x))
      (LinearMap.toContinuousLinearMap (colLin f x)))

lemma rowLin_apply (f : ι → ℂ) (x : ι) (A : ι → ι → ℂ) : rowLin f x A = (Matrix.of A *ᵥ f) x := rfl

lemma colLin_apply (f : ι → ℂ) (x : ι) (A : ι → ι → ℂ) : colLin f x A = ((Matrix.of A)ᵀ *ᵥ f) x := rfl

lemma boxForm_apply (f : ι → ℂ) (A A' : ι → ι → ℂ) :
    boxForm f A A' = ∑ x, (inner ℝ ((Matrix.of A *ᵥ f) x) ((Matrix.of A' *ᵥ f) x) +
      inner ℝ (((Matrix.of A)ᵀ *ᵥ f) x) (((Matrix.of A')ᵀ *ᵥ f) x)) := by
  simp only [boxForm, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.bilinearComp_apply, LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply,
    rowLin_apply, colLin_apply]

lemma boxForm_self (f : ι → ℂ) (A : ι → ι → ℂ) :
    boxForm f A A = M3.euclidNormSq (Matrix.of A *ᵥ f) + M3.euclidNormSq ((Matrix.of A)ᵀ *ᵥ f) := by
  rw [boxForm_apply, Finset.sum_add_distrib, M3.euclidNormSq, M3.euclidNormSq]
  simp only [real_inner_self_eq_norm_sq]

lemma boxForm_comm (f : ι → ℂ) (A A' : ι → ι → ℂ) : boxForm f A A' = boxForm f A' A := by
  rw [boxForm_apply, boxForm_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_comm, real_inner_comm (((Matrix.of A)ᵀ *ᵥ f) x)]

/-- Cauchy–Schwarz for the real inner product summed over the coordinates. -/
lemma sum_inner_le (a b : ι → ℂ) :
    ∑ x, inner ℝ (a x) (b x) ≤ √(M3.euclidNormSq a) * √(M3.euclidNormSq b) := by
  calc ∑ x, inner ℝ (a x) (b x) ≤ ∑ x, ‖a x‖ * ‖b x‖ :=
        Finset.sum_le_sum fun x _ => real_inner_le_norm _ _
    _ ≤ √(∑ x, ‖a x‖ ^ 2) * √(∑ x, ‖b x‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := rfl

lemma abs_sum_inner_le (a b : ι → ℂ) :
    |∑ x, inner ℝ (a x) (b x)| ≤ √(M3.euclidNormSq a) * √(M3.euclidNormSq b) := by
  refine abs_le.2 ⟨?_, sum_inner_le a b⟩
  have h := sum_inner_le (fun x => -a x) b
  have e : M3.euclidNormSq (fun x => -a x) = M3.euclidNormSq a := by simp [M3.euclidNormSq]
  simp only [inner_neg_left, Finset.sum_neg_distrib, e] at h
  linarith

end Box

end QD.M3Boxdrift
