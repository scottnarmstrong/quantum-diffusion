module

public import QD.Defs.M7.ContinuationIto
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Library: derivatives of the centred matrix and of the comparison matrix along a line (proof of Proposition 7.1)

`DΦ(p)[q]` and `D²Φ(p)[q, q]` for the maps `(v, 𝒴) ↦ C°_{τ'}` and `(v, 𝒴) ↦ 𝒞_{τ'}` of `QD.M7.centredCircMap`,
`QD.M7.comparisonMap`, computed from the restriction to the line `p + x q`. Also the first two derivatives of a smooth map
from those along a line (`fderiv_of_line`, `fderiv_of_cubic`), and the smoothness of the two maps.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff

namespace QD.Lib.TransformLine

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first two derivatives of `Φ` in a direction from the derivatives along the line. -/
lemma fderiv_of_line {Φ : E → F} {p q : E} (hΦ : ContDiffAt ℝ 2 Φ p) {g₁ : ℝ → F} {c : F}
    (h1 : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun y : ℝ => Φ (p + y • q)) (g₁ x) x) (h2 : HasDerivAt g₁ c 0) :
    fderiv ℝ Φ p q = g₁ 0 ∧ fderiv ℝ (fderiv ℝ Φ) p q q = c := by
  have hp : p + (0 : ℝ) • q = p := by rw [zero_smul, add_zero]
  have hline : ∀ x : ℝ, HasDerivAt (fun y : ℝ => p + y • q) q x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const q).const_add p
  have hcont : ContinuousAt (fun y : ℝ => p + y • q) 0 := (hline 0).continuousAt
  have hev : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ Φ z :=
    (hΦ.eventually (by simp)).mono fun z hz => hz.differentiableAt two_ne_zero
  have hev' : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ (p + x • q) := by
    have : Filter.Tendsto (fun y : ℝ => p + y • q) (𝓝 0) (𝓝 p) := by
      have h := hcont.tendsto
      rwa [hp] at h
    exact this.eventually hev
  have heq : g₁ =ᶠ[𝓝 0] fun x => fderiv ℝ Φ (p + x • q) q := by
    filter_upwards [h1, hev'] with x hx hd
    exact hx.unique (hd.hasFDerivAt.comp_hasDerivAt x (hline x))
  refine ⟨?_, ?_⟩
  · rw [heq.eq_of_nhds]
    simp only [hp]
  have hdd : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : HasDerivAt (fun x : ℝ => fderiv ℝ Φ (p + x • q)) (fderiv ℝ (fderiv ℝ Φ) p q) 0 := by
    have h := hdd.hasFDerivAt
    rw [← hp] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) (hline 0)
    rwa [hp] at h'
  have h4 : HasDerivAt (fun x : ℝ => fderiv ℝ Φ (p + x • q) q) (fderiv ℝ (fderiv ℝ Φ) p q q) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) q)
  exact (h4.congr_of_eventuallyEq heq).unique h2

/-- The case of a map which is a cubic polynomial along the line. -/
lemma fderiv_of_cubic {Φ : E → F} {p q : E} (hΦ : ContDiffAt ℝ 2 Φ p) {c0 c1 c2 c3 : F}
    (h : ∀ x : ℝ, Φ (p + x • q) = c0 + x • c1 + x ^ 2 • c2 + x ^ 3 • c3) :
    fderiv ℝ Φ p q = c1 ∧ fderiv ℝ (fderiv ℝ Φ) p q q = (2 : ℝ) • c2 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Φ (p + y • q))
      (c1 + (2 * x) • c2 + (3 * x ^ 2) • c3) x := by
    intro x
    have e : (fun y : ℝ => Φ (p + y • q)) = fun y : ℝ => c0 + y • c1 + y ^ 2 • c2 + y ^ 3 • c3 := funext h
    rw [e]
    have d1 := ((hasDerivAt_id x).smul_const c1).const_add c0
    have d2 := (hasDerivAt_pow 2 x).smul_const c2
    have d3 := (hasDerivAt_pow 3 x).smul_const c3
    simpa using (d1.fun_add d2).fun_add d3
  have h2 : HasDerivAt (fun x : ℝ => c1 + (2 * x) • c2 + (3 * x ^ 2) • c3) ((2 : ℝ) • c2) 0 := by
    have d1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const c2).const_add c1
    have d2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).smul_const c3
    simpa using d1.fun_add d2
  have h3 := fderiv_of_line hΦ (Filter.Eventually.of_forall h1) h2
  simpa using h3

end Abstract

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The matrix with given entries, as a continuous linear map. -/
@[expose] noncomputable def ofL : (Λ → Λ → ℂ) →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

/-- The entries of a matrix, as a continuous linear map. -/
@[expose] noncomputable def ofSymmL : Matrix Λ Λ ℂ →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

/-- The transpose, as a continuous linear map. -/
@[expose] noncomputable def trL : Matrix Λ Λ ℂ →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv Λ Λ ℝ ℂ).toLinearMap

/-- The diagonal matrix, as a continuous linear map. -/
@[expose] noncomputable def diagL : (Λ → ℂ) →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap Λ ℝ ℂ)

/-- The row sums of the transpose, `Z ↦ Zᵗ 𝟙`, as a continuous linear map. -/
@[expose] noncomputable def colSumL : Matrix Λ Λ ℂ →L[ℝ] (Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => Zᵀ *ᵥ fun _ => 1
      map_add' := fun Z Z' => by rw [Matrix.transpose_add, Matrix.add_mulVec]
      map_smul' := fun c Z => by rw [Matrix.transpose_smul, Matrix.smul_mulVec, RingHom.id_apply] }

variable (S : Matrix Λ Λ ℝ) (Q : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vStar : ℂ)

/-- The factor `κ = τ/(Δ + τ v_*)` of the transform. -/
@[expose] noncomputable def kappa : ℂ :=
  (τ : ℂ) / (Δ + τ * vStar)

/-- The derivative `κ diag(q) 𝒬` of the transform in the direction `q` of `v`. -/
@[expose] noncomputable def tOne (q : Λ → ℂ) : Matrix Λ Λ ℂ :=
  kappa τ Δ vStar • (Matrix.diagonal q * Q)

lemma transformT_line (v q : Λ → ℂ) (x : ℝ) :
    transformT Q τ Δ vStar (v + x • q) = transformT Q τ Δ vStar v + x • tOne Q τ Δ vStar q := by
  have e : (Matrix.diagonal fun y => (v + x • q) y - vStar) =
      (Matrix.diagonal fun y => v y - vStar) + x • Matrix.diagonal q := by
    rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
    refine congrArg _ (funext fun y => ?_)
    simp only [Pi.add_apply, Pi.smul_apply]
    ring
  simp only [transformT, tOne, kappa, e, Matrix.add_mul, Matrix.smul_mul, smul_add]
  rw [smul_comm _ x, add_assoc]

lemma contDiff_transformT {m : ℕ∞} :
    ContDiff ℝ m (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformT Q τ Δ vStar p.1) := by
  have e : (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformT Q τ Δ vStar p.1) =
      fun p => 1 + kappa τ Δ vStar • ((diagL p.1 - Matrix.diagonal fun _ => vStar) * Q) := by
    funext p
    have h : diagL p.1 - (Matrix.diagonal fun _ => vStar) = Matrix.diagonal fun x => p.1 x - vStar := by
      change Matrix.diagonal p.1 - _ = _
      rw [Matrix.diagonal_sub]
    rw [h]
    rfl
  rw [e]
  exact contDiff_const.add ((((diagL.contDiff.comp contDiff_fst).sub contDiff_const).mul
    contDiff_const).const_smul (kappa τ Δ vStar))

/-! ### `C°_{τ'}` -/

/-- The first derivative of `C°` from the factors `U = 1 + S(T - 1)`, `B = 1 - τ 𝒴 S`, `T` and their derivatives. -/
@[expose] noncomputable def circ1 (α : ℂ) (U B T U₁ B₁ T₁ : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  U₁ᵀ * B * T - Uᵀ * B₁ * T + Uᵀ * B * T₁ - α • Matrix.diagonal (T₁ᵀ *ᵥ fun _ => 1)

/-- Half the second derivative of `C°`. -/
@[expose] noncomputable def circ2 (U B T U₁ B₁ T₁ : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  U₁ᵀ * B * T₁ - U₁ᵀ * B₁ * T - Uᵀ * B₁ * T₁

/-- The factor `𝒮 = 1 + S(T - 1)` at the point. -/
@[expose] noncomputable def facU (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  1 + cplx S * (transformT Q τ Δ vStar p.1 - 1)

/-- The factor `1 - τ 𝒴 S` at the point. -/
@[expose] noncomputable def facB (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)

lemma contDiff_centredCircMap {m : ℕ∞} : ContDiff ℝ m (M7.centredCircMap S Q τ Δ vStar) := by
  have hT := contDiff_transformT (Λ := Λ) Q τ Δ vStar (m := m)
  have hY : ContDiff ℝ m (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => Matrix.of p.2) :=
    ofL.contDiff.comp contDiff_snd
  have e : M7.centredCircMap S Q τ Δ vStar = fun p => ofSymmL
      (trL (1 + cplx S * (transformT Q τ Δ vStar p.1 - 1)) * (1 - (τ : ℂ) • (Matrix.of p.2 * cplx S)) *
          transformT Q τ Δ vStar p.1 -
        alphaTau τ Δ vStar • diagL (colSumL (transformT Q τ Δ vStar p.1))) := rfl
  rw [e]
  refine ofSymmL.contDiff.comp (ContDiff.sub ?_ ?_)
  · refine ((trL.contDiff.comp ?_).mul ?_).mul hT
    · exact contDiff_const.add (contDiff_const.mul (hT.sub contDiff_const))
    · exact contDiff_const.sub ((hY.mul contDiff_const).const_smul (τ : ℂ))
  · exact (diagL.contDiff.comp (colSumL.contDiff.comp hT)).const_smul (alphaTau τ Δ vStar)

/-- `DC°[q]` and `D²C°[q, q]`. -/
lemma fderiv_centredCircMap (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    let T := transformT Q τ Δ vStar p.1
    let T₁ := tOne Q τ Δ vStar q.1
    let B₁ := (τ : ℂ) • (Matrix.of q.2 * cplx S)
    fderiv ℝ (M7.centredCircMap S Q τ Δ vStar) p q =
        Matrix.of.symm (circ1 (alphaTau τ Δ vStar) (facU S Q τ Δ vStar p) (facB S τ p) T (cplx S * T₁) B₁ T₁) ∧
      fderiv ℝ (fderiv ℝ (M7.centredCircMap S Q τ Δ vStar)) p q q =
        (2 : ℝ) • Matrix.of.symm (circ2 (facU S Q τ Δ vStar p) (facB S τ p) T (cplx S * T₁) B₁ T₁) := by
  intro T T₁ B₁
  refine fderiv_of_cubic (contDiff_centredCircMap S Q τ Δ vStar (m := 2)).contDiffAt
    (c0 := M7.centredCircMap S Q τ Δ vStar p)
    (c3 := Matrix.of.symm (-((cplx S * T₁)ᵀ * B₁ * T₁))) fun x => ?_
  set U := facU S Q τ Δ vStar p with hU
  set B := facB S τ p with hB
  set α := alphaTau τ Δ vStar
  have hT : transformT Q τ Δ vStar (p + x • q).1 = T + x • T₁ := transformT_line Q τ Δ vStar p.1 q.1 x
  have hUx : 1 + cplx S * (T + x • T₁ - 1) = U + x • (cplx S * T₁) := by
    rw [hU, facU]
    change 1 + cplx S * (T + x • T₁ - 1) = 1 + cplx S * (T - 1) + x • (cplx S * T₁)
    rw [add_sub_right_comm, Matrix.mul_add, Matrix.mul_smul, add_assoc]
  have hBx : 1 - (τ : ℂ) • (Matrix.of (p + x • q).2 * cplx S) = B - x • B₁ := by
    have h1 : Matrix.of (p + x • q).2 = Matrix.of p.2 + x • Matrix.of q.2 := rfl
    rw [h1, hB, facB]
    change _ = 1 - (τ : ℂ) • (Matrix.of p.2 * cplx S) - x • ((τ : ℂ) • (Matrix.of q.2 * cplx S))
    rw [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_comm (τ : ℂ) x, sub_add_eq_sub_sub]
  have hmap : ∀ r : (Λ → ℂ) × (Λ → Λ → ℂ), M7.centredCircMap S Q τ Δ vStar r = Matrix.of.symm
      ((1 + cplx S * (transformT Q τ Δ vStar r.1 - 1))ᵀ * (1 - (τ : ℂ) • (Matrix.of r.2 * cplx S)) *
          transformT Q τ Δ vStar r.1 -
        α • Matrix.diagonal ((transformT Q τ Δ vStar r.1)ᵀ *ᵥ fun _ => 1)) := fun r => rfl
  have h0 : M7.centredCircMap S Q τ Δ vStar p = Matrix.of.symm
      (Uᵀ * B * T - α • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)) := hmap p
  have hx : M7.centredCircMap S Q τ Δ vStar (p + x • q) = Matrix.of.symm
      ((U + x • (cplx S * T₁))ᵀ * (B - x • B₁) * (T + x • T₁) -
        α • Matrix.diagonal ((T + x • T₁)ᵀ *ᵥ fun _ => 1)) := by
    rw [hmap, hT, hUx, hBx]
  rw [h0, hx]
  have hd : Matrix.diagonal ((T + x • T₁)ᵀ *ᵥ fun _ => (1 : ℂ)) =
      Matrix.diagonal (Tᵀ *ᵥ fun _ => 1) + x • Matrix.diagonal (T₁ᵀ *ᵥ fun _ => 1) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    rfl
  change _ = Matrix.of.symm ((Uᵀ * B * T - α • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)) +
    x • circ1 α U B T (cplx S * T₁) B₁ T₁ + x ^ 2 • circ2 U B T (cplx S * T₁) B₁ T₁ +
    x ^ 3 • (-((cplx S * T₁)ᵀ * B₁ * T₁)))
  refine congrArg Matrix.of.symm ?_
  rw [hd]
  simp only [circ1, circ2, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_neg,
    smul_smul]
  rw [smul_comm α x]
  module

/-! ### `𝒞_{τ'}` -/

/-- The first derivative of `𝒞 = Tᵗ F T`. -/
@[expose] noncomputable def comp1 (T F T₁ F₁ : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  T₁ᵀ * F * T + Tᵀ * F₁ * T + Tᵀ * F * T₁

/-- The second derivative of `𝒞 = Tᵗ F T`. -/
@[expose] noncomputable def comp2 (T F T₁ F₁ F₂ : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  (2 : ℝ) • (T₁ᵀ * F₁ * T + T₁ᵀ * F * T₁ + Tᵀ * F₁ * T₁) + Tᵀ * F₂ * T

/-- The matrix `M = 1 + τ 𝒴 (1 - S)` of the transfer. -/
@[expose] noncomputable def facM (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  1 + (τ : ℂ) • (Matrix.of p.2 * (1 - cplx S))

/-- The transfer matrix at the point. -/
@[expose] noncomputable def facF (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  1 - (facM S τ p)⁻¹ * ((τ : ℂ) • Matrix.of p.2)

/-- The first derivative of the transfer matrix. -/
@[expose] noncomputable def facF1 (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  -((facM S τ p)⁻¹ * ((τ : ℂ) • Matrix.of q.2) * (1 - (1 - cplx S) * ((facM S τ p)⁻¹ * ((τ : ℂ) • Matrix.of p.2))))

/-- The second derivative of the transfer matrix. -/
@[expose] noncomputable def facF2 (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  (2 : ℝ) • ((facM S τ p)⁻¹ * ((τ : ℂ) • Matrix.of q.2) * ((1 - cplx S) * (facM S τ p)⁻¹) *
    ((τ : ℂ) • Matrix.of q.2) * (1 - (1 - cplx S) * ((facM S τ p)⁻¹ * ((τ : ℂ) • Matrix.of p.2))))

omit S in
/-- The derivative of the inverse of an affine matrix function. -/
lemma hasDerivAt_inv_line {M E : Matrix Λ Λ ℂ} {x : ℝ} (h : IsUnit (M + x • E)) :
    HasDerivAt (fun y : ℝ => (M + y • E)⁻¹) (-((M + x • E)⁻¹ * E * (M + x • E)⁻¹)) x := by
  obtain ⟨u, hu⟩ := h
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  have h2 : HasDerivAt (fun y : ℝ => M + y • E) E x := by
    simpa using ((hasDerivAt_id x).smul_const E).const_add M
  have h3 := h1.comp_hasDerivAt x h2
  have e : (fun y : ℝ => (M + y • E)⁻¹) = Ring.inverse ∘ fun y : ℝ => M + y • E := by
    funext y
    exact Matrix.nonsing_inv_eq_ringInverse _
  have e' : (M + x • E)⁻¹ = (↑u⁻¹ : Matrix Λ Λ ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  rw [e, e']
  refine h3.congr_deriv ?_
  simp

lemma contDiffAt_comparisonMap {m : ℕ∞} {p : (Λ → ℂ) × (Λ → Λ → ℂ)} (hM : IsUnit (facM S τ p)) :
    ContDiffAt ℝ m (M7.comparisonMap S Q τ Δ vStar) p := by
  have hT := contDiff_transformT (Λ := Λ) Q τ Δ vStar (m := m)
  have hY : ContDiff ℝ m (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => Matrix.of p.2) :=
    ofL.contDiff.comp contDiff_snd
  have hMc : ContDiff ℝ m (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => facM S τ p) :=
    contDiff_const.add ((hY.mul contDiff_const).const_smul (τ : ℂ))
  have e : M7.comparisonMap S Q τ Δ vStar = fun p => ofSymmL
      (trL (transformT Q τ Δ vStar p.1) * (1 - Ring.inverse (facM S τ p) * ((τ : ℂ) • Matrix.of p.2)) *
        transformT Q τ Δ vStar p.1) := by
    funext r
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    rfl
  rw [e]
  refine ofSymmL.contDiff.contDiffAt.comp p (((trL.contDiff.comp hT).contDiffAt.mul ?_).mul hT.contDiffAt)
  refine contDiffAt_const.sub (ContDiffAt.mul ?_ (hY.const_smul (τ : ℂ)).contDiffAt)
  obtain ⟨u, hu⟩ := hM
  have h1 : ContDiffAt ℝ m Ring.inverse (facM S τ p) := hu ▸ contDiffAt_ringInverse ℝ u
  exact h1.comp p hMc.contDiffAt

/-- `D𝒞[q]` and `D²𝒞[q, q]`. -/
lemma fderiv_comparisonMap {p : (Λ → ℂ) × (Λ → Λ → ℂ)} (q : (Λ → ℂ) × (Λ → Λ → ℂ)) (hM : IsUnit (facM S τ p)) :
    let T := transformT Q τ Δ vStar p.1
    let T₁ := tOne Q τ Δ vStar q.1
    fderiv ℝ (M7.comparisonMap S Q τ Δ vStar) p q =
        Matrix.of.symm (comp1 T (facF S τ p) T₁ (facF1 S τ p q)) ∧
      fderiv ℝ (fderiv ℝ (M7.comparisonMap S Q τ Δ vStar)) p q q =
        Matrix.of.symm (comp2 T (facF S τ p) T₁ (facF1 S τ p q) (facF2 S τ p q)) := by
  intro T T₁
  set M := facM S τ p with hMdef
  set N := (τ : ℂ) • Matrix.of p.2 with hNdef
  set N₁ := (τ : ℂ) • Matrix.of q.2 with hN₁
  set K := (1 : Matrix Λ Λ ℂ) - cplx S with hK
  set E := N₁ * K with hE
  -- the functions of the line
  set R : ℝ → Matrix Λ Λ ℂ := fun x => (M + x • E)⁻¹ with hR
  set Nx : ℝ → Matrix Λ Λ ℂ := fun x => N + x • N₁ with hNx
  set Tx : ℝ → Matrix Λ Λ ℂ := fun x => T + x • T₁ with hTx
  set F : ℝ → Matrix Λ Λ ℂ := fun x => 1 - R x * Nx x with hF
  set F1 : ℝ → Matrix Λ Λ ℂ := fun x => R x * E * R x * Nx x - R x * N₁ with hF1
  set g₁ : ℝ → Matrix Λ Λ ℂ := fun x =>
    T₁ᵀ * F x * Tx x + (Tx x)ᵀ * F1 x * Tx x + (Tx x)ᵀ * F x * T₁ with hg₁
  have hunit : ∀ᶠ x in 𝓝 (0 : ℝ), IsUnit (M + x • E) := by
    have h1 : ContinuousAt (fun x : ℝ => M + x • E) 0 := by fun_prop
    have h0 : M + (0 : ℝ) • E = M := by rw [zero_smul, add_zero]
    have h2 : ∀ᶠ Z in 𝓝 (M + (0 : ℝ) • E), IsUnit Z := by
      rw [h0]
      exact Units.isOpen.mem_nhds hM
    exact h1.tendsto.eventually h2
  have hTd : ∀ x : ℝ, HasDerivAt Tx T₁ x := fun x => by
    simpa [hTx] using ((hasDerivAt_id x).smul_const T₁).const_add T
  have hNd : ∀ x : ℝ, HasDerivAt Nx N₁ x := fun x => by
    simpa [hNx] using ((hasDerivAt_id x).smul_const N₁).const_add N
  have hTtd : ∀ x : ℝ, HasDerivAt (fun y => (Tx y)ᵀ) T₁ᵀ x := fun x =>
    (trL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt x (hTd x)
  have hRd : ∀ x : ℝ, IsUnit (M + x • E) → HasDerivAt R (-(R x * E * R x)) x := fun x hx =>
    hasDerivAt_inv_line hx
  have hFd : ∀ x : ℝ, IsUnit (M + x • E) → HasDerivAt F (F1 x) x := by
    intro x hx
    have h := ((hRd x hx).fun_mul (hNd x)).const_sub 1
    refine h.congr_deriv ?_
    simp only [hF1, neg_mul]
    abel
  have hF1d : HasDerivAt F1 ((2 : ℝ) • (R 0 * E * R 0 * (N₁ - E * R 0 * Nx 0))) 0 := by
    have hu : IsUnit (M + (0 : ℝ) • E) := by rwa [zero_smul, add_zero]
    have h1 := (((hRd 0 hu).mul_const E).fun_mul (hRd 0 hu)).fun_mul (hNd 0)
    have h2 := (hRd 0 hu).mul_const N₁
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [two_smul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hg : ∀ x : ℝ, IsUnit (M + x • E) → HasDerivAt (fun y => (Tx y)ᵀ * F y * Tx y) (g₁ x) x := by
    intro x hx
    have h := ((hTtd x).fun_mul (hFd x hx)).fun_mul (hTd x)
    refine h.congr_deriv ?_
    simp only [hg₁, Matrix.add_mul]
  have hg1 : HasDerivAt g₁ (comp2 T (F 0) T₁ (F1 0)
      ((2 : ℝ) • (R 0 * E * R 0 * (N₁ - E * R 0 * Nx 0)))) 0 := by
    have hu : IsUnit (M + (0 : ℝ) • E) := by rwa [zero_smul, add_zero]
    have h1 := ((hFd 0 hu).const_mul T₁ᵀ).fun_mul (hTd 0)
    have h2 := ((hTtd 0).fun_mul hF1d).fun_mul (hTd 0)
    have h3 := ((hTtd 0).fun_mul (hFd 0 hu)).mul_const T₁
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    have e0 : Tx 0 = T := by simp only [hTx, zero_smul, add_zero]
    simp only [comp2, e0, two_smul, Matrix.add_mul]
    abel
  have hline : ∀ x : ℝ, M7.comparisonMap S Q τ Δ vStar (p + x • q) = ofSymmL ((Tx x)ᵀ * F x * Tx x) := by
    intro x
    have hT : transformT Q τ Δ vStar (p + x • q).1 = Tx x := transformT_line Q τ Δ vStar p.1 q.1 x
    have hY : Matrix.of (p + x • q).2 = Matrix.of p.2 + x • Matrix.of q.2 := rfl
    have hN' : (τ : ℂ) • Matrix.of (p + x • q).2 = Nx x := by
      simp only [hY, hNx, hNdef, hN₁, smul_add, smul_comm (τ : ℂ) x]
    have hM' : 1 + (τ : ℂ) • (Matrix.of (p + x • q).2 * (1 - cplx S)) = M + x • E := by
      rw [← Matrix.smul_mul, hN', hMdef, facM, ← Matrix.smul_mul, hE, ← hNdef]
      simp only [hNx, ← hK, Matrix.add_mul, Matrix.smul_mul, add_assoc]
    change Matrix.of.symm ((transformT Q τ Δ vStar (p + x • q).1)ᵀ *
      (1 - (1 + (τ : ℂ) • (Matrix.of (p + x • q).2 * (1 - cplx S)))⁻¹ * ((τ : ℂ) • Matrix.of (p + x • q).2)) *
        transformT Q τ Δ vStar (p + x • q).1) = _
    rw [hT, hM', hN']
    rfl
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun y : ℝ => M7.comparisonMap S Q τ Δ vStar (p + y • q))
      (ofSymmL (g₁ x)) x := by
    filter_upwards [hunit] with x hx
    rw [funext hline]
    exact (ofSymmL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt x (hg x hx)
  have h2 := (ofSymmL (Λ := Λ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg1
  have h3 := fderiv_of_line (contDiffAt_comparisonMap S Q τ Δ vStar (m := 2) hM) h1 h2
  have eR : R 0 = M⁻¹ := by simp only [hR, zero_smul, add_zero]
  have eN : Nx 0 = N := by simp only [hNx, zero_smul, add_zero]
  have eT : Tx 0 = T := by simp only [hTx, zero_smul, add_zero]
  have eF : F 0 = facF S τ p := by
    simp only [hF, eR, eN]
    rfl
  have eF1 : F1 0 = facF1 S τ p q := by
    simp only [hF1, eR, eN, facF1, ← hMdef, ← hNdef, ← hN₁, ← hK, hE, Matrix.mul_sub, Matrix.mul_one, neg_sub,
      Matrix.mul_assoc]
  have eF2 : (2 : ℝ) • (R 0 * E * R 0 * (N₁ - E * R 0 * Nx 0)) = facF2 S τ p q := by
    simp only [eR, eN, facF2, ← hMdef, ← hNdef, ← hN₁, ← hK, hE, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [h3.1]
    change Matrix.of.symm (g₁ 0) = _
    simp only [hg₁, eT, eF, eF1, comp1]
  · rw [h3.2]
    change Matrix.of.symm (comp2 T (F 0) T₁ (F1 0) ((2 : ℝ) • (R 0 * E * R 0 * (N₁ - E * R 0 * Nx 0)))) = _
    rw [eF, eF1, eF2]

end QD.Lib.TransformLine
