module

public import QD.Proofs.PHomog.Minimize
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 16.1: the coefficient matrix `a_J`, its minimizers and the fluxes (proof of Proposition 16.1)

A stationary gradient has expectation zero (Lemma 16.4: the translations preserve the law), so the mean edge component of
`(ξ + u, w)` is `ξ` and, by Jensen's inequality, `‖(ξ + u, w)‖_st² ≥ |ξ|²`; coercivity then gives positive definiteness. The
minimizers `p^{(i)}` for `e_i` are critical points, so `∑_i ξ_i p^{(i)}` is the minimizer for `ξ` and `a_J = (β(p^{(i')}, p^{(i)}))`
is symmetric. The first variation in the scalar and in the gradient directions gives (16.22); pairing with the minimizer for
`e_{i'}` gives `a_J e_i = 𝔼 (B_J p^{(i)})_e(0)`. Comparison with `(ξ, 0)` bounds the norm of every minimizer by `C|ξ|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c : ℝ}

/-- A stationary gradient, and every field of their closure, has expectation zero (proof of
Proposition 16.1). -/
lemma integral_coord_eq_zero [IsProbabilityMeasure P] (hsh : ∀ z, MeasurePreserving (inputShift z) P P) (i : Fin 3)
    {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (hu : u ∈ stGradClosure P) :
    ∫ ω, WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) i ∂P = 0 := by
  let L : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] ℝ :=
    (innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 P)
  have hL : ∀ v, L v = ∫ ω, WithLp.ofLp ((v : Input M → EuclideanSpace ℝ (Fin 3)) ω) i ∂P := by
    intro v
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    exact integral_congr_ae (ContinuousLinearMap.coeFn_compLp _ v)
  have hle : stGradClosure P ≤ LinearMap.ker (L : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) L.isClosed_ker
    rintro v ⟨f, hf, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL]
    have hτ := hsh (coordVec i)
    have h1 : ∫ ω, f (inputShift (coordVec i) ω) ∂P = ∫ ω, f ω ∂P :=
      hτ.integral_comp (shiftEquiv (coordVec i)).measurableEmbedding f
    have hi1 : Integrable (fun ω => f (inputShift (coordVec i) ω)) P :=
      (hf.comp_measurePreserving hτ).integrable one_le_two
    calc ∫ ω, WithLp.ofLp ((v : Input M → EuclideanSpace ℝ (Fin 3)) ω) i ∂P
        = ∫ ω, (f (inputShift (coordVec i) ω) - f ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hv] with ω h
          rw [h]
      _ = 0 := by rw [integral_sub hi1 (hf.integrable one_le_two), h1, sub_self]
  have := LinearMap.mem_ker.1 (hle hu)
  rwa [ContinuousLinearMap.coe_coe, hL] at this

/-- Jensen's inequality `(𝔼 g)² ≤ 𝔼 g²`. -/
lemma sq_integral_le [IsProbabilityMeasure P] {g : Input M → ℝ} (hg : MemLp g 2 P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  have h := variance_nonneg g P
  rw [variance_eq_sub hg] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- The constant field `(ξ, 0)`. -/
def constField (ξ : Fin 3 → ℝ) : Input M → Option (Fin 3) → ℝ :=
  fun _ k => match k with
    | some i => ξ i
    | none => 0

lemma psi_none (x : Dom P) (ω : Input M) : psi x ω none = (x.2.2 : Input M → ℝ) ω :=
  rfl

lemma psi_some (x : Dom P) (ω : Input M) (i : Fin 3) :
    psi x ω (some i) = x.1 i + WithLp.ofLp (((x.2.1 : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
      Input M → EuclideanSpace ℝ (Fin 3)) ω) i :=
  rfl

lemma psi_zero_ae (ξ : Fin 3 → ℝ) : psi ((ξ, 0) : Dom P) =ᵐ[P] constField ξ := by
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 P, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
  funext k
  rcases k with _ | i
  · simp only [psi_none, Prod.snd_zero, h2, Pi.zero_apply, constField]
  · rw [psi_some]
    change ξ i + WithLp.ofLp ((((0 : stGradClosure P) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
      Input M → EuclideanSpace ℝ (Fin 3)) ω) i = ξ i
    rw [Submodule.coe_zero, h1]
    simp

lemma stInner_constField [IsProbabilityMeasure P] (ξ : Fin 3 → ℝ) :
    stInner P (constField ξ : Input M → Option (Fin 3) → ℝ) (constField ξ) = dotProduct ξ ξ := by
  simp [stInner, constField, Fintype.sum_option, dotProduct]

variable [IsProbabilityMeasure P] (hF : FormSetting P sol E J N c)
include hF

/-- `‖(ξ + u, w)‖_st² ≥ |ξ|²`: the mean edge component is `ξ` (Jensen). -/
lemma dot_le_stInner_psi (x : Dom P) : dotProduct x.1 x.1 ≤ stInner P (psi x) (psi x) := by
  set U : Fin 3 → Input M → ℝ := fun i ω => psi x ω (some i) with hU
  have hi : ∀ i, MemLp (U i) 2 P := fun i => l2_psi x (some i)
  have hmean : ∀ i, ∫ ω, U i ω ∂P = x.1 i := by
    intro i
    simp only [hU, psi_some]
    rw [integral_add (integrable_const _) ((memLp_coord _ i).integrable one_le_two),
      integral_coord_eq_zero hF.shift i x.2.1.2]
    simp
  have hsum : ∀ ω, ∑ i, U i ω ^ 2 ≤ ∑ k, psi x ω k * psi x ω k := by
    intro ω
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (mul_self_nonneg _) |>.trans_eq' (Finset.sum_congr rfl fun i _ => (sq _).symm)
  calc dotProduct x.1 x.1 = ∑ i, (∫ ω, U i ω ∂P) ^ 2 := by simp only [hmean, dotProduct, sq]
    _ ≤ ∑ i, ∫ ω, U i ω ^ 2 ∂P := Finset.sum_le_sum fun i _ => sq_integral_le (hi i)
    _ = ∫ ω, ∑ i, U i ω ^ 2 ∂P := (integral_finsetSum _ fun i _ => (hi i).integrable_sq).symm
    _ ≤ stInner P (psi x) (psi x) :=
        integral_mono (integrable_finsetSum _ fun i _ => (hi i).integrable_sq)
          (integrable_inner (l2_psi _) (l2_psi _)) hsum

/-- Coercivity of the minimum: `β((ξ, h), (ξ, h)) ≥ c |ξ|²`. -/
lemma coer_dot (ξ : Fin 3 → ℝ) (h : stGradClosure P × Lp ℝ 2 P) :
    c * dotProduct ξ ξ ≤ beta hF (ξ, h) (ξ, h) :=
  (mul_le_mul_of_nonneg_left (dot_le_stInner_psi hF (ξ, h)) hF.pos.le).trans (beta_coer hF _)

/-- The energy of `(ξ, 0)` is at most `2|ξ|²`. -/
lemma beta_const_le (ξ : Fin 3 → ℝ) : beta hF ((ξ, 0) : Dom P) (ξ, 0) ≤ 2 * dotProduct ξ ξ := by
  have h := beta_bdd hF ((ξ, 0) : Dom P)
  rwa [stInner_congr (psi_zero_ae ξ) (psi_zero_ae ξ), stInner_constField] at h

/-- Every minimizer has `‖(ξ + u, w)‖_st² ≤ (2/c)|ξ|²` (comparison with `(ξ, 0)`). -/
lemma isMin_norm_le {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF ξ h) :
    stInner P (psi ((ξ, h) : Dom P)) (psi ((ξ, h) : Dom P)) ≤ 2 / c * dotProduct ξ ξ := by
  have h1 := beta_coer hF ((ξ, h) : Dom P)
  have h2 := hm 0
  have h3 := beta_const_le hF ξ
  rw [div_mul_eq_mul_div, le_div_iff₀ hF.pos]
  change beta hF (ξ, h) (ξ, h) ≤ beta hF (ξ, 0) (ξ, 0) at h2
  linarith

/-! ### The matrix `a_J` -/

section Matrix

variable {hs : Fin 3 → stGradClosure P × Lp ℝ 2 P} (hhs : ∀ i, IsMin hF (Pi.single i 1) (hs i))
include hhs

omit [IsProbabilityMeasure P] hF hhs in
lemma sum_dom (ξ : Fin 3 → ℝ) (hs : Fin 3 → stGradClosure P × Lp ℝ 2 P) :
    ∑ i, ξ i • ((Pi.single i 1, hs i) : Dom P) = (ξ, ∑ i, ξ i • hs i) := by
  ext1
  · funext j
    simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum]

/-- `∑_i ξ_i p^{(i)}` is the minimizer for `ξ`. -/
lemma isMin_comb (ξ : Fin 3 → ℝ) : IsMin hF ξ (∑ i, ξ i • hs i) := by
  refine isMin_of_crit hF fun k => ?_
  rw [← sum_dom, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, isMin_crit hF (hhs i) k, smul_zero]

/-- The matrix `(β(p^{(i)}, p^{(j)}))`. -/
noncomputable def coeffMat (hF : FormSetting P sol E J N c) (hs : Fin 3 → stGradClosure P × Lp ℝ 2 P) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => beta hF (Pi.single i 1, hs i) (Pi.single j 1, hs j)

lemma isCoeffMatrixJ_coeffMat : IsCoeffMatrixJ P sol E J (coeffMat hF hs) := by
  refine ⟨Matrix.ext fun i j => beta_symm hF _ _, fun ξ => ?_⟩
  rw [coeffQuadJ_eq hF (isMin_comb hF hhs ξ), ← sum_dom]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    coeffMat, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [beta_symm hF ((Pi.single j 1, hs j) : Dom P) (Pi.single i 1, hs i)]
    ring

/-- Every coefficient matrix is `coeffMat`, given that a symmetric matrix is determined by its quadratic form. -/
lemma eq_coeffMat (huniq : ∀ A A' : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm → A'.IsSymm →
      (∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A' *ᵥ x)) → A = A')
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCoeffMatrixJ P sol E J A) : A = coeffMat hF hs :=
  huniq _ _ hA.1 (isCoeffMatrixJ_coeffMat hF hhs).1 fun ξ =>
    (hA.2 ξ).trans ((isCoeffMatrixJ_coeffMat hF hhs).2 ξ).symm

/-- `a_J` is positive definite. -/
lemma posDef_of_isCoeffMatrixJ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsCoeffMatrixJ P sol E J A) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.1, fun ξ hξ => ?_⟩
  rw [star_trivial, hA.2 ξ, coeffQuadJ_eq hF (isMin_comb hF hhs ξ)]
  refine lt_of_lt_of_le (mul_pos hF.pos ?_) (coer_dot hF ξ _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hξ (funext fun i => ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ξ i)).1 h0.symm i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

end Matrix

/-! ### The fluxes (16.22) -/

/-- The scalar flux of a minimizer vanishes. -/
lemma flux_scalar {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF ξ h) :
    (fun ω => statApply sol E J (psi ((ξ, h) : Dom P)) ω none) =ᵐ[P] 0 := by
  set B := statApply sol E J (psi ((ξ, h) : Dom P)) with hB
  have hBm : MemLp (fun ω => B ω none) 2 P := hF.memLp _ (l2_psi _) none
  have h0 := isMin_crit hF hm (0, hBm.toLp _)
  rw [beta_symm, beta_apply] at h0
  have h1 : ∫ ω, B ω none ^ 2 ∂P = 0 := by
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 P, hBm.coeFn_toLp] with ω e1 e2
    simp only [Fintype.sum_option, psi_none, psi_some, Submodule.coe_zero, e1, e2,
      Pi.zero_apply, WithLp.ofLp_zero, add_zero, zero_mul, Finset.sum_const_zero, sq]
    rfl
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (B ω none)) hBm.integrable_sq).1 h1
  filter_upwards [h2] with ω hω
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hω

/-- The edge flux of a minimizer is orthogonal to the gradients of square integrable functions. -/
lemma flux_edge {ξ : Fin 3 → ℝ} {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF ξ h) {f : Input M → ℝ}
    (hf : MemLp f 2 P) :
    ∫ ω, ∑ i' : Fin 3, statApply sol E J (psi ((ξ, h) : Dom P)) ω (some i') *
      (f (inputShift (coordVec i') ω) - f ω) ∂P = 0 := by
  set B := statApply sol E J (psi ((ξ, h) : Dom P)) with hB
  set g : Input M → EuclideanSpace ℝ (Fin 3) := fun ω => WithLp.toLp 2 fun i => f (inputShift (coordVec i) ω) - f ω
  have hg : MemLp g 2 P :=
    memLp_piLp_iff.2 fun i => (hf.comp_measurePreserving (hF.shift (coordVec i))).sub hf
  have hmem : hg.toLp g ∈ stGradClosure P :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, hg.coeFn_toLp⟩)
  have h0 := isMin_crit hF hm (⟨hg.toLp g, hmem⟩, 0)
  rw [beta_symm, beta_apply] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 P, hg.coeFn_toLp] with ω e1 e2
  simp only [Fintype.sum_option, psi_none, psi_some, Pi.zero_apply, e1, e2, zero_mul, zero_add, g]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `a_J e_i = 𝔼 (B_J p^{(i)})_e(0)` for every minimizer `p^{(i)}` for `e_i`. -/
lemma flux_mean {hs : Fin 3 → stGradClosure P × Lp ℝ 2 P} (hhs : ∀ i, IsMin hF (Pi.single i 1) (hs i)) (i i' : Fin 3)
    {h : stGradClosure P × Lp ℝ 2 P} (hm : IsMin hF (Pi.single i 1) h) :
    coeffMat hF hs i' i = ∫ ω, statApply sol E J (psi ((Pi.single i 1, h) : Dom P)) ω (some i') ∂P := by
  have e1 : ∫ ω, statApply sol E J (psi ((Pi.single i 1, h) : Dom P)) ω (some i') ∂P =
      beta hF ((Pi.single i' 1, 0) : Dom P) (Pi.single i 1, h) := by
    rw [beta_apply, bform, stInner_congr (psi_zero_ae _) (EventuallyEq.refl _ _)]
    unfold stInner
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [constField, Fintype.sum_option, Pi.single_apply]
  have e2 : ((Pi.single i' 1, 0) : Dom P) = (Pi.single i' 1, hs i') - (0, hs i') := by
    ext1
    · exact (sub_zero _).symm
    · exact (sub_self _).symm
  have e3 : ((Pi.single i 1, h) : Dom P) = (Pi.single i 1, hs i) + (0, h - hs i) := by
    ext1
    · exact (add_zero _).symm
    · exact (add_sub_cancel _ _).symm
  rw [e1, e2, map_sub, LinearMap.sub_apply, beta_symm hF (0, hs i'), isMin_crit hF hm, sub_zero, e3, map_add,
    isMin_crit hF (hhs i'), add_zero]
  rfl

end QD.PHomog
