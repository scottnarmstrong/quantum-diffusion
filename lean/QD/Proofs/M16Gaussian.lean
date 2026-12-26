module

public import QD.Statements.M17.M16Gaussian
public import QD.Lib.QuadOpNorm
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Lemma 21.3: comparison of Gaussian laws

The two covariances are diagonalized simultaneously: `S₂ = A Aᵀ` and `S₁ = A diag(μ) Aᵀ` with `μ i ∈ [lo/hi, hi/lo]` and
`|μ i - 1| ≤ ‖S₁ - S₂‖ / lo` (`exists_diagonalization`, `bounds_of_diagonalization`). Both laws `N(0, 2u S)` are then images,
under the one linear map `√(2u) A`, of product laws on `ℝ³` (`map_pi_gaussian`).

* Total variation (21.3): as in the paper, the Gaussian density is differentiated along the segment of variances
  (here in one variable, `exists_pdf_bound`), and the three coordinates are changed one at a time (`abs_sub_pi_le`). The
  constant does not depend on `u`.
* Coupling: the same standard Gaussian vector `z` is sent to `√(2u) A (√μ z)` and `√(2u) A z`. This replaces the paper's
  coupling through the two positive square roots, so no Lipschitz bound for the matrix square root is needed; the statement
  asks only for the existence of a coupling.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped NNReal ENNReal RealInnerProductSpace

namespace QD.M16Gaussian

/-! ### One variable: the density as a function of the variance -/

private theorem hasDerivAt_pdf_var (x : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun w : ℝ => (Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-x ^ 2 / 2 * w⁻¹))
      ((Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-x ^ 2 / 2 * w⁻¹) * (x ^ 2 / (2 * w ^ 2) - 1 / (2 * w))) w := by
  have hpos : 0 < 2 * Real.pi * w := by positivity
  have hs : Real.sqrt (2 * Real.pi * w) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun w : ℝ => 2 * Real.pi * w) (2 * Real.pi) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * Real.pi)
  have h2 := (h1.sqrt hpos.ne').inv hs
  have h3 := ((hasDerivAt_inv hw.ne').const_mul (-x ^ 2 / 2)).exp
  refine (h2.mul h3).congr_deriv ?_
  have h4 : -(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * w))) / Real.sqrt (2 * Real.pi * w) ^ 2 =
      (Real.sqrt (2 * Real.pi * w))⁻¹ * (-(1 / (2 * w))) := by
    rw [Real.sq_sqrt hpos.le]
    field_simp
  rw [h4]
  simp only [Pi.inv_apply]
  ring

private theorem pdf_eq (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / 2 * (v : ℝ)⁻¹) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  congr 2
  ring

/-- The `L¹` distance of the densities of `N(0, v)` and `N(0, 1)` is at most `K |v - 1|`, uniformly for `v ∈ [m, M]`. -/
private theorem exists_pdf_bound {m M : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (h1M : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ≥0, (v : ℝ) ∈ Set.Icc m M →
      ∫ x, |gaussianPDFReal 0 v x - gaussianPDFReal 0 1 x| ≤ K * |(v : ℝ) - 1| := by
  have hM : 0 < M := lt_of_lt_of_le one_pos h1M
  set bnd : ℝ → ℝ := fun x =>
    (Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-(1 / (2 * M)) * x ^ 2) * (x ^ 2 / (2 * m ^ 2) + 1 / (2 * m))
    with hbnd
  have hb : 0 < 1 / (2 * M) := by positivity
  have hint : Integrable bnd := by
    have h0 := integrable_exp_neg_mul_sq hb
    have h2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(1 / (2 * M)) * x ^ 2)) := by
      simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    refine ((h2.const_mul ((Real.sqrt (2 * Real.pi * m))⁻¹ / (2 * m ^ 2))).add
      (h0.const_mul ((Real.sqrt (2 * Real.pi * m))⁻¹ / (2 * m)))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hbnd]
    ring
  have hbnd0 : ∀ x, 0 ≤ bnd x := fun x => by positivity
  refine ⟨∫ x, bnd x, integral_nonneg hbnd0, fun v hv => ?_⟩
  have key : ∀ x, |gaussianPDFReal 0 v x - gaussianPDFReal 0 1 x| ≤ bnd x * |(v : ℝ) - 1| := by
    intro x
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc m M) (C := bnd x)
      (f := fun w : ℝ => (Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-x ^ 2 / 2 * w⁻¹))
      (fun w hw => (hasDerivAt_pdf_var x (lt_of_lt_of_le hm hw.1)).hasDerivWithinAt)
      (fun w hw => ?_) (convex_Icc m M) (x := 1) ⟨hm1, h1M⟩ hv
    · simpa only [pdf_eq, NNReal.coe_one, Real.norm_eq_abs] using h
    have hw0 : 0 < w := lt_of_lt_of_le hm hw.1
    have h1 : (Real.sqrt (2 * Real.pi * w))⁻¹ ≤ (Real.sqrt (2 * Real.pi * m))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left hw.1 (by positivity)
    have h2 : Real.exp (-x ^ 2 / 2 * w⁻¹) ≤ Real.exp (-(1 / (2 * M)) * x ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : x ^ 2 / 2 * M⁻¹ ≤ x ^ 2 / 2 * w⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hw0 hw.2) (by positivity)
      have e : -(1 / (2 * M)) * x ^ 2 = -(x ^ 2 / 2 * M⁻¹) := by ring
      rw [e]
      linarith
    have h3 : |x ^ 2 / (2 * w ^ 2) - 1 / (2 * w)| ≤ x ^ 2 / (2 * m ^ 2) + 1 / (2 * m) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hw.1 2) (by positivity))
      · rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hw.1 (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-x ^ 2 / 2 * w⁻¹))]
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _) (by positivity)
  rw [← integral_mul_const]
  exact integral_mono ((integrable_gaussianPDFReal 0 v).sub (integrable_gaussianPDFReal 0 1)).abs
    (hint.mul_const _) key

/-! ### Three variables -/

private theorem pi_gaussianReal_eq_withDensity (v : Fin 3 → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      volume.withDensity (fun x : Fin 3 → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod_dep fun i => (integrable_gaussianPDFReal 0 (v i)).restrict)
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun i => gaussianPDFReal 0 (v i)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun t => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 (hv i) (s i)).symm

private theorem integral_pi_gaussianReal (v : Fin 3 → ℝ≥0) (hv : ∀ i, v i ≠ 0) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x, g x ∂Measure.pi (fun i => gaussianReal 0 (v i)) =
      ∫ x : Fin 3 → ℝ, (∏ i, gaussianPDFReal 0 (v i) (x i)) * g x := by
  rw [pi_gaussianReal_eq_withDensity v hv,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]

/-- Total variation of the product laws: the three coordinates are changed one at a time. -/
private theorem abs_sub_pi_le (v : Fin 3 → ℝ≥0) (hv : ∀ i, v i ≠ 0) (g : (Fin 3 → ℝ) → ℝ) (hg : Measurable g)
    (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂Measure.pi (fun i => gaussianReal 0 (v i)) - ∫ x, g x ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)|
      ≤ ∑ i, ∫ t, |gaussianPDFReal 0 (v i) t - gaussianPDFReal 0 1 t| := by
  set a : Fin 3 → ℝ → ℝ := fun i => gaussianPDFReal 0 (v i) with ha
  set b : ℝ → ℝ := gaussianPDFReal 0 1 with hb
  set d : Fin 3 → ℝ → ℝ := fun i t => |a i t - b t| with hd
  have ha0 : ∀ i t, 0 ≤ a i t := fun i t => gaussianPDFReal_nonneg _ _ _
  have hb0 : ∀ t, 0 ≤ b t := fun t => gaussianPDFReal_nonneg _ _ _
  have hai : ∀ i, Integrable (a i) := fun i => integrable_gaussianPDFReal _ _
  have hbi : Integrable b := integrable_gaussianPDFReal _ _
  have hdi : ∀ i, Integrable (d i) := fun i => ((hai i).sub hbi).abs
  have ha1 : ∀ i, ∫ t, a i t = 1 := fun i => integral_gaussianPDFReal_eq_one 0 (hv i)
  have hb1 : ∫ t, b t = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hprod : ∀ f : Fin 3 → ℝ → ℝ, (∀ i, Integrable (f i)) →
      Integrable (fun x : Fin 3 → ℝ => ∏ i, f i (x i)) ∧
        ∫ x : Fin 3 → ℝ, ∏ i, f i (x i) = ∏ i, ∫ t, f i t :=
    fun f hf => ⟨Integrable.fintype_prod_dep hf, integral_fintype_prod_volume_eq_prod f⟩
  have hg' : ∀ f : Fin 3 → ℝ → ℝ, (∀ i, Integrable (f i)) →
      Integrable (fun x : Fin 3 → ℝ => (∏ i, f i (x i)) * g x) := fun f hf =>
    (hprod f hf).1.mul_bdd hg.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hg1 x)
  have h1 : ∫ x, g x ∂Measure.pi (fun i => gaussianReal 0 (v i)) = ∫ x : Fin 3 → ℝ, (∏ i, a i (x i)) * g x :=
    integral_pi_gaussianReal v hv g
  have h2 : ∫ x, g x ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 1) = ∫ x : Fin 3 → ℝ, (∏ i, b (x i)) * g x :=
    integral_pi_gaussianReal (fun _ => 1) (fun _ => one_ne_zero) g
  have h0 := hprod ![d 0, a 1, a 2] (fun i => by fin_cases i <;> first | exact hdi _ | exact hai _)
  have h1' := hprod ![b, d 1, a 2] (fun i => by fin_cases i <;> first | exact hbi | exact hdi _ | exact hai _)
  have h2' := hprod ![b, b, d 2] (fun i => by fin_cases i <;> first | exact hbi | exact hdi _)
  have key : ∀ x : Fin 3 → ℝ, ‖(∏ i, a i (x i)) * g x - (∏ i, b (x i)) * g x‖ ≤
      (∏ i, ![d 0, a 1, a 2] i (x i)) + (∏ i, ![b, d 1, a 2] i (x i)) + ∏ i, ![b, b, d 2] i (x i) := by
    intro x
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hg1 x)).trans ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have e : a 0 (x 0) * a 1 (x 1) * a 2 (x 2) - b (x 0) * b (x 1) * b (x 2) =
        (a 0 (x 0) - b (x 0)) * (a 1 (x 1) * a 2 (x 2)) + (b (x 0) * a 2 (x 2)) * (a 1 (x 1) - b (x 1)) +
          (b (x 0) * b (x 1)) * (a 2 (x 2) - b (x 2)) := by ring
    rw [e]
    have e1 : |(a 0 (x 0) - b (x 0)) * (a 1 (x 1) * a 2 (x 2))| = d 0 (x 0) * a 1 (x 1) * a 2 (x 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (ha0 1 (x 1)) (ha0 2 (x 2))), ← mul_assoc]
    have e2 : |b (x 0) * a 2 (x 2) * (a 1 (x 1) - b (x 1))| = b (x 0) * d 1 (x 1) * a 2 (x 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hb0 (x 0)) (ha0 2 (x 2))), mul_right_comm]
    have e3 : |b (x 0) * b (x 1) * (a 2 (x 2) - b (x 2))| = b (x 0) * b (x 1) * d 2 (x 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hb0 (x 0)) (hb0 (x 1)))]
    exact (abs_add_three _ _ _).trans (le_of_eq (by rw [e1, e2, e3]))
  rw [h1, h2, ← integral_sub (hg' a hai) (hg' (fun _ => b) fun _ => hbi), ← Real.norm_eq_abs]
  have hsum := (h0.1.fun_add h1'.1).fun_add h2'.1
  refine (norm_integral_le_of_norm_le hsum (Filter.Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_add (h0.1.fun_add h1'.1) h2'.1, integral_add h0.1 h1'.1, h0.2, h1'.2, h2'.2]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ha1, hb1, one_mul, mul_one]
  rfl

/-! ### Linear images and simultaneous diagonalization -/

private theorem dotProduct_conj_mulVec (A D : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    w ⬝ᵥ ((A * D * Aᵀ) *ᵥ w) = (Aᵀ *ᵥ w) ⬝ᵥ (D *ᵥ (Aᵀ *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private theorem adjoint_toEuclideanCLM (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- A linear image of a product of centred Gaussian laws is the Gaussian law with covariance `A diag(v) Aᵀ`. -/
private theorem map_pi_gaussian (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ≥0) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun z => Matrix.toEuclideanCLM (𝕜 := ℝ) A (toLp 2 z)) =
      gaussianLaw 0 (A * diagonal (fun i => (v i : ℝ)) * Aᵀ) := by
  have hS : (A * diagonal (fun i => (v i : ℝ)) * Aᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial A]
    exact (PosSemidef.diagonal (fun i => (v i).coe_nonneg)).mul_mul_conjTranspose_same A
  unfold gaussianLaw
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set y : R3 := Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ t with hy
  have h1 : charFun ((Measure.pi fun i => gaussianReal 0 (v i)).map
        (fun z => Matrix.toEuclideanCLM (𝕜 := ℝ) A (toLp 2 z))) t =
      charFun ((Measure.pi fun i => gaussianReal 0 (v i)).map (toLp 2)) y := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hy, ← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right]
  have h2 : t.ofLp ⬝ᵥ ((A * diagonal (fun i => (v i : ℝ)) * Aᵀ) *ᵥ t.ofLp) = ∑ i, (v i : ℝ) * y i ^ 2 := by
    have hy' : y.ofLp = Aᵀ *ᵥ t.ofLp := by rw [hy, Matrix.ofLp_toEuclideanCLM]
    rw [dotProduct_conj_mulVec, ← hy']
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, charFun_pi, charFun_multivariateGaussian hS, h2]
  simp only [charFun_gaussianReal, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, Finset.sum_div]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Simultaneous diagonalization of a symmetric and a positive definite matrix. -/
private theorem exists_diagonalization (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) (h1 : S₁.IsSymm) (h2 : S₂.PosDef) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∃ μ : Fin 3 → ℝ, IsUnit A.det ∧ A * 1 * Aᵀ = S₂ ∧ A * diagonal μ * Aᵀ = S₁ := by
  set B : Matrix (Fin 3) (Fin 3) ℝ := CFC.sqrt S₂ with hBdef
  have hBB : B * B = S₂ := CFC.sqrt_mul_sqrt_self S₂ h2.posSemidef.nonneg
  have hBt : Bᵀ = B := by
    have h : star B = B := (CFC.sqrt_nonneg S₂).isSelfAdjoint
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hBdet : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => h2.det_pos.ne' ?_
    rw [← hBB, det_mul, h0, mul_zero]
  set M : Matrix (Fin 3) (Fin 3) ℝ := B⁻¹ * S₁ * B⁻¹ with hMdef
  have hM : M.IsHermitian := by
    have hi : (B⁻¹)ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, hBt]
    change Mᴴ = M
    rw [conjTranspose_eq_transpose_of_trivial, hMdef, transpose_mul, transpose_mul, hi, h1.eq, Matrix.mul_assoc]
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hUdef
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hUdef] at h
  have hspec : U * diagonal hM.eigenvalues * Uᵀ = M := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hUdef, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h.symm
  have hconj : ∀ D, (B * U) * D * (B * U)ᵀ = B * (U * D * Uᵀ) * B := fun D => by
    rw [transpose_mul, hBt]
    simp only [Matrix.mul_assoc]
  refine ⟨B * U, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul]
    refine hBdet.mul (isUnit_of_mul_isUnit_left (y := Uᵀ.det) ?_)
    rw [← det_mul, hUU, det_one]
    exact isUnit_one
  · rw [hconj, Matrix.mul_one, hUU, Matrix.mul_one, hBB]
  · rw [hconj, hspec, hMdef]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul B hBdet, Matrix.mul_one, mul_nonsing_inv_cancel_left B _ hBdet]

private theorem bounds_of_diagonalization {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) {S₁ S₂ A : Matrix (Fin 3) (Fin 3) ℝ}
    {μ : Fin 3 → ℝ} (h1 : IsLoewnerBetween lo hi S₁) (h2 : IsLoewnerBetween lo hi S₂) (hA : IsUnit A.det)
    (e2 : A * 1 * Aᵀ = S₂) (e1 : A * diagonal μ * Aᵀ = S₁) (i : Fin 3) :
    μ i ∈ Set.Icc (lo / hi) (hi / lo) ∧ |μ i - 1| ≤ matOpNorm (S₁ - S₂) / lo := by
  set w : Fin 3 → ℝ := (Aᵀ)⁻¹ *ᵥ Pi.single i 1 with hwdef
  have hw : Aᵀ *ᵥ w = Pi.single i 1 := by
    rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ (by rwa [det_transpose]), one_mulVec]
  have q2 : w ⬝ᵥ (S₂ *ᵥ w) = 1 := by
    rw [← e2, dotProduct_conj_mulVec, hw, one_mulVec]
    simp
  have q1 : w ⬝ᵥ (S₁ *ᵥ w) = μ i := by
    rw [← e1, dotProduct_conj_mulVec, hw, single_dotProduct, mulVec_diagonal]
    simp
  have b1 := h1 w
  have b2 := h2 w
  rw [q1] at b1
  rw [q2] at b2
  have hn0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun j _ => mul_self_nonneg (w j)
  have hn1 : w ⬝ᵥ w ≤ 1 / lo := by
    rw [le_div_iff₀ hlo, mul_comm]
    exact b2.1
  have hn2 : 1 / hi ≤ w ⬝ᵥ w := by
    rw [div_le_iff₀ hhi, mul_comm]
    exact b2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc lo / hi = lo * (1 / hi) := by ring
      _ ≤ lo * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hn2 hlo.le
      _ ≤ μ i := b1.1
  · calc μ i ≤ hi * (w ⬝ᵥ w) := b1.2
      _ ≤ hi * (1 / lo) := mul_le_mul_of_nonneg_left hn1 hhi.le
      _ = hi / lo := by ring
  · have h := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (S₁ - S₂) w
    rw [sub_mulVec, dotProduct_sub, q1, q2] at h
    refine h.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)

/-- `A Aᵀ ⪯ hi` bounds the operator norm of `A` by `√hi`. -/
private theorem norm_sq_apply_le {hi : ℝ} {S A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ ξ, ξ ⬝ᵥ (S *ᵥ ξ) ≤ hi * (ξ ⬝ᵥ ξ))
    (hhi : 0 ≤ hi) (e : A * 1 * Aᵀ = S) (y : R3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 ≤ hi * ‖y‖ ^ 2 := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A with hT
  set x := T y with hx
  have h1 : ‖T.adjoint x‖ ^ 2 ≤ hi * ‖x‖ ^ 2 := by
    have hn : ∀ z : R3, ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := fun z => by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hn, hn, hT, adjoint_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    refine le_of_eq_of_le ?_ (h x.ofLp)
    rw [← e, dotProduct_conj_mulVec, one_mulVec]
  have h2 : ‖x‖ ^ 2 ≤ ‖y‖ * ‖T.adjoint x‖ := by
    have : ⟪x, x⟫ = ⟪y, T.adjoint x⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← hx]
    rw [← real_inner_self_eq_norm_sq, this]
    exact real_inner_le_norm _ _
  have h3 : (‖x‖ ^ 2) ^ 2 ≤ (hi * ‖y‖ ^ 2) * ‖x‖ ^ 2 :=
    calc (‖x‖ ^ 2) ^ 2 ≤ (‖y‖ * ‖T.adjoint x‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      _ = ‖y‖ ^ 2 * ‖T.adjoint x‖ ^ 2 := by ring
      _ ≤ ‖y‖ ^ 2 * (hi * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (hi * ‖y‖ ^ 2) * ‖x‖ ^ 2 := by ring
  rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with h0 | h0
  · rw [← h0]
    positivity
  · rw [sq (‖x‖ ^ 2)] at h3
    exact le_of_mul_le_mul_right h3 h0

/-! ### The lemma -/

theorem proof : QD.M16Gaussian.Stmt := by
  intro lo hi hlo hlohi
  have hhi : 0 < hi := lt_of_lt_of_le hlo hlohi
  obtain ⟨K, hK0, hK⟩ := exists_pdf_bound (m := lo / hi) (M := hi / lo) (by positivity)
    ((div_le_one hhi).2 hlohi) ((one_le_div hlo).2 hlohi)
  set P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 => gaussianReal 0 1) with hP
  set K₂ : ℝ := ∫ z, ∑ i, z i ^ 2 ∂P with hK₂
  have hK₂0 : 0 ≤ K₂ := integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hK₂i : Integrable (fun z : Fin 3 → ℝ => ∑ i, z i ^ 2) P := by
    refine integrable_finsetSum _ fun i _ => ?_
    have h : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact integrable_comp_eval (μ := fun _ : Fin 3 => gaussianReal 0 1) (i := i) h
  refine ⟨3 * K / lo + Real.sqrt (2 * hi * K₂) / lo, fun S₁ S₂ hs1 hb1 hs2 hb2 u hu => ?_⟩
  have hS₂ : S₂.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · change S₂ᴴ = S₂
      rw [conjTranspose_eq_transpose_of_trivial, hs2.eq]
    · rw [star_trivial]
      refine lt_of_lt_of_le (mul_pos hlo ?_) (hb2 x).1
      exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (x j))
        (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
  obtain ⟨A, μ, hA, e2, e1⟩ := exists_diagonalization S₁ S₂ hs1 hS₂
  have hμ := bounds_of_diagonalization hlo hhi hb1 hb2 hA e2 e1
  have hμ0 : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le (div_pos hlo hhi) (hμ i).1.1
  set δ : ℝ := matOpNorm (S₁ - S₂) / lo with hδ
  have hN : 0 ≤ matOpNorm (S₁ - S₂) := norm_nonneg _
  have hδ0 : 0 ≤ δ := div_nonneg hN hlo.le
  set v : Fin 3 → ℝ≥0 := fun i => (μ i).toNNReal with hvdef
  have hvμ : (fun i => (v i : ℝ)) = μ := funext fun i => Real.coe_toNNReal _ (hμ0 i).le
  have hv : ∀ i, v i ≠ 0 := fun i => (Real.toNNReal_pos.2 (hμ0 i)).ne'
  have hcov : ∀ D S : Matrix (Fin 3) (Fin 3) ℝ, A * D * Aᵀ = S →
      (Real.sqrt (2 * u) • A) * D * (Real.sqrt (2 * u) • A)ᵀ = (2 * u) • S := by
    intro D S h
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (by positivity), h]
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Real.sqrt (2 * u) • A) with hT
  have law2 : P.map (fun z => T (toLp 2 z)) = gaussianLaw 0 ((2 * u) • S₂) := by
    rw [hP, hT, map_pi_gaussian (Real.sqrt (2 * u) • A) (fun _ => 1)]
    simp only [NNReal.coe_one, diagonal_one]
    rw [hcov 1 S₂ e2]
  have law1 : (Measure.pi fun i => gaussianReal 0 (v i)).map (fun z => T (toLp 2 z)) =
      gaussianLaw 0 ((2 * u) • S₁) := by
    rw [hT, map_pi_gaussian, hvμ, hcov _ S₁ e1]
  constructor
  · intro f hf hf1
    have hg : Measurable (fun z : Fin 3 → ℝ => f (T (toLp 2 z))) := hf.comp (by fun_prop)
    rw [← law1, ← law2, integral_map (by fun_prop) hf.aestronglyMeasurable,
      integral_map (by fun_prop) hf.aestronglyMeasurable]
    refine (abs_sub_pi_le v hv _ hg fun z => hf1 _).trans ?_
    have hterm : ∀ i, ∫ t, |gaussianPDFReal 0 (v i) t - gaussianPDFReal 0 1 t| ≤ K * δ := by
      intro i
      have e : (v i : ℝ) = μ i := congrFun hvμ i
      refine (hK (v i) (e ▸ (hμ i).1)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [e]
      exact (hμ i).2
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
    rw [hδ]
    push_cast
    ring
  · set s : Fin 3 → ℝ := fun i => Real.sqrt (μ i) with hs
    set X : (Fin 3 → ℝ) → R3 := fun z => T (toLp 2 (diagonal s *ᵥ z)) with hX
    set Y : (Fin 3 → ℝ) → R3 := fun z => T (toLp 2 z) with hY
    have hXm : Measurable X := by
      have : Continuous X := by
        rw [hX]
        exact T.continuous.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))
      exact this.measurable
    have hYm : Measurable Y := by fun_prop
    have lawX : P.map X = gaussianLaw 0 ((2 * u) • S₁) := by
      have e : X = fun z => Matrix.toEuclideanCLM (𝕜 := ℝ) (Real.sqrt (2 * u) • A * diagonal s) (toLp 2 z) := by
        funext z
        simp only [hX, hT, map_mul, mul_apply_eq_comp, Matrix.toEuclideanCLM_toLp]
      rw [e, hP, map_pi_gaussian _ (fun _ => 1)]
      simp only [NNReal.coe_one, diagonal_one, Matrix.mul_one]
      have hss : diagonal s * diagonal s = diagonal μ := by
        rw [diagonal_mul_diagonal]
        exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hμ0 i).le)
      have hA' : ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
          B * diagonal s * (B * diagonal s)ᵀ = B * diagonal μ * Bᵀ := fun B => by
        rw [transpose_mul, diagonal_transpose, ← hss]
        simp only [Matrix.mul_assoc]
      rw [hA', hcov _ S₁ e1]
    have hpair : Measurable (fun z => (X z, Y z)) := hXm.prodMk hYm
    have hdist : ∀ z : Fin 3 → ℝ, ‖X z - Y z‖ ^ 2 ≤ (2 * u * hi * δ ^ 2) * ∑ i, z i ^ 2 := by
      intro z
      have e : X z - Y z = Real.sqrt (2 * u) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) A (toLp 2 (diagonal s *ᵥ z - z)) := by
        simp only [hX, hY, hT, map_smul, _root_.smul_apply, WithLp.toLp_sub, map_sub, smul_sub]
      have hw : ‖toLp 2 (diagonal s *ᵥ z - z)‖ ^ 2 ≤ δ ^ 2 * ∑ i, z i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsi : |s i - 1| ≤ δ := by
          refine le_trans ?_ (hμ i).2
          have h0 : 0 ≤ s i := Real.sqrt_nonneg _
          have hfac : μ i - 1 = (s i - 1) * (s i + 1) := by
            have : s i * s i = μ i := Real.mul_self_sqrt (hμ0 i).le
            rw [← this]
            ring
          rw [hfac, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by positivity)]; linarith)
        have h2 : (s i - 1) ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 hsi).1 (abs_le.1 hsi).2
        have e' : (diagonal s *ᵥ z - z) i = (s i - 1) * z i := by
          rw [Pi.sub_apply, mulVec_diagonal]
          ring
        rw [PiLp.toLp_apply, e', mul_pow]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      calc (2 * u) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (toLp 2 (diagonal s *ᵥ z - z))‖ ^ 2
          ≤ (2 * u) * (hi * (δ ^ 2 * ∑ i, z i ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (norm_sq_apply_le (fun ξ => (hb2 ξ).2) hhi.le e2 _).trans
              (mul_le_mul_of_nonneg_left hw hhi.le)
        _ = (2 * u * hi * δ ^ 2) * ∑ i, z i ^ 2 := by ring
    have hint : Integrable (fun z => ‖X z - Y z‖ ^ 2) P := by
      refine (hK₂i.const_mul (2 * u * hi * δ ^ 2)).mono' ((hXm.sub hYm).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdist z
    have hsq : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) := by fun_prop
    refine ⟨P.map (fun z => (X z, Y z)), ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hpair]
      exact lawX
    · rw [Measure.map_map measurable_snd hpair]
      exact law2
    · exact (integrable_map_measure hsq.aestronglyMeasurable hpair.aemeasurable).2 hint
    · rw [integral_map hpair.aemeasurable hsq.aestronglyMeasurable]
      refine (integral_mono hint (hK₂i.const_mul _) hdist).trans ?_
      rw [integral_const_mul, ← hK₂]
      have hr : Real.sqrt (2 * hi * K₂) ^ 2 = 2 * hi * K₂ := Real.sq_sqrt (by positivity)
      have hle : Real.sqrt (2 * hi * K₂) * δ ≤ (3 * K / lo + Real.sqrt (2 * hi * K₂) / lo) * matOpNorm (S₁ - S₂) := by
        rw [add_mul]
        refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
        rw [hδ]
        ring
      calc 2 * u * hi * δ ^ 2 * K₂ = u * (Real.sqrt (2 * hi * K₂) * δ) ^ 2 := by
            rw [mul_pow, hr]
            ring
        _ ≤ u * ((3 * K / lo + Real.sqrt (2 * hi * K₂) / lo) * matOpNorm (S₁ - S₂)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) hu
        _ = ((3 * K / lo + Real.sqrt (2 * hi * K₂) / lo) * Real.sqrt u * matOpNorm (S₁ - S₂)) ^ 2 := by
            conv_lhs => rw [← Real.sq_sqrt hu]
            ring

end QD.M16Gaussian
