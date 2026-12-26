module

public import QD.Statements.M14.GaussBallClaim
public import QD.Lib.PiDomination
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Matrix.Order

/-!
# Proof of claim `GaussBallClaim` (19.3), proof of Lemma 19.6

"By projection onto those directions and the density bound." Characteristic functions show that the image of the standard circular
Gaussian under a matrix `A` depends only on `A Aᴴ`. So the projection `Vᴴ R g` has the law of `B g'`, with `B` the square root of
`Vᴴ Σ V ⪰ v` and `g'` standard on `ℂ^k`. The ball `|B g' - Vᴴ w| ≤ u` lies in a ball of radius `u / √v`, the density of `g'` is at
most `π^{-k}`, and a complex ball of radius `r` has volume `π^k r^{2k} / k!`.
-/

public section

open MeasureTheory ProbabilityTheory Complex WithLp
open scoped Matrix ComplexOrder ENNReal NNReal InnerProductSpace MatrixOrder

namespace QD.GaussBallClaim

/-- The standard circular complex Gaussian on `ℂ`, as in the statement. -/
noncomputable def circ : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I

lemma circ_eq_map_symm :
    circ = ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map Complex.measurableEquivRealProd.symm := by
  unfold circ
  congr 1
  funext q
  exact (Complex.mk_eq_add_mul_I _ _).symm

instance circ.instIsProbabilityMeasure : IsProbabilityMeasure circ := by
  rw [circ_eq_map_symm]
  infer_instance

lemma charFun_circ (z : ℂ) : charFun circ z = cexp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 4) := by
  have hm : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I := by fun_prop
  rw [charFun_apply, circ, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ q : ℝ × ℝ, cexp ((⟪(q.1 : ℂ) + (q.2 : ℂ) * I, z⟫_ℝ : ℂ) * I) =
      cexp ((z.re : ℂ) * (q.1 : ℂ) * I) * cexp ((z.im : ℂ) * (q.2 : ℂ) * I) := by
    intro q
    rw [← Complex.exp_add, Complex.inner]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : ℝ => cexp ((z.re : ℂ) * (x : ℂ) * I)) (fun y : ℝ => cexp ((z.im : ℂ) * (y : ℂ) * I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add,
    Complex.sq_norm, Complex.normSq_apply]
  congr 1
  push_cast
  ring

/-- The standard circular complex Gaussian vector. -/
noncomputable def circVec (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ => circ

instance circVec.instIsProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (circVec n) := by
  unfold circVec
  infer_instance

lemma charFun_circVec {n : ℕ} (t : EuclideanSpace ℂ (Fin n)) :
    charFun ((circVec n).map (toLp 2)) t = cexp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 4) := by
  rw [circVec, charFun_pi]
  simp_rw [charFun_circ]
  rw [← Complex.exp_sum, EuclideanSpace.norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]

variable {m n k : ℕ}

/-- The adjoint of a matrix for the Euclidean inner product. -/
lemma inner_mulVec (A : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) (t : Fin k → ℂ) :
    ⟪toLp 2 (A *ᵥ x), toLp 2 t⟫_ℂ = ⟪toLp 2 x, toLp 2 (Aᴴ *ᵥ t)⟫_ℂ := by
  simp only [EuclideanSpace.inner_toLp_toLp]
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

lemma norm_sq_eq_re_inner (x : Fin n → ℂ) : ‖toLp 2 x‖ ^ 2 = (⟪toLp 2 x, toLp 2 x⟫_ℂ).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) (toLp 2 x)).symm

lemma norm_conjTranspose_mulVec_sq (A : Matrix (Fin k) (Fin n) ℂ) (t : Fin k → ℂ) :
    ‖toLp 2 (Aᴴ *ᵥ t)‖ ^ 2 = (⟪toLp 2 ((A * Aᴴ) *ᵥ t), toLp 2 t⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner, ← inner_mulVec, Matrix.mulVec_mulVec]

lemma real_inner_eq_re (x y : EuclideanSpace ℂ (Fin n)) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.inner, RCLike.inner_apply]

lemma charFun_map_mulVec (A : Matrix (Fin k) (Fin n) ℂ) (t : EuclideanSpace ℂ (Fin k)) :
    charFun (((circVec n).map (A *ᵥ ·)).map (toLp 2)) t =
      cexp (-((‖toLp 2 (Aᴴ *ᵥ ofLp t)‖ ^ 2 : ℝ) : ℂ) / 4) := by
  have hA : Measurable fun x : Fin n → ℂ => A *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  rw [← charFun_circVec, charFun_apply, charFun_apply, Measure.map_map (WithLp.measurable_toLp 2 _) hA,
    integral_map ((WithLp.measurable_toLp 2 _).comp hA).aemeasurable (by fun_prop),
    integral_map (WithLp.measurable_toLp 2 _).aemeasurable (by fun_prop)]
  congr 1
  funext x
  rw [Function.comp_apply, real_inner_eq_re, real_inner_eq_re, ← inner_mulVec, toLp_ofLp]

/-- The image of the standard circular Gaussian under a matrix `A` depends only on `A Aᴴ`. -/
lemma map_mulVec_circVec_eq (A : Matrix (Fin k) (Fin n) ℂ) (B : Matrix (Fin k) (Fin m) ℂ) (h : A * Aᴴ = B * Bᴴ) :
    (circVec n).map (A *ᵥ ·) = (circVec m).map (B *ᵥ ·) := by
  refine (MeasurableEquiv.toLp 2 (Fin k → ℂ)).map_measurableEquiv_injective ?_
  rw [MeasurableEquiv.coe_toLp]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mulVec, charFun_map_mulVec, norm_conjTranspose_mulVec_sq, norm_conjTranspose_mulVec_sq, h]

lemma circ_le_smul_volume : circ ≤ (Real.pi⁻¹).toNNReal • (volume : Measure ℂ) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  set c : ℝ≥0 := (√(2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)))⁻¹.toNNReal with hc
  have h1 := QD.Lib.PiDomination.gaussianReal_le_peak_smul_volume 0 hv
  have h2 : (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) ≤ (c * c) • (volume : Measure (ℝ × ℝ)) := by
    refine (Measure.prod_mono h1 h1).trans_eq ?_
    rw [← hc, Measure.volume_eq_prod, mul_smul]
    change ((c : ℝ≥0∞) • (volume : Measure ℝ)).prod ((c : ℝ≥0∞) • (volume : Measure ℝ)) =
      (c : ℝ≥0∞) • (c : ℝ≥0∞) • (volume : Measure ℝ).prod volume
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
  have hcc : c * c = (Real.pi⁻¹).toNNReal := by
    have e : 2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by
      push_cast
      ring
    rw [hc, e, ← Real.toNNReal_mul (by positivity), ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  rw [circ_eq_map_symm, ← hcc]
  refine (Measure.map_mono h2 Complex.measurableEquivRealProd.symm.measurable).trans_eq ?_
  rw [Measure.map_smul _ Complex.measurableEquivRealProd.symm.measurable.aemeasurable,
    (Complex.volume_preserving_equiv_real_prod.symm _).map_eq]

lemma circVec_le_smul_volume (k : ℕ) : circVec k ≤ ENNReal.ofReal (Real.pi⁻¹ ^ k) • volume := by
  refine (QD.Lib.PiDomination.pi_le_prod_smul_pi fun _ : Fin k => circ_le_smul_volume).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity), volume_pi]
  rfl

lemma vecNorm2_eq_norm (x : Fin n → ℂ) : vecNorm2 x = ‖toLp 2 x‖ :=
  (EuclideanSpace.norm_eq (toLp 2 x)).symm

/-- The volume of a ball of `ℂ^k`. -/
lemma volume_vecNorm2_ball (hk : 1 ≤ k) (c : Fin k → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : Fin k → ℂ | vecNorm2 (x - c) ≤ r} = ENNReal.ofReal (r ^ (2 * k) * (Real.pi ^ k / k.factorial)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  have h : {x : Fin k → ℂ | vecNorm2 (x - c) ≤ r} =
      (fun x => x - c) ⁻¹' {x : Fin k → ℂ | (∑ i, ‖x i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, vecNorm2, Real.sqrt_eq_rpow, Real.rpow_two]
  have h2 : Real.Gamma (2 / 2 + 1) = 1 := by
    norm_num
  have h3 : Real.Gamma (2 * (k : ℝ) / 2 + 1) = k.factorial := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    ring
  rw [h]
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right, Complex.volume_sum_rpow_le (Fin k) one_le_two, Fintype.card_fin, h2, h3, mul_one,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]

/-- The co-isometry `Vᴴ` of an isometry `V` does not increase the Euclidean norm. -/
lemma vecNorm2_conjTranspose_mulVec_le (V : Matrix (Fin n) (Fin k) ℂ) (hV : Vᴴ * V = 1) (x : Fin n → ℂ) :
    vecNorm2 (Vᴴ *ᵥ x) ≤ vecNorm2 x := by
  rw [vecNorm2_eq_norm, vecNorm2_eq_norm]
  set a := Vᴴ *ᵥ x with ha
  have hVa : ‖toLp 2 (V *ᵥ a)‖ = ‖toLp 2 a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq_re_inner, norm_sq_eq_re_inner, inner_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have h : ‖toLp 2 a‖ ^ 2 ≤ ‖toLp 2 x‖ * ‖toLp 2 a‖ := by
    have e : ⟪toLp 2 a, toLp 2 a⟫_ℂ = ⟪toLp 2 x, toLp 2 (V *ᵥ a)⟫_ℂ := by
      conv_lhs => arg 2; rw [ha]
      rw [inner_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [norm_sq_eq_re_inner, e, ← hVa]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (toLp 2 a)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

/-- A square root of a matrix `T ⪰ v > 0`: invertible, and it stretches every vector by at least `√v`. -/
lemma exists_sqrt_of_le (T : Matrix (Fin k) (Fin k) ℂ) {v : ℝ} (hv : 0 < v) (hT : (T - (v : ℂ) • 1).PosSemidef) :
    ∃ B : Matrix (Fin k) (Fin k) ℂ, B * Bᴴ = T ∧ IsUnit B ∧ ∀ x, √v * vecNorm2 x ≤ vecNorm2 (B *ᵥ x) := by
  have hpd : T.PosDef := by
    have h := Matrix.PosDef.posSemidef_add hT ((Matrix.PosDef.one (n := Fin k) (R := ℂ)).smul
      (show (0 : ℂ) < (v : ℂ) by exact_mod_cast hv))
    rwa [sub_add_cancel] at h
  have h0 : (0 : Matrix (Fin k) (Fin k) ℂ) ≤ T := Matrix.nonneg_iff_posSemidef.2 hpd.posSemidef
  set B := CFC.sqrt T with hB
  have hBB : B * B = T := CFC.sqrt_mul_sqrt_self T h0
  have hBh : Bᴴ = B := (CFC.sqrt_nonneg T).isSelfAdjoint
  refine ⟨B, by rw [hBh, hBB], ?_, fun x => ?_⟩
  · have h : IsUnit (B * B) := hBB.symm ▸ hpd.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 h.1
  · rw [vecNorm2_eq_norm, vecNorm2_eq_norm]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    have h1 : ‖toLp 2 (B *ᵥ x)‖ ^ 2 = (⟪toLp 2 x, toLp 2 (T *ᵥ x)⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner, inner_mulVec, Matrix.mulVec_mulVec, hBh, hBB]
    have h2 := hT.re_dotProduct_nonneg x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, map_sub] at h2
    have h3 : (⟪toLp 2 x, toLp 2 (T *ᵥ x)⟫_ℂ) = star x ⬝ᵥ (T *ᵥ x) := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    have h4 : (⟪toLp 2 x, toLp 2 x⟫_ℂ) = star x ⬝ᵥ x := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rw [mul_pow, Real.sq_sqrt hv.le, h1, h3, norm_sq_eq_re_inner, h4]
    rw [smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul] at h2
    linarith

/-- The small-ball bound for `R g`. -/
lemma map_mulVec_ball_le (Cov R : Matrix (Fin n) (Fin n) ℂ) (hR : R * Rᴴ = Cov) (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v)
    (V : Matrix (Fin n) (Fin k) ℂ) (hV : Vᴴ * V = 1) (hC : (Vᴴ * Cov * V - (v : ℂ) • 1).PosSemidef)
    (w : Fin n → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (circVec n).map (R *ᵥ ·) {z | vecNorm2 (z - w) ≤ u} ≤ ENNReal.ofReal ((u ^ 2 / v) ^ k / k.factorial) := by
  obtain ⟨B, hBB, hBu, hBv⟩ := exists_sqrt_of_le _ hv hC
  have hmul : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ), Measurable fun x : Fin q → ℂ => A *ᵥ x := fun A =>
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hball : ∀ {p : ℕ} (c : Fin p → ℂ), MeasurableSet {y : Fin p → ℂ | vecNorm2 (y - c) ≤ u} := fun c =>
    (isClosed_le (by unfold vecNorm2; fun_prop) continuous_const).measurableSet
  have hAA : (Vᴴ * R) * (Vᴴ * R)ᴴ = B * Bᴴ := by
    rw [hBB, ← hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  set c : Fin k → ℂ := B⁻¹ *ᵥ (Vᴴ *ᵥ w) with hc
  have hBc : B *ᵥ c = Vᴴ *ᵥ w := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu), Matrix.one_mulVec]
  have hr : 0 ≤ u / √v := by positivity
  have hstep : (circVec n).map (R *ᵥ ·) {z | vecNorm2 (z - w) ≤ u} ≤ circVec k {x | vecNorm2 (x - c) ≤ u / √v} := by
    calc (circVec n).map (R *ᵥ ·) {z | vecNorm2 (z - w) ≤ u}
        ≤ (circVec n).map (R *ᵥ ·) ((Vᴴ *ᵥ ·) ⁻¹' {y | vecNorm2 (y - Vᴴ *ᵥ w) ≤ u}) := by
          refine measure_mono fun z hz => ?_
          rw [Set.mem_preimage, Set.mem_ofPred_eq, ← Matrix.mulVec_sub]
          exact (vecNorm2_conjTranspose_mulVec_le V hV _).trans hz
      _ = (circVec n).map ((Vᴴ * R) *ᵥ ·) {y | vecNorm2 (y - Vᴴ *ᵥ w) ≤ u} := by
          rw [← Measure.map_apply (hmul _) (hball _), Measure.map_map (hmul _) (hmul _)]
          simp only [Function.comp_def, Matrix.mulVec_mulVec]
      _ = circVec k ((B *ᵥ ·) ⁻¹' {y | vecNorm2 (y - Vᴴ *ᵥ w) ≤ u}) := by
          rw [map_mulVec_circVec_eq _ B hAA, Measure.map_apply (hmul _) (hball _)]
      _ ≤ circVec k {x | vecNorm2 (x - c) ≤ u / √v} := by
          refine measure_mono fun x hx => ?_
          rw [Set.mem_ofPred_eq, le_div_iff₀' (Real.sqrt_pos.2 hv)]
          refine (hBv _).trans ?_
          rwa [Matrix.mulVec_sub, hBc]
  refine hstep.trans ((circVec_le_smul_volume k _).trans (le_of_eq ?_))
  rw [Measure.smul_apply, smul_eq_mul, volume_vecNorm2_ball hk c hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (u / √v) ^ (2 * k) = (u ^ 2 / v) ^ k := by
    rw [pow_mul, div_pow, Real.sq_sqrt hv.le]
  have h2 : Real.pi⁻¹ ^ k * Real.pi ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ Real.pi_ne_zero, one_pow]
  rw [h1]
  calc Real.pi⁻¹ ^ k * ((u ^ 2 / v) ^ k * (Real.pi ^ k / k.factorial))
      = (Real.pi⁻¹ ^ k * Real.pi ^ k) * ((u ^ 2 / v) ^ k / k.factorial) := by ring
    _ = (u ^ 2 / v) ^ k / k.factorial := by rw [h2, one_mul]

theorem proof : QD.GaussBallClaim.Stmt := by
  intro n k Cov R v hR hk hv ⟨V, hV, hC⟩ w u hu g₁ law pr
  obtain ⟨har1, har2⟩ := QD.Lib.PiDomination.ball_bound_arith hk hv u
  refine ⟨?_, har1 ▸ har2⟩
  rw [har1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (map_mulVec_ball_le Cov R hR hk hv V hV hC w hu)

end QD.GaussBallClaim
