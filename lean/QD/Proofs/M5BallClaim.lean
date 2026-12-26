module

public import QD.Statements.M5.M5BallClaim
public import QD.Lib.EigCount
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Proof of `QD.M5BallClaim.Stmt` (`M5BallClaim`, (9.29))

§9.7. Diagonalize `Cov`; the unitary invariance of the circular Gaussian reduces the event to a ball
for the `q` coordinates of the eigenvalues `≥ σ²`. On those `2q` real coordinates the Gaussian density is at most `(2π)^{-q}`,
and the volume of the ball gives the bound.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5BallClaim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product measure whose factors are at most `c` times Lebesgue measure is at most `c^n` times Lebesgue measure. -/
lemma pi_le_pow_mul_volume {κ : Type*} [Fintype κ] (ν : Measure ℝ) [SigmaFinite ν] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ν ≤ c • volume) {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    Measure.pi (fun _ : κ => ν) s ≤ c ^ Fintype.card κ * volume s := by
  have : SigmaFinite (c • (volume : Measure ℝ)) := by
    rw [← ENNReal.coe_toNNReal hc]
    exact inferInstanceAs (SigmaFinite (c.toNNReal • (volume : Measure ℝ)))
  have h1 : (Measure.pi fun _ : κ => ν).toOuterMeasure ≤
      OuterMeasure.pi fun _ : κ => (c • (volume : Measure ℝ)).toOuterMeasure := by
    refine OuterMeasure.le_pi.2 fun t _ => ?_
    change Measure.pi (fun _ : κ => ν) (Set.univ.pi t) ≤ ∏ i, (c • (volume : Measure ℝ)) (t i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => hν (t i)
  have h2 : (Measure.pi fun _ : κ => c • (volume : Measure ℝ)) = c ^ Fintype.card κ • volume := by
    refine Measure.pi_eq fun t _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul, volume_pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  have h3 : (Measure.pi fun _ : κ => c • (volume : Measure ℝ)) s =
      OuterMeasure.pi (fun _ : κ => (c • (volume : Measure ℝ)).toOuterMeasure) s := by
    rw [Measure.pi, toMeasure_apply _ _ hs]
  calc Measure.pi (fun _ : κ => ν) s ≤ (Measure.pi fun _ : κ => c • (volume : Measure ℝ)) s := h3 ▸ h1 s
    _ = c ^ Fintype.card κ * volume s := by rw [h2, Measure.smul_apply, smul_eq_mul]

lemma gaussianReal_le_smul_volume : gaussianReal 0 1 ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ • volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := sq_nonneg x
  linarith

/-- The Gaussian probability of the ball of radius `√2 r` on the real and imaginary parts of the coordinates `S`. -/
lemma pi_gaussian_ball_le (S : Finset ι) (hS : 1 ≤ S.card) {r : ℝ} (hr : 0 ≤ r) :
    Measure.pi (fun _ : ι × Bool => gaussianReal 0 1) {g | ∑ i ∈ S, (g (i, false) ^ 2 + g (i, true) ^ 2) ≤ 2 * r ^ 2} ≤
      ENNReal.ofReal (r ^ (2 * S.card) / S.card.factorial) := by
  classical
  set T : Finset (ι × Bool) := S ×ˢ Finset.univ with hT
  have hcard : Fintype.card T = 2 * S.card := by
    rw [Fintype.card_coe, hT, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  set A : Set (T → ℝ) := {y | ∑ p, y p ^ 2 ≤ 2 * r ^ 2} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hset : {g : ι × Bool → ℝ | ∑ i ∈ S, (g (i, false) ^ 2 + g (i, true) ^ 2) ≤ 2 * r ^ 2} =
      (fun g (p : T) => g p) ⁻¹' A := by
    ext g
    have : ∑ p : T, g p ^ 2 = ∑ i ∈ S, (g (i, false) ^ 2 + g (i, true) ^ 2) := by
      rw [Finset.sum_coe_sort T fun p => g p ^ 2, hT, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]
    simp only [hA, Set.mem_ofPred_eq, Set.mem_preimage, this]
  have hmarg : Measure.pi (fun _ : ι × Bool => gaussianReal 0 1) ((fun g (p : T) => g p) ⁻¹' A) =
      Measure.pi (fun _ : T => gaussianReal 0 1) A := by
    have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι × Bool => gaussianReal 0 1) (· ∈ T)).measure_preimage
      (s := A ×ˢ Set.univ) (hAm.prod MeasurableSet.univ).nullMeasurableSet
    rw [Measure.prod_prod, measure_univ, mul_one] at h
    have e : (fun g (p : T) => g p) ⁻¹' A =
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Bool => ℝ) (· ∈ T) ⁻¹' A ×ˢ Set.univ := by
      ext g
      exact ⟨fun hg => ⟨hg, trivial⟩, fun hg => hg.1⟩
    rw [e]
    convert h
  have hball : volume A = ENNReal.ofReal (√2 * r) ^ (2 * S.card) *
      ENNReal.ofReal (√Real.pi ^ (2 * S.card) / Real.Gamma ((2 * S.card : ℕ) / 2 + 1)) := by
    have : Nonempty T := Fintype.card_pos_iff.1 (by omega)
    have h := (PiLp.volume_preserving_toLp T).measure_preimage
      (s := Metric.closedBall (0 : EuclideanSpace ℝ T) (√2 * r)) measurableSet_closedBall.nullMeasurableSet
    rw [EuclideanSpace.volume_closedBall, hcard] at h
    rw [← h]
    congr 1
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ √2 * r), EuclideanSpace.real_norm_sq_eq, mul_pow,
      Real.sq_sqrt zero_le_two]
    rfl
  rw [hset, hmarg]
  refine (pi_le_pow_mul_volume _ ENNReal.ofReal_ne_top gaussianReal_le_smul_volume hAm).trans (le_of_eq ?_)
  have hG : Real.Gamma ((2 * S.card : ℕ) / 2 + 1) = S.card.factorial := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  rw [hcard, hball, hG, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : (√(2 * Real.pi))⁻¹ * (√2 * r) * √Real.pi = r := by
    rw [Real.sqrt_mul zero_le_two]
    have h3 : √2 ≠ 0 := by positivity
    have h4 : √Real.pi ≠ 0 := by positivity
    field_simp
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_pow, ← mul_pow, ← mul_assoc, h2]

/-- A unitary matrix as a linear isometry of `ℂ^ι`. -/
noncomputable def unitaryIso (W : Matrix.unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (W : Matrix ι ι ℂ), Unitary.map_mem _ W.2⟩

lemma unitaryIso_apply (W : Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    unitaryIso W x = WithLp.toLp 2 ((W : Matrix ι ι ℂ) *ᵥ WithLp.ofLp x) := by
  rw [← Matrix.toEuclideanCLM_toLp (𝕜 := ℂ)]
  rfl

/-- The real and imaginary parts, as a real linear isometry `ℝ^{ι × Bool} ≃ ℂ^ι`. -/
noncomputable def realParts (ι : Type*) [Fintype ι] : EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun g := WithLp.toLp 2 fun i => ⟨g (i, false), g (i, true)⟩
  invFun z := WithLp.toLp 2 fun p => if p.2 = true then (z p.1).im else (z p.1).re
  map_add' g h := by
    ext i
    apply Complex.ext <;> simp
  map_smul' c g := by
    ext i
    apply Complex.ext <;> simp
  left_inv g := by
    ext ⟨i, b⟩
    cases b <;> rfl
  right_inv z := by
    ext i
    rfl
  norm_map' g := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(⟨g (i, false), g (i, true)⟩ : ℂ)‖ ^ 2 = _
    rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_mk]
    ring

omit [DecidableEq ι] in
/-- Unitary invariance: the real and imaginary parts of the rotated vector have the law of those of the vector. -/
lemma map_unitaryIso_realParts (f : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) {s : Set (EuclideanSpace ℂ ι)}
    (hs : MeasurableSet s) :
    Measure.pi (fun _ : ι × Bool => gaussianReal 0 1) {g | f (realParts ι (WithLp.toLp 2 g)) ∈ s} =
      Measure.pi (fun _ : ι × Bool => gaussianReal 0 1) {g | realParts ι (WithLp.toLp 2 g) ∈ s} := by
  have hm : Measurable fun g : ι × Bool → ℝ => realParts ι (WithLp.toLp 2 g) :=
    (realParts ι).continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  have h1 : (Measure.pi fun _ : ι × Bool => gaussianReal 0 1).map (fun g => realParts ι (WithLp.toLp 2 g)) =
      stdGaussian (EuclideanSpace ℂ ι) := by
    rw [← stdGaussian_map (realParts ι), ← map_pi_eq_stdGaussian,
      Measure.map_map (realParts ι).continuous.measurable (WithLp.measurable_toLp 2 _)]
    rfl
  have h2 : (stdGaussian (EuclideanSpace ℂ ι)).map f = stdGaussian (EuclideanSpace ℂ ι) :=
    stdGaussian_map ({ f.toLinearEquiv.restrictScalars ℝ with norm_map' := f.norm_map } :
      EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι)
  have hf : Measurable f := f.continuous.measurable
  have h3 := congrArg (fun m : Measure (EuclideanSpace ℂ ι) => m s) h2
  rw [Measure.map_apply hf hs, ← h1, Measure.map_apply hm (hf hs), Measure.map_apply hm hs] at h3
  exact h3

/-- The paper's arithmetic: the volume bound and Stirling's inequality `q^q / q! ≤ e^q`. -/
lemma ball_arith {q : ℕ} (hq : 1 ≤ q) {σ ε : ℝ} (hσ : 0 < σ) :
    (Real.pi * σ ^ 2) ^ (-(q : ℤ)) * (Real.pi ^ q * ε ^ (2 * q) / q.factorial) = (ε / σ) ^ (2 * q) / q.factorial ∧
      (ε / σ) ^ (2 * q) / q.factorial ≤ (Real.exp 1 * ε ^ 2 / (q * σ ^ 2)) ^ q := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rw [zpow_neg, zpow_natCast, mul_pow, div_pow, pow_mul σ, pow_mul ε]
    field_simp
  · have h := Real.pow_div_factorial_le_exp (q : ℝ) hq0.le q
    have hx : 0 ≤ (ε ^ 2 / (q * σ ^ 2)) ^ q := by positivity
    have h' := mul_le_mul_of_nonneg_left h hx
    have h1 : (ε ^ 2 / (q * σ ^ 2)) ^ q * ((q : ℝ) ^ q / q.factorial) = (ε / σ) ^ (2 * q) / q.factorial := by
      rw [← mul_div_assoc, ← mul_pow, pow_mul, div_pow ε]
      congr 2
      field_simp
    have h2 : (ε ^ 2 / (q * σ ^ 2)) ^ q * Real.exp q = (Real.exp 1 * ε ^ 2 / (q * σ ^ 2)) ^ q := by
      rw [← Real.exp_one_pow q, ← mul_pow]
      congr 1
      ring
    rwa [h1, h2] at h'

theorem proof : QD.M5BallClaim.Stmt := by
  intro ι _ _ Cov hCov q σ ε hq hσ hcount hε
  have hA : Cov.IsHermitian := hCov.1
  obtain ⟨har1, har2⟩ := ball_arith hq hσ (ε := ε)
  refine ⟨?_, har1 ▸ har2⟩
  rw [har1]
  obtain ⟨S, hS, hSq⟩ := Finset.exists_subset_card_eq (hcount.trans (QD.Lib.EigCount.eigCountAtLeast_le_card_filter hA _))
  have hlam : ∀ i ∈ S, σ ^ 2 ≤ hA.eigenvalues i := fun i hi => (Finset.mem_filter.1 (hS hi)).2
  set U := hA.eigenvectorUnitary with hU
  set d : ι → ℂ := fun i => (√(hA.eigenvalues i) : ℂ) with hd
  have hsqrt : cfc Real.sqrt Cov = (U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ) := by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  set r : ℝ := ε / σ with hr
  have hr0 : 0 ≤ r := by positivity
  set s : Set (EuclideanSpace ℂ ι) := {z | ∑ i ∈ S, ‖z i‖ ^ 2 ≤ 2 * r ^ 2} with hs
  have hsm : MeasurableSet s := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    exact continuous_finsetSum _ fun i _ => ((PiLp.continuous_apply 2 _ i).norm).pow 2
  have hξ : Continuous fun g : ι × Bool → ℝ => fun i =>
      (((g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ)) / (√2 : ℝ)) := by fun_prop
  have hw : Measurable fun g : ι × Bool → ℝ => cfc Real.sqrt Cov *ᵥ fun i =>
      (((g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ)) / (√2 : ℝ)) :=
    (Continuous.matrix_mulVec continuous_const hξ).measurable
  have hE : MeasurableSet {w : ι → ℂ | √(∑ i, ‖w i‖ ^ 2) ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [circGaussianLaw, Measure.map_apply hw hE]
  refine (measure_mono (t := {g | (unitaryIso U).symm (realParts ι (WithLp.toLp 2 g)) ∈ s}) fun g hg => ?_).trans ?_
  · set z : EuclideanSpace ℂ ι := realParts ι (WithLp.toLp 2 g) with hz
    set η := (unitaryIso U).symm z with hη
    set v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => d i * η i / (√2 : ℝ) with hv
    have hzU : (U : Matrix ι ι ℂ) *ᵥ WithLp.ofLp η = WithLp.ofLp z := by
      have h := (unitaryIso U).apply_symm_apply z
      rw [← hη, unitaryIso_apply] at h
      exact congrArg WithLp.ofLp h
    have hstar : star (U : Matrix ι ι ℂ) *ᵥ WithLp.ofLp z = WithLp.ofLp η := by
      rw [← hzU, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
    have hξz : (fun i => (((g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ)) / (√2 : ℝ))) =
        ((√2 : ℝ) : ℂ)⁻¹ • WithLp.ofLp z := by
      funext i
      have : z i = (g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ) := by
        rw [mul_comm]
        exact Complex.mk_eq_add_mul_I _ _
      rw [Pi.smul_apply, smul_eq_mul, this, div_eq_inv_mul]
    have hwv : (cfc Real.sqrt Cov *ᵥ fun i => (((g (i, false) : ℂ) + Complex.I * (g (i, true) : ℂ)) / (√2 : ℝ))) =
        WithLp.ofLp (unitaryIso U v) := by
      rw [hξz, hsqrt, unitaryIso_apply, WithLp.ofLp_toLp, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hstar,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      congr 1
      funext i
      rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      exact (div_eq_inv_mul _ _).symm
    rw [Set.mem_preimage, hwv, Set.mem_ofPred_eq, ← EuclideanSpace.norm_eq, LinearIsometryEquiv.norm_map] at hg
    have hv2 : ∑ i, hA.eigenvalues i * ‖η i‖ ^ 2 / 2 ≤ ε ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg v) hg 2
      rw [EuclideanSpace.norm_sq_eq] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
      have hl : 0 ≤ hA.eigenvalues i := hCov.eigenvalues_nonneg i
      rw [hv, WithLp.ofLp_toLp, norm_div, norm_mul, hd, div_pow, mul_pow]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl, Real.sq_sqrt zero_le_two]
    have hS2 : σ ^ 2 * ((∑ i ∈ S, ‖η i‖ ^ 2) / 2) ≤ ε ^ 2 := by
      refine le_trans ?_ hv2
      rw [Finset.sum_div, Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
      · rw [← mul_div_assoc]
        have := mul_le_mul_of_nonneg_right (hlam i hi) (sq_nonneg ‖η i‖)
        linarith
      · have := mul_nonneg (hCov.eigenvalues_nonneg i) (sq_nonneg ‖η i‖)
        positivity
    change ∑ i ∈ S, ‖η i‖ ^ 2 ≤ 2 * r ^ 2
    have h : (∑ i ∈ S, ‖η i‖ ^ 2) / 2 ≤ r ^ 2 := by
      rw [hr, div_pow, le_div_iff₀' (by positivity)]
      exact hS2
    linarith
  · rw [map_unitaryIso_realParts _ hsm, ← hSq]
    refine le_of_eq_of_le (congrArg _ ?_) (pi_gaussian_ball_le S (by omega) hr0)
    ext g
    have : ∀ i, ‖realParts ι (WithLp.toLp 2 g) i‖ ^ 2 = g (i, false) ^ 2 + g (i, true) ^ 2 := fun i => by
      change ‖(⟨g (i, false), g (i, true)⟩ : ℂ)‖ ^ 2 = _
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    simp only [hs, Set.mem_ofPred_eq, this]

end QD.M5BallClaim
