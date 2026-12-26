module

public import QD.Statements.M5.M5BallClaim
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Linear images of Gaussian noise

The characteristic function of a linear image `∑ₖ gₖ vₖ` of independent standard real Gaussians, so that two such images with
the same quadratic form have the same law; the ball estimate (9.29) (§9.7) for such an image.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix RealInnerProductSpace ComplexOrder

namespace QD.M5Directions

/-- Independent standard real Gaussians indexed by `κ`. -/
noncomputable abbrev noiseLaw (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

variable {κ : Type*} [Fintype κ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

lemma charFun_noise_map (v : κ → E) (t : E) :
    charFun ((noiseLaw κ).map fun g => ∑ k, g k • v k) t = cexp (-((∑ k, ⟪v k, t⟫ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFun_apply, integral_map (by fun_prop : Continuous fun g : κ → ℝ => ∑ k, g k • v k).aemeasurable
    (by fun_prop)]
  simp_rw [sum_inner, real_inner_smul_left, ofReal_sum, Finset.sum_mul, exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun k x => cexp (((x * ⟪v k, t⟫ : ℝ) : ℂ) * I))]
  have h : ∀ a : ℝ, ∫ x, cexp (((x * a : ℝ) : ℂ) * I) ∂gaussianReal 0 1 = cexp (-((a ^ 2 : ℝ) : ℂ) / 2) := by
    intro a
    rw [show (fun x : ℝ => cexp (((x * a : ℝ) : ℂ) * I)) = fun x : ℝ => cexp ((a : ℂ) * x * I) from by
      funext x; push_cast; ring_nf, ← charFun_apply_real, charFun_gaussianReal]
    push_cast
    ring_nf
  simp_rw [h]
  rw [← exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [neg_div]

omit [BorelSpace E] in
/-- Two linear images of standard Gaussian noise with the same quadratic form have the same law. -/
lemma noise_map_eq {m : Type*} [Fintype m] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (v₁ : κ₁ → EuclideanSpace ℝ m) (v₂ : κ₂ → EuclideanSpace ℝ m)
    (h : ∀ t, ∑ k, ⟪v₁ k, t⟫ ^ 2 = ∑ k, ⟪v₂ k, t⟫ ^ 2) :
    (noiseLaw κ₁).map (fun g => ∑ k, g k • v₁ k) = (noiseLaw κ₂).map (fun g => ∑ k, g k • v₂ k) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_noise_map, charFun_noise_map, h]

/-- The real coordinates of a complex vector, as a real-linear map. -/
noncomputable def reIm (n : Type*) [Fintype n] : (n → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (n × Bool) where
  toFun w := WithLp.toLp 2 fun p => if p.2 then (w p.1).im else (w p.1).re
  map_add' a b := by
    ext p
    by_cases hp : p.2 <;> simp [hp]
  map_smul' c a := by
    ext p
    by_cases hp : p.2 <;> simp [hp]

lemma inner_reIm {n : Type*} [Fintype n] (a t : n → ℂ) : ⟪reIm n a, reIm n t⟫ = (star t ⬝ᵥ a).re := by
  simp only [reIm, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, dotProduct, Pi.star_apply, re_sum, mul_re, star_def, conj_re, conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

lemma norm_reIm_sq {n : Type*} [Fintype n] (w : n → ℂ) : ‖reIm n w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_reIm]
  simp only [dotProduct, Pi.star_apply, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_def, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  norm_cast

lemma map_sum_smul_reIm {κ n : Type*} [Fintype κ] [Fintype n] (v : κ → n → ℂ) (g : κ → ℝ) :
    reIm n (∑ k, g k • v k) = ∑ k, g k • reIm n (v k) := by
  rw [map_sum]
  simp only [map_smul]

lemma reIm_surjective {n : Type*} [Fintype n] (t : EuclideanSpace ℝ (n × Bool)) :
    ∃ w : n → ℂ, reIm n w = t := by
  refine ⟨fun i => ⟨t (i, false), t (i, true)⟩, ?_⟩
  ext p
  rcases p with ⟨i, _ | _⟩ <;> rfl

/-- `Cov^{1/2} (Cov^{1/2})^* = Cov` for the functional-calculus square root of a positive semidefinite matrix. -/
lemma cfc_sqrt_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] {Cov : Matrix n n ℂ} (hCov : Cov.PosSemidef) :
    cfc Real.sqrt Cov * (cfc Real.sqrt Cov)ᴴ = Cov := by
  have hA : Cov.IsHermitian := hCov.1
  set U := hA.eigenvectorUnitary with hU
  have hR : cfc Real.sqrt Cov = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((√(hA.eigenvalues i) : ℝ) : ℂ)) *
      star (U : Matrix n n ℂ) := by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hC : Cov = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  rw [hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  conv_rhs => rw [hC]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, ← Matrix.star_eq_conjTranspose, hUU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  have h0 : 0 ≤ hA.eigenvalues i := hCov.eigenvalues_nonneg i
  simp only [Pi.star_apply, star_def, conj_ofReal]
  rw [← ofReal_mul, Real.mul_self_sqrt h0]

lemma sum_sq_re_circ {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ) (w : n → ℂ) :
    ∑ p : n × Bool, (star w ⬝ᵥ (R *ᵥ Pi.single p.1 (if p.2 then I / (√2 : ℝ) else (1 : ℂ) / (√2 : ℝ)))).re ^ 2 =
      (star w ⬝ᵥ ((R * Rᴴ) *ᵥ w)).re / 2 := by
  set s : n → ℂ := star w ᵥ* R with hs
  have h1 : ∀ i c, star w ⬝ᵥ (R *ᵥ Pi.single i c) = s i * c := fun i c => by
    have : R *ᵥ Pi.single i c = fun j => R j i * c := funext fun j => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [this, dotProduct, hs, Matrix.vecMul, Finset.sum_mul, mul_assoc]
  have h2 : star w ⬝ᵥ ((R * Rᴴ) *ᵥ w) = ∑ i, s i * star (s i) := by
    change _ = s ⬝ᵥ star s
    rw [hs, Matrix.star_vecMul, star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h3 : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [star_def, mul_conj, normSq_eq_norm_sq]
    norm_cast
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have key : ∀ a : ℂ, (a * (I / (√2 : ℝ))).re ^ 2 + (a * (1 / (√2 : ℝ))).re ^ 2 = ‖a‖ ^ 2 / 2 := by
    intro a
    rw [← mul_div_assoc, ← mul_div_assoc, div_ofReal_re, div_ofReal_re, mul_I_re, mul_one, Complex.sq_norm,
      normSq_apply, div_pow, div_pow, hsq]
    ring
  rw [h2, re_sum, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, h1, h3]
  exact key (s i)

/-- The event `‖∑ₖ gₖ vₖ‖ ≤ ε` as the preimage of a closed ball under the real coordinates. -/
lemma ball_event_eq {κ n : Type*} [Fintype κ] [Fintype n] (v : κ → n → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    {g : κ → ℝ | ∑ i, ‖(∑ k, g k • v k) i‖ ^ 2 ≤ ε ^ 2} =
      (fun g : κ → ℝ => ∑ k, g k • reIm n (v k)) ⁻¹' Metric.closedBall 0 ε := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff]
  rw [← map_sum_smul_reIm v g, ← norm_reIm_sq, sq_le_sq₀ (norm_nonneg _) hε]

/-- The ball estimate (9.29) for a linear image `∑ₖ gₖ vₖ` of standard Gaussian noise whose quadratic form is that of a
circular Gaussian vector with covariance `Cov`. -/
theorem noise_ball_le (hB : QD.M5BallClaim.Stmt) {κ n : Type} [Fintype κ] [Fintype n] [DecidableEq n]
    (v : κ → n → ℂ) {Cov : Matrix n n ℂ} (hCov : Cov.PosSemidef)
    (hv : ∀ t : n → ℂ, ∑ k, (star t ⬝ᵥ v k).re ^ 2 = (star t ⬝ᵥ (Cov *ᵥ t)).re / 2)
    {q : ℕ} {σ ε : ℝ} (hq : 1 ≤ q) (hσ : 0 < σ) (hqc : q ≤ eigCountAtLeast Cov (σ ^ 2)) (hε : 0 < ε) :
    noiseLaw κ {g | ∑ i, ‖(∑ k, g k • v k) i‖ ^ 2 ≤ ε ^ 2} ≤
      ENNReal.ofReal ((Real.exp 1 * ε ^ 2 / (q * σ ^ 2)) ^ q) := by
  obtain ⟨h1, h2⟩ := hB n Cov hCov q σ ε hq hσ hqc hε
  refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal h2))
  set R := cfc Real.sqrt Cov with hR
  set u : n × Bool → n → ℂ := fun p => R *ᵥ Pi.single p.1 (if p.2 then I / (√2 : ℝ) else (1 : ℂ) / (√2 : ℝ)) with hu
  have hξ : ∀ g : n × Bool → ℝ, (R *ᵥ fun i => (((g (i, false) : ℂ) + I * (g (i, true) : ℂ)) / (√2 : ℝ))) =
      ∑ p, g p • u p := fun g => by
    have : (fun i => (((g (i, false) : ℂ) + I * (g (i, true) : ℂ)) / (√2 : ℝ))) =
        ∑ p : n × Bool, g p • Pi.single p.1 (if p.2 then I / (√2 : ℝ) else (1 : ℂ) / (√2 : ℝ)) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Pi.single_apply,
        ite_true, Bool.false_eq_true, ite_false, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, real_smul]
      ring
    rw [this, Matrix.mulVec_sum]
    simp only [hu, Matrix.mulVec_smul]
  have hm : Measurable fun g : n × Bool → ℝ => R *ᵥ fun i => (((g (i, false) : ℂ) + I * (g (i, true) : ℂ)) / (√2 : ℝ)) :=
    (Continuous.matrix_mulVec continuous_const (by fun_prop)).measurable
  have hE : MeasurableSet {w : n → ℂ | √(∑ i, ‖w i‖ ^ 2) ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hS : ∀ w : n → ℂ, √(∑ i, ‖w i‖ ^ 2) ≤ ε ↔ ∑ i, ‖w i‖ ^ 2 ≤ ε ^ 2 := fun w => Real.sqrt_le_left hε.le
  rw [circGaussianLaw, Measure.map_apply hm hE]
  have e1 : (fun g : n × Bool → ℝ => R *ᵥ fun i => (((g (i, false) : ℂ) + I * (g (i, true) : ℂ)) / (√2 : ℝ))) ⁻¹'
      {w : n → ℂ | √(∑ i, ‖w i‖ ^ 2) ≤ ε} = {g | ∑ i, ‖(∑ p, g p • u p) i‖ ^ 2 ≤ ε ^ 2} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hξ, hS]
  rw [e1, ball_event_eq v hε.le, ball_event_eq u hε.le,
    ← Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet,
    ← Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet]
  refine le_of_eq (congrArg (fun μ : Measure _ => μ (Metric.closedBall 0 ε)) (noise_map_eq _ _ fun t => ?_))
  obtain ⟨w, rfl⟩ := reIm_surjective t
  simp only [inner_reIm]
  rw [hv w, hu, sum_sq_re_circ, cfc_sqrt_mul_conjTranspose hCov]

/-- Noise assembled from its coordinates in `p` and those outside. -/
noncomputable def joinNoise {κ : Type*} (p : κ → Prop) [DecidablePred p] (x : {k // p k} → ℝ) (y : {k // ¬ p k} → ℝ) :
    κ → ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) p).symm (x, y)

lemma joinNoise_apply {κ : Type*} (p : κ → Prop) [DecidablePred p] (x : {k // p k} → ℝ) (y : {k // ¬ p k} → ℝ)
    (k : κ) : joinNoise p x y k = if hk : p k then x ⟨k, hk⟩ else y ⟨k, hk⟩ := rfl

/-- An event whose sections along the noise coordinates in `p` all have probability at most `δ` has probability at most `δ`. -/
lemma noise_le_of_sections {κ : Type*} [Fintype κ] (p : κ → Prop) [DecidablePred p] {S : Set (κ → ℝ)}
    (hS : MeasurableSet S) {δ : ENNReal} (h : ∀ y, noiseLaw {k // p k} {x | joinNoise p x y ∈ S} ≤ δ) :
    noiseLaw κ S ≤ δ := by
  have hmp := (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => gaussianReal 0 1) p).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hS)]
  refine (lintegral_mono fun y => h y).trans ?_
  simp

/-- A real linear functional of standard Gaussian noise is a centered Gaussian. -/
lemma noise_map_linear {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    (noiseLaw κ).map (fun g => ∑ k, g k * c k) = gaussianReal 0 (∑ k, c k ^ 2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  have h := charFun_noise_map (E := ℝ) c t
  simp only [smul_eq_mul] at h
  rw [h, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  simp only [RCLike.inner_apply, conj_trivial, ofReal_zero, mul_zero,
    zero_mul, zero_sub]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  ring_nf

/-- The Gaussian tail of a real linear functional of standard Gaussian noise. -/
lemma noise_tail_le {κ : Type*} [Fintype κ] (c : κ → ℝ) {V s : ℝ} (hV : 0 < V) (hcV : ∑ k, c k ^ 2 ≤ V) (hs : 0 ≤ s) :
    noiseLaw κ {g | s ≤ |∑ k, g k * c k|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2) / (2 * V))) := by
  set v : NNReal := (∑ k, c k ^ 2).toNNReal with hv
  have hvV : (v : ℝ) ≤ V := by rw [hv, Real.coe_toNNReal _ (by positivity)]; exact hcV
  have hm : Measurable fun g : κ → ℝ => ∑ k, g k * c k := by fun_prop
  have hA : MeasurableSet {x : ℝ | s ≤ x} := measurableSet_Ici
  have hB : MeasurableSet {x : ℝ | s ≤ -x} := measurableSet_le measurable_const measurable_neg
  have hset : {g : κ → ℝ | s ≤ |∑ k, g k * c k|} ⊆
      (fun g : κ → ℝ => ∑ k, g k * c k) ⁻¹' ({x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ -x}) := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    rcases le_abs'.1 hg with h | h
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
    · exact Or.inl h
  refine (measure_mono hset).trans ?_
  rw [← Measure.map_apply hm (hA.union hB), noise_map_linear]
  refine (measure_union_le _ _).trans ?_
  set t := s / V with ht
  have ht0 : 0 ≤ t := by positivity
  have hexp : Real.exp (-t * s) * Real.exp (v * t ^ 2 / 2) ≤ Real.exp (-(s ^ 2) / (2 * V)) := by
    rw [← Real.exp_add, Real.exp_le_exp, ht]
    have h1 : (v : ℝ) * (s / V) ^ 2 / 2 ≤ V * (s / V) ^ 2 / 2 := by gcongr
    have h2 : -(s / V) * s + V * (s / V) ^ 2 / 2 = -(s ^ 2) / (2 * V) := by field_simp; ring
    linarith
  have hup : (gaussianReal 0 v).real {x | s ≤ x} ≤ Real.exp (-(s ^ 2) / (2 * V)) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) s ht0 (integrable_exp_mul_gaussianReal t)).trans ?_
    rw [mgf_id_gaussianReal]
    simpa using hexp
  have hdown : (gaussianReal 0 v).real {x | s ≤ -x} ≤ Real.exp (-(s ^ 2) / (2 * V)) := by
    refine (measure_ge_le_exp_mul_mgf (X := -id) s ht0 ?_).trans ?_
    · simpa [mul_neg] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-t)
    · rw [mgf_neg, mgf_id_gaussianReal]
      simpa using hexp
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end QD.M5Directions
