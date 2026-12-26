module

public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian block on one site as a function of the noise (for Lemma 9.8)

`gue s g` is the Hermitian matrix of `QD.gaussMatOfNoise` with all standard deviations `s`, from the noise `g` (independent
standard real Gaussians indexed by ordered pairs). We prove its unitary invariance (a unitary conjugation of the matrix is an
orthogonal map of the noise, which preserves the standard Gaussian law) and the splitting of the noise into the entries of a
principal block and the others.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace QD.M5Block

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Gaussian Hermitian matrix with all standard deviations `s`, built from the noise `g`. -/
noncomputable def gue (s : ℝ) (g : n × n → ℝ) : Matrix n n ℂ := gaussMatOfNoise (fun _ _ => s) g

/-- The law of the noise: independent standard real Gaussians indexed by ordered pairs. -/
noncomputable abbrev noise (n : Type*) [Fintype n] : Measure (n × n → ℝ) := stdGaussianVec (n × n)

omit [DecidableEq n] in
instance isProbabilityMeasure_noise : IsProbabilityMeasure (noise n) := by
  unfold noise stdGaussianVec
  infer_instance

omit [Fintype n] [DecidableEq n] in
lemma gue_apply (s : ℝ) (g : n × n → ℝ) (a b : n) :
    gue s g a b = ((s / 2 : ℝ) : ℂ) * (((g (a, b) + g (b, a) : ℝ) : ℂ) + Complex.I * ((g (a, b) - g (b, a) : ℝ) : ℂ)) :=
  rfl

omit [Fintype n] [DecidableEq n] in
lemma gue_isHermitian (s : ℝ) (g : n × n → ℝ) : (gue s g).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, gue_apply, gue_apply]
  simp only [RCLike.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
lemma continuous_gue (s : ℝ) : Continuous (gue s : (n × n → ℝ) → Matrix n n ℂ) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [gue_apply]
  fun_prop

omit [DecidableEq n] in
lemma measurable_gue (s : ℝ) : Measurable (gue s : (n × n → ℝ) → Matrix n n ℂ) :=
  (continuous_gue s).measurable

omit [Fintype n] [DecidableEq n] in
lemma gue_eq_smul (s : ℝ) (g : n × n → ℝ) : gue s g = (s : ℂ) • gue 1 g := by
  ext a b
  rw [Matrix.smul_apply, gue_apply, gue_apply, smul_eq_mul]
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
lemma gue_add (s : ℝ) (g h : n × n → ℝ) : gue s (g + h) = gue s g + gue s h := by
  ext a b
  rw [Matrix.add_apply, gue_apply, gue_apply, gue_apply]
  simp only [Pi.add_apply]
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
lemma gue_smul (s c : ℝ) (g : n × n → ℝ) : gue s (c • g) = (c : ℂ) • gue s g := by
  ext a b
  rw [Matrix.smul_apply, gue_apply, gue_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Unitary invariance -/

omit [Fintype n] [DecidableEq n] in
/-- A Hermitian matrix is `gue 1` of the noise `Re K + Im K`. -/
lemma gue_one_reIm {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    gue 1 (fun p => (K p.1 p.2).re + (K p.1 p.2).im) = K := by
  ext a b
  have hba : K b a = star (K a b) := (hK.apply b a).symm
  rw [gue_apply, hba]
  apply Complex.ext <;> simp <;> ring

/-- The orthogonal map of the noise induced by the conjugation `X ↦ Uᴴ X U`. -/
noncomputable def rot (U : Matrix n n ℂ) (g : n × n → ℝ) : n × n → ℝ :=
  fun p => ((Uᴴ * gue 1 g * U) p.1 p.2).re + ((Uᴴ * gue 1 g * U) p.1 p.2).im

omit [DecidableEq n] in
lemma conj_gue_isHermitian (U : Matrix n n ℂ) (s : ℝ) (g : n × n → ℝ) : (Uᴴ * gue s g * U).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (gue_isHermitian s g).eq,
    Matrix.mul_assoc]

omit [DecidableEq n] in
lemma gue_rot (U : Matrix n n ℂ) (s : ℝ) (g : n × n → ℝ) : gue s (rot U g) = Uᴴ * gue s g * U := by
  rw [gue_eq_smul]
  unfold rot
  rw [gue_one_reIm (conj_gue_isHermitian U 1 g), gue_eq_smul s g, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq n] in
/-- `∑ |X_{ab}|² = Re tr(Xᴴ X)`. -/
lemma sum_norm_sq_eq_trace (X : Matrix n n ℂ) : ∑ p : n × n, ‖X p.1 p.2‖ ^ 2 = ((Xᴴ * X).trace).re := by
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  norm_cast

omit [DecidableEq n] in
lemma sum_sq_reIm {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ∑ p : n × n, ((K p.1 p.2).re + (K p.1 p.2).im) ^ 2 = ∑ p : n × n, ‖K p.1 p.2‖ ^ 2 := by
  have hcross : ∑ p : n × n, (K p.1 p.2).re * (K p.1 p.2).im = 0 := by
    have h := Fintype.sum_equiv (Equiv.prodComm n n) (fun p : n × n => (K p.1 p.2).re * (K p.1 p.2).im)
      (fun p : n × n => -((K p.1 p.2).re * (K p.1 p.2).im)) fun p => by
        have hba : K p.2 p.1 = star (K p.1 p.2) := (hK.apply p.2 p.1).symm
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hba]
        simp
    rw [Finset.sum_neg_distrib] at h
    linarith
  have e : ∀ p : n × n, ((K p.1 p.2).re + (K p.1 p.2).im) ^ 2 =
      ‖K p.1 p.2‖ ^ 2 + 2 * ((K p.1 p.2).re * (K p.1 p.2).im) := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

omit [DecidableEq n] in
lemma sum_norm_sq_gue_one (g : n × n → ℝ) : ∑ p : n × n, ‖gue 1 g p.1 p.2‖ ^ 2 = ∑ p, g p ^ 2 := by
  have e : ∀ p : n × n, ‖gue 1 g p.1 p.2‖ ^ 2 = g p ^ 2 / 2 + g (p.2, p.1) ^ 2 / 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply, gue_apply]
    simp
    ring
  have hswap : ∑ p : n × n, g (p.2, p.1) ^ 2 / 2 = ∑ p : n × n, g p ^ 2 / 2 :=
    Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun p => rfl
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma sum_sq_rot {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (g : n × n → ℝ) : ∑ p, rot U g p ^ 2 = ∑ p, g p ^ 2 := by
  unfold rot
  rw [sum_sq_reIm (conj_gue_isHermitian U 1 g), sum_norm_sq_eq_trace, ← sum_norm_sq_gue_one g, sum_norm_sq_eq_trace]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have : Uᴴ * ((gue 1 g)ᴴ * U) * (Uᴴ * gue 1 g * U) = Uᴴ * ((gue 1 g)ᴴ * gue 1 g * U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- `rot U` as a linear map. -/
noncomputable def rotL (U : Matrix n n ℂ) : (n × n → ℝ) →ₗ[ℝ] (n × n → ℝ) where
  toFun := rot U
  map_add' g h := by
    funext p
    simp only [rot, gue_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re, Complex.add_im,
      Pi.add_apply]
    ring
  map_smul' c g := by
    funext p
    simp only [rot, gue_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Pi.smul_apply, RingHom.id_apply]
    ring

/-- `rot U` as a linear isometry equivalence of the Euclidean noise space. -/
noncomputable def rotIso {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) :
    EuclideanSpace ℝ (n × n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (n × n → ℝ)).symm.toLinearMap ∘ₗ rotL U ∘ₗ
        (WithLp.linearEquiv 2 ℝ (n × n → ℝ)).toLinearMap
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Real.norm_eq_abs, sq_abs]
        exact sum_sq_rot hU x.ofLp }
    rfl

lemma rot_eq_rotIso {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) :
    rot U = WithLp.ofLp ∘ rotIso hU ∘ WithLp.toLp 2 := rfl

/-- The noise law is invariant under `rot U` for unitary `U`. -/
lemma measurePreserving_rot {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) : MeasurePreserving (rot U) (noise n) (noise n) := by
  have hto : Measurable (WithLp.toLp 2 : (n × n → ℝ) → EuclideanSpace ℝ (n × n)) :=
    (MeasurableEquiv.toLp 2 (n × n → ℝ)).measurable
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (n × n) → (n × n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (n × n → ℝ)).symm.measurable
  have hT : Measurable (rotIso hU) := (rotIso hU).continuous.measurable
  have hP : (noise n).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (n × n)) := map_pi_eq_stdGaussian
  refine ⟨hof.comp (hT.comp hto), ?_⟩
  rw [rot_eq_rotIso hU, ← Measure.map_map hof (hT.comp hto), ← Measure.map_map hT hto, hP, stdGaussian_map, ← hP,
    Measure.map_map hof hto]
  exact Measure.map_id

/-- Unitary invariance of the law of `gue s`. -/
lemma lintegral_conj_gue {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (s : ℝ) {f : Matrix n n ℂ → ENNReal}
    (hf : Measurable f) : ∫⁻ g, f (Uᴴ * gue s g * U) ∂noise n = ∫⁻ g, f (gue s g) ∂noise n := by
  have h := (measurePreserving_rot hU).lintegral_comp (hf.comp (measurable_gue s))
  simp only [Function.comp_apply, gue_rot] at h
  exact h

/-! ### Splitting the noise along a principal block -/

/-- The noise equal to `g` on the pairs of `S × S` and to `g'` elsewhere. -/
def mix (S : Finset n) (g g' : n × n → ℝ) : n × n → ℝ :=
  fun p => if p.1 ∈ S ∧ p.2 ∈ S then g p else g' p

omit [Fintype n] in
lemma measurable_mix (S : Finset n) : Measurable fun q : (n × n → ℝ) × (n × n → ℝ) => mix S q.1 q.2 := by
  refine measurable_pi_iff.2 fun p => ?_
  unfold mix
  split_ifs
  · exact (measurable_pi_apply p).comp measurable_fst
  · exact (measurable_pi_apply p).comp measurable_snd

lemma measurePreserving_mix (S : Finset n) :
    MeasurePreserving (fun q : (n × n → ℝ) × (n × n → ℝ) => mix S q.1 q.2) ((noise n).prod (noise n)) (noise n) := by
  refine ⟨measurable_mix S, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  classical
  set s₁ : n × n → Set ℝ := fun p => if p.1 ∈ S ∧ p.2 ∈ S then s p else Set.univ
  set s₂ : n × n → Set ℝ := fun p => if p.1 ∈ S ∧ p.2 ∈ S then Set.univ else s p
  have hpre : (fun q : (n × n → ℝ) × (n × n → ℝ) => mix S q.1 q.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi s₁ ×ˢ Set.univ.pi s₂ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, mix, s₁, s₂]
    constructor
    · intro h
      refine ⟨fun p => ?_, fun p => ?_⟩
      · have := h p
        split_ifs at this ⊢ with hp
        · exact this
        · exact Set.mem_univ _
      · have := h p
        split_ifs at this ⊢ with hp
        · exact Set.mem_univ _
        · exact this
    · rintro ⟨h1, h2⟩ p
      have a1 := h1 p
      have a2 := h2 p
      split_ifs at a1 a2 ⊢ with hp
      · exact a1
      · exact a2
  have hs₁ : ∀ p, MeasurableSet (s₁ p) := fun p => by
    simp only [s₁]
    split_ifs
    · exact hs p
    · exact MeasurableSet.univ
  have hs₂ : ∀ p, MeasurableSet (s₂ p) := fun p => by
    simp only [s₂]
    split_ifs
    · exact MeasurableSet.univ
    · exact hs p
  rw [Measure.map_apply (measurable_mix S) (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod]
  unfold noise stdGaussianVec
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [s₁, s₂]
  split_ifs <;> simp

/-- Integration in two steps: first over the entries of the block `S × S`, then over the others. -/
lemma lintegral_eq_lintegral_mix (S : Finset n) {f : (n × n → ℝ) → ENNReal} (hf : Measurable f) :
    ∫⁻ g, f g ∂noise n = ∫⁻ g', ∫⁻ g, f (mix S g g') ∂noise n ∂noise n := by
  have h := (measurePreserving_mix S).lintegral_comp hf
  rw [← h, lintegral_prod_symm (fun q : (n × n → ℝ) × (n × n → ℝ) => f (mix S q.1 q.2))
    (hf.comp (measurable_mix S)).aemeasurable]

end QD.M5Block
