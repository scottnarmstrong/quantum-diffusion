module

public import QD.Statements.M14.GaussBallClaim
public import QD.Lib.CubeLaw

/-!
# Library: entries of a Gaussian matrix are independent circular Gaussians, and their small-ball bound

proof of Lemma 19.6, proof of Lemma 19.7 ("circular Gaussian vector", (19.3)). Entries of `QD.gaussMatLaw sd` at
positions no two of which are equal or transposes of each other are `sd` times independent standard circular Gaussians
(`map_entries`). The image of independent standard circular Gaussians under a matrix `Z` with `d` rows and `Z Z^* ≥ v` falls
in the ball of squared radius `ε` with probability at most `(e ε / (d v))^d` (`ball_bound`, from `GaussBallClaim`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix ComplexOrder ENNReal NNReal RealInnerProductSpace

namespace QD.Lib.CircBall

/-- The standard circular Gaussian law of `GaussBallClaim`: real and imaginary parts independent `N(0, 1/2)`.
-/
noncomputable def circLaw : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I

instance isProbabilityMeasure_circLaw : IsProbabilityMeasure circLaw := by
  unfold circLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Two independent standard real Gaussians, divided by `√2`, are the two parts of a standard circular Gaussian. -/
lemma map_div_sqrt_two :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun q : ℝ × ℝ => (((√2)⁻¹ * q.1 : ℝ) : ℂ) + (((√2)⁻¹ * q.2 : ℝ) : ℂ) * I) = circLaw := by
  have h1 : (gaussianReal 0 1).map (fun x => (√2)⁻¹ * x) = gaussianReal 0 (1 / 2) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hm : Measurable fun x : ℝ => (√2)⁻¹ * x := measurable_const_mul _
  rw [circLaw, ← h1, Measure.map_prod_map _ _ hm hm, Measure.map_map (by fun_prop) (hm.prodMap hm)]
  rfl

section Entries

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

/-- The coefficient vectors of the real and imaginary parts of the normalized entries at the positions `(a k, b k)`. -/
noncomputable def entryVec (a b : K → ι) : K ⊕ K → EuclideanSpace ℝ (ι × ι) :=
  Sum.elim
    (fun k => (√2)⁻¹ • (EuclideanSpace.single (a k, b k) (1 : ℝ) + EuclideanSpace.single (b k, a k) 1))
    (fun k => (√2)⁻¹ • (EuclideanSpace.single (a k, b k) (1 : ℝ) - EuclideanSpace.single (b k, a k) 1))

omit [Fintype K] in
lemma orthonormal_entryVec {a b : K → ι}
    (hinj : Function.Injective (Sum.elim (fun k => (a k, b k)) (fun k => (b k, a k)))) :
    Orthonormal ℝ (entryVec a b) := by
  classical
  have h1 : ∀ k l, (a k, b k) = (a l, b l) ↔ k = l := fun k l =>
    ⟨fun h => Sum.inl_injective (@hinj (.inl k) (.inl l) h), fun h => by rw [h]⟩
  have h2 : ∀ k l, (b k, a k) = (b l, a l) ↔ k = l := fun k l =>
    ⟨fun h => Sum.inr_injective (@hinj (.inr k) (.inr l) h), fun h => by rw [h]⟩
  have h3 : ∀ k l, (a k, b k) ≠ (b l, a l) := fun k l h => Sum.inl_ne_inr (@hinj (.inl k) (.inr l) h)
  have h4 : ∀ k l, (b k, a k) ≠ (a l, b l) := fun k l h => h3 l k h.symm
  have hs : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hi : ∀ p q : ι × ι, ⟪EuclideanSpace.single p (1 : ℝ), EuclideanSpace.single q (1 : ℝ)⟫ =
      if p = q then 1 else 0 := fun p q => by
    simp [EuclideanSpace.inner_single_left]
  rw [orthonormal_iff_ite]
  rintro (k | k) (l | l) <;>
    simp only [entryVec, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, hi, h1, h2, h3, h4, ite_false, reduceCtorEq,
      Sum.inl.injEq, Sum.inr.injEq] <;>
    split_ifs <;> ring_nf <;> norm_num

omit [Fintype K] in
lemma inner_entryVec_inl (a b : K → ι) (k : K) (g : ι × ι → ℝ) :
    ⟪entryVec a b (.inl k), WithLp.toLp 2 g⟫ = (√2)⁻¹ * (g (a k, b k) + g (b k, a k)) := by
  simp [entryVec, real_inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left, mul_add]

omit [Fintype K] in
lemma inner_entryVec_inr (a b : K → ι) (k : K) (g : ι × ι → ℝ) :
    ⟪entryVec a b (.inr k), WithLp.toLp 2 g⟫ = (√2)⁻¹ * (g (a k, b k) - g (b k, a k)) := by
  simp [entryVec, real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left, mul_sub]

/-- The coefficients of the noise along `entryVec` are independent standard Gaussians. -/
lemma map_entryVec {a b : K → ι}
    (hinj : Function.Injective (Sum.elim (fun k => (a k, b k)) (fun k => (b k, a k)))) :
    (stdGaussianVec (ι × ι)).map (fun g (k : K ⊕ K) => ⟪entryVec a b k, WithLp.toLp 2 g⟫) =
      stdGaussianVec (K ⊕ K) := by
  have h := QD.Lib.CubeLaw.map_stdGaussian_inner (entryVec a b) (orthonormal_entryVec hinj)
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h' := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (K ⊕ K) → K ⊕ K → ℝ)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h'
  have e2 : ((WithLp.ofLp : EuclideanSpace ℝ (K ⊕ K) → _) ∘ WithLp.toLp 2) = id := rfl
  rw [e2, Measure.map_id] at h'
  exact h'

/-- **Entries of a Gaussian matrix** at positions no two of which are equal or transposes of each other are `sd` times
independent standard circular Gaussians. -/
lemma map_entries (sd : ι → ι → ℝ) {a b : K → ι}
    (hinj : Function.Injective (Sum.elim (fun k => (a k, b k)) (fun k => (b k, a k)))) :
    (gaussMatLaw sd).map (fun H k => H (a k) (b k)) =
      (Measure.pi fun _ : K => circLaw).map fun ξ k => (sd (a k) (b k) : ℂ) * ξ k := by
  set F : (ℝ × ℝ) → ℂ := fun q => (((√2)⁻¹ * q.1 : ℝ) : ℂ) + (((√2)⁻¹ * q.2 : ℝ) : ℂ) * I with hF
  have hFm : Measurable F := by
    rw [hF]
    fun_prop
  have h1 : MeasurePreserving (fun g (k : K ⊕ K) => ⟪entryVec a b k, WithLp.toLp 2 g⟫)
      (stdGaussianVec (ι × ι)) (stdGaussianVec (K ⊕ K)) :=
    ⟨Measurable.of_eval fun k => by fun_prop, map_entryVec hinj⟩
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : K ⊕ K => gaussianReal 0 1)
  have h3 := MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ K (fun _ => gaussianReal 0 1) fun _ => gaussianReal 0 1)
  have h4 : MeasurePreserving (fun (x : K → ℝ × ℝ) (k : K) => F (x k))
      (Measure.pi fun _ : K => (gaussianReal 0 1).prod (gaussianReal 0 1)) (Measure.pi fun _ : K => circLaw) := by
    have hm : Measurable fun (x : K → ℝ × ℝ) (k : K) => F (x k) :=
      Measurable.of_eval fun k => hFm.comp (measurable_pi_apply k)
    refine ⟨hm, ?_⟩
    rw [Measure.pi_map_pi (f := fun _ => F) fun _ => hFm.aemeasurable]
    simp only [hF, map_div_sqrt_two]
  have h := h4.comp (h3.comp (h2.comp h1))
  have hsd : Measurable fun (ξ : K → ℂ) k => (sd (a k) (b k) : ℂ) * ξ k :=
    Measurable.of_eval fun k => (measurable_pi_apply k).const_mul _
  have hent : Measurable fun (H : Matrix ι ι ℂ) (k : K) => H (a k) (b k) :=
    Measurable.of_eval fun k => (measurable_pi_apply (b k)).comp (measurable_pi_apply (a k))
  have hg : Measurable (gaussMatOfNoise sd) := by
    have : Continuous (gaussMatOfNoise sd) := by
      unfold gaussMatOfNoise
      fun_prop
    exact this.measurable
  rw [gaussMatLaw, Measure.map_map hent hg, ← h.map_eq, Measure.map_map hsd h.measurable]
  refine congrFun (congrArg Measure.map ?_) _
  funext g k
  change gaussMatOfNoise sd g (a k) (b k) = (sd (a k) (b k) : ℂ) *
    F (⟪entryVec a b (.inl k), WithLp.toLp 2 g⟫, ⟪entryVec a b (.inr k), WithLp.toLp 2 g⟫)
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [inner_entryVec_inl, inner_entryVec_inr]
  simp only [hF, gaussMatOfNoise, Complex.ofReal_mul, Complex.ofReal_inv, ← mul_assoc, hs]
  push_cast
  ring

end Entries

/-- **The small-ball bound** ((19.3)) for the image of independent standard circular Gaussians under a matrix `Z`
with `d` rows and `Z Z^* ≥ v`. -/
lemma ball_bound (hGB : QD.GaussBallClaim.Stmt) {K : Type*} [Fintype K] [DecidableEq K] {d : ℕ} (hd : 1 ≤ d)
    (Z : Matrix (Fin d) K ℂ) {v : ℝ} (hv : 0 < v) (hZ : (Z * Zᴴ - (v : ℂ) • 1).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : K => circLaw) {ξ | ∑ i, ‖(Z *ᵥ ξ) i‖ ^ 2 ≤ ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / (d * v)) ^ d) := by
  classical
  set n := Fintype.card K with hn
  set e : Fin n ≃ K := (Fintype.equivFin K).symm with he
  -- `d ≤ n`, since `Z^*` is injective
  have hdn : d ≤ n := by
    have hinj : Function.Injective (Matrix.mulVecLin Zᴴ) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      rw [Matrix.mulVecLin_apply] at hy
      have h0 := hZ.re_dotProduct_nonneg y
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, zero_sub, dotProduct_neg,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h0
      have h1 : star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, smul_eq_mul, ← Complex.ofReal_mul, map_neg, RCLike.re_to_complex, Complex.ofReal_re] at h0
      have h2 : ∑ i, ‖y i‖ ^ 2 = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
        nlinarith
      funext i
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2 i (Finset.mem_univ i)
      exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero h3)
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hn] at h
  set E : Matrix (Fin n) (Fin d) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE hdn) with hE
  have hEE : Eᴴ * E = 1 := by
    rw [hE, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one _ (Fin.castLE_injective hdn)
  set Z' : Matrix (Fin d) (Fin n) ℂ := Z.submatrix id e with hZ'
  set R : Matrix (Fin n) (Fin n) ℂ := E * Z' with hR
  have hZZ : Z' * Z'ᴴ = Z * Zᴴ := by
    rw [hZ', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hcov : (Eᴴ * (R * Rᴴ) * E - (v : ℂ) • 1).PosSemidef := by
    have e1 : Eᴴ * (R * Rᴴ) * E = Z' * Z'ᴴ := by
      rw [hR, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [hEE, Matrix.mul_one, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
    rw [e1, hZZ]
    exact hZ
  obtain ⟨hA, hB⟩ := hGB n d (R * Rᴴ) R v rfl hd hv ⟨E, hEE, hcov⟩ 0 (√ε) (Real.sqrt_nonneg ε)
  set law : Measure (Fin n → ℂ) := (Measure.pi fun _ : Fin n => circLaw).map fun g => R *ᵥ g with hlaw
  have hmv : Measurable fun g : Fin n → ℂ => R *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hball : MeasurableSet {z : Fin n → ℂ | vecNorm2 (z - 0) ≤ √ε} := by
    refine measurableSet_le ?_ measurable_const
    unfold vecNorm2
    fun_prop
  have hfin : law {z | vecNorm2 (z - 0) ≤ √ε} ≠ ∞ := by
    have : IsProbabilityMeasure law := (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
    exact measure_ne_top _ _
  have hmp := measurePreserving_piCongrLeft (α := fun _ : K => ℂ) (fun _ : K => circLaw) e
  have hopen : MeasurableSet {ξ : K → ℂ | ∑ i, ‖(Z *ᵥ ξ) i‖ ^ 2 ≤ ε} := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hopen]
  have hsub : MeasurableEquiv.piCongrLeft (fun _ : K => ℂ) e ⁻¹' {ξ | ∑ i, ‖(Z *ᵥ ξ) i‖ ^ 2 ≤ ε} ⊆
      (fun g => R *ᵥ g) ⁻¹' {z | vecNorm2 (z - 0) ≤ √ε} := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη ⊢
    set ξ : K → ℂ := MeasurableEquiv.piCongrLeft (fun _ : K => ℂ) e η with hξ
    have hξe : ∀ a, ξ (e a) = η a := fun a => by
      rw [hξ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have h1 : Z' *ᵥ η = Z *ᵥ ξ := by
      funext i
      simp only [hZ', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact Fintype.sum_equiv e _ _ fun a => by rw [hξe]
    have h2 : ∀ w : Fin d → ℂ, ∑ a, ‖(E *ᵥ w) a‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
      intro w
      have hq : ∀ {m : ℕ} (x : Fin m → ℂ), star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        intro m x
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h := hq (E *ᵥ w)
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hEE, Matrix.one_mulVec, hq] at h
      exact_mod_cast h.symm
    rw [sub_zero, vecNorm2, hR, ← Matrix.mulVec_mulVec, h2, h1]
    exact Real.sqrt_le_sqrt hη
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hmv hball, ← hlaw, ← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (hA.trans (hB.trans_eq ?_))
  rw [Real.sq_sqrt hε]

end QD.Lib.CircBall
