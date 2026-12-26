module

public import QD.Proofs.M8Corner.Gauss
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 13.14: Haar unitary rotations at a site

For a Haar unitary `V` and any row `w`, a given component of `Vᴴ w` has modulus below `r ‖w‖` with small probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace QD.M8Corner

variable {M : ℕ}

instance compactSpace_unitaryGroupFin : CompactSpace (Matrix.unitaryGroup (Fin M) ℂ) := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin M => Set.univ.pi fun _ : Fin M => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h : IsCompact (Matrix.unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) := by
    refine IsCompact.of_isClosed_subset hc isClosed_unitary fun A hA => ?_
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_bound_of_unitary hA i j
  exact isCompact_iff_compactSpace.1 h

/-- The Haar probability measure on the unitary group `U(M)`. -/
noncomputable def haarU (M : ℕ) : Measure (Matrix.unitaryGroup (Fin M) ℂ) :=
  Measure.haarMeasure ⊤

instance isProbabilityMeasure_haarU : IsProbabilityMeasure (haarU M) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

instance isMulLeftInvariant_haarU : (haarU M).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure ⊤

lemma exists_unitary_mulVec {u : Fin M → ℂ} (hu : ∑ j, ‖u j‖ ^ 2 = 1) (o : Fin M) :
    ∃ X : Matrix.unitaryGroup (Fin M) ℂ, (X : Matrix (Fin M) (Fin M) ℂ) *ᵥ Pi.single o 1 = u := by
  have hv : Orthonormal ℂ (({o} : Set (Fin M)).domRestrict fun _ => WithLp.toLp 2 u) := by
    refine ⟨fun _ => ?_, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
    rw [Set.domRestrict_apply, EuclideanSpace.norm_eq]
    simp [hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜 := ℂ))
  refine ⟨⟨(EuclideanSpace.basisFun (Fin M) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin M) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  funext i
  change ((EuclideanSpace.basisFun (Fin M) ℂ).toBasis.toMatrix b *ᵥ Pi.single o 1) i = u i
  rw [Matrix.mulVec_single_one]
  change (EuclideanSpace.basisFun (Fin M) ℂ).repr (b o) i = u i
  rw [hb o rfl, EuclideanSpace.basisFun_repr]

/-- The law of one component of `Vᴴ u` does not depend on the unit vector `u`. -/
lemma haarU_component_eq {u : Fin M → ℂ} (hu : ∑ j, ‖u j‖ ^ 2 = 1) (o : Fin M) (r : ℝ) :
    haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ u) o‖ < r} =
      haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ Pi.single o 1) o‖ < r} := by
  obtain ⟨X, hX⟩ := exists_unitary_mulVec hu o
  have e : {V : Matrix.unitaryGroup (Fin M) ℂ | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ u) o‖ < r} =
      (fun V => X⁻¹ * V) ⁻¹' {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ Pi.single o 1) o‖ < r} := by
    ext V
    have h : ((X⁻¹ * V : Matrix.unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ)ᴴ =
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * (X : Matrix (Fin M) (Fin M) ℂ) := by
      rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, Matrix.conjTranspose_mul,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ← Matrix.mulVec_mulVec, hX]
  rw [e, measure_preimage_mul]

lemma measure_gauss_component_le (o : Fin M) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    stdGaussianVec (Fin M × Bool) {g | ‖cg g o‖ < r * √(∑ j, ‖cg g j‖ ^ 2)} ≤
      ENNReal.ofReal (r * K) + ENNReal.ofReal (2 * M / K ^ 2) := by
  have hm : Measurable fun g : Fin M × Bool → ℝ => ∑ j, ENNReal.ofReal (‖cg g j‖ ^ 2) := by
    unfold cg
    fun_prop
  have h1 : ∫⁻ g, ∑ j, ENNReal.ofReal (‖cg g j‖ ^ 2) ∂stdGaussianVec (Fin M × Bool) = ENNReal.ofReal (2 * M) := by
    have h2 : ∀ j : Fin M, ∫⁻ g, ENNReal.ofReal (‖cg g j‖ ^ 2) ∂stdGaussianVec (Fin M × Bool) = 2 := by
      intro j
      have := lintegral_normSq_form (h := fun _ : Unit => j) (fun _ _ _ => rfl) (fun _ => 1)
      simpa using this
    rw [lintegral_finsetSum _ fun j _ => by unfold cg; fun_prop, Finset.sum_congr rfl fun j _ => h2 j]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have h3 : stdGaussianVec (Fin M × Bool) {g | ENNReal.ofReal (K ^ 2) ≤ ∑ j, ENNReal.ofReal (‖cg g j‖ ^ 2)} ≤
      ENNReal.ofReal (2 * M / K ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← h1]
    exact mul_meas_ge_le_lintegral hm _
  have h4 : stdGaussianVec (Fin M × Bool) {g | ‖cg g o‖ < r * K} ≤ ENNReal.ofReal (r * K) := by
    have := measure_small_form (h := fun _ : Unit => o) (fun _ _ _ => rfl) (fun _ => 1) (by simp) (r * K)
    refine (measure_mono fun g hg => ?_).trans (this.trans (by simp))
    simpa using (Complex.abs_re_le_norm _).trans_lt hg
  refine (measure_mono fun g hg => ?_).trans ((measure_union_le _ _).trans (add_le_add h4 h3))
  rcases lt_or_ge (√(∑ j, ‖cg g j‖ ^ 2)) K with h | h
  · exact Or.inl (lt_of_lt_of_le hg (mul_le_mul_of_nonneg_left h.le hr))
  · refine Or.inr ?_
    change ENNReal.ofReal (K ^ 2) ≤ ∑ j, ENNReal.ofReal (‖cg g j‖ ^ 2)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.le_sqrt hK.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h

lemma ae_gauss_ne_zero (o : Fin M) : ∀ᵐ g ∂stdGaussianVec (Fin M × Bool), 0 < ∑ j, ‖cg g j‖ ^ 2 := by
  have h : stdGaussianVec (Fin M × Bool) {g | cg g o = 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have h1 := measure_small_form (h := fun _ : Unit => o) (fun _ _ _ => rfl) (fun _ => 1) (by simp) ε
    rw [zero_add]
    refine (measure_mono fun g hg => ?_).trans (h1.trans (by simp))
    have h0 : cg g o = 0 := hg
    simpa [h0] using hε
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with g hg
  have h0 : 0 < ‖cg g o‖ := norm_pos_iff.2 hg
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨o, Finset.mem_univ _, pow_pos h0 2⟩

/-- The basis vector case, by averaging over a Gaussian direction. -/
lemma haarU_single_le (o : Fin M) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ Pi.single o 1) o‖ < r} ≤
      ENNReal.ofReal (r * K) + ENNReal.ofReal (2 * M / K ^ 2) := by
  have := isProbabilityMeasure_stdGaussianVec (κ := Fin M × Bool)
  set E : Set ((Fin M × Bool → ℝ) × Matrix.unitaryGroup (Fin M) ℂ) :=
    {q | ‖((q.2 : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ cg q.1) o‖ < r * √(∑ j, ‖cg q.1 j‖ ^ 2)} with hE
  have hEm : MeasurableSet E := by
    have h1 : Continuous fun q : (Fin M × Bool → ℝ) × Matrix.unitaryGroup (Fin M) ℂ => cg q.1 :=
      (continuous_pi fun j => by unfold cg; fun_prop : Continuous fun g : Fin M × Bool → ℝ => cg g).comp continuous_fst
    have h2 : Continuous fun q : (Fin M × Bool → ℝ) × Matrix.unitaryGroup (Fin M) ℂ =>
        (q.2 : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ cg q.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_conjTranspose.matrix_mulVec h1
    refine (isOpen_lt ((continuous_apply o).comp h2).norm (continuous_const.mul ?_)).measurableSet
    exact (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp h1).norm.pow 2).sqrt
  have hsec : ∀ᵐ g ∂stdGaussianVec (Fin M × Bool),
      haarU M (Prod.mk g ⁻¹' E) = haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ Pi.single o 1) o‖ < r} := by
    filter_upwards [ae_gauss_ne_zero o] with g hg
    set q := √(∑ j, ‖cg g j‖ ^ 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hg
    have hu : ∑ j, ‖(((q⁻¹ : ℝ) : ℂ) • cg g) j‖ ^ 2 = 1 := by
      have e : ∀ j, ‖(((q⁻¹ : ℝ) : ℂ) • cg g) j‖ ^ 2 = (q ^ 2)⁻¹ * ‖cg g j‖ ^ 2 := by
        intro j
        rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hq0.le), mul_pow, inv_pow]
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hq, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']
    rw [← haarU_component_eq hu o r]
    congr 1
    ext V
    change ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ cg g) o‖ < r * q ↔ _
    rw [Set.mem_ofPred_eq, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hq0.le), inv_mul_lt_iff₀ hq0, mul_comm r]
  have hfix : ∀ V : Matrix.unitaryGroup (Fin M) ℂ, stdGaussianVec (Fin M × Bool) ((fun g => (g, V)) ⁻¹' E) ≤
      ENNReal.ofReal (r * K) + ENNReal.ofReal (2 * M / K ^ 2) := by
    intro V
    set A : Matrix (Fin M) (Fin M) ℂ := (V : Matrix (Fin M) (Fin M) ℂ)ᴴ with hA
    have hA1 : Aᴴ * A = 1 := by
      rw [hA, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.1 V.2
    have hA2 : A * Aᴴ = 1 := by
      rw [hA, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 V.2
    let L : (Fin M → ℂ) ≃ₗ[ℝ] (Fin M → ℂ) :=
      { toFun := fun x => A *ᵥ x
        invFun := fun x => Aᴴ *ᵥ x
        left_inv := fun x => by
          change Aᴴ *ᵥ (A *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, hA1, Matrix.one_mulVec]
        right_inv := fun x => by
          change A *ᵥ (Aᴴ *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, hA2, Matrix.one_mulVec]
        map_add' := Matrix.mulVec_add A
        map_smul' := fun c x => Matrix.mulVec_smul A c x }
    have hL : ∀ x, ∑ j, ‖L x j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := sum_normSq_mulVec A hA1
    have hm : Measurable fun g : Fin M × Bool → ℝ => reim (L (cg g)) := by
      refine (Continuous.measurable ?_)
      refine continuous_pi fun p => ?_
      have h1 : Continuous fun g : Fin M × Bool → ℝ => L (cg g) :=
        (LinearMap.continuous_of_finiteDimensional L.toLinearMap).comp
          (continuous_pi fun j => by unfold cg; fun_prop)
      unfold reim
      split_ifs
      · exact Complex.continuous_im.comp ((continuous_apply p.1).comp h1)
      · exact Complex.continuous_re.comp ((continuous_apply p.1).comp h1)
    have hS : MeasurableSet {g : Fin M × Bool → ℝ | ‖cg g o‖ < r * √(∑ j, ‖cg g j‖ ^ 2)} := by
      have h1 : ∀ j : Fin M, Continuous fun g : Fin M × Bool → ℝ => cg g j := fun j => by unfold cg; fun_prop
      exact (isOpen_lt (h1 o).norm (continuous_const.mul
        (continuous_finsetSum _ fun j _ => (h1 j).norm.pow 2).sqrt)).measurableSet
    have e : (fun g => (g, V)) ⁻¹' E =
        (fun g => reim (L (cg g))) ⁻¹' {g | ‖cg g o‖ < r * √(∑ j, ‖cg g j‖ ^ 2)} := by
      ext g
      simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, cg_reim, hL]
      rfl
    rw [e, ← Measure.map_apply hm hS, map_isometry L hL]
    exact measure_gauss_component_le o hr hK
  have h1 : ((stdGaussianVec (Fin M × Bool)).prod (haarU M)) E =
      haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ Pi.single o 1) o‖ < r} := by
    rw [Measure.prod_apply hEm, lintegral_congr_ae hsec]
    simp
  rw [← h1, Measure.prod_apply_symm hEm]
  exact (lintegral_mono hfix).trans (by simp)

/-- For a Haar unitary `V`, a given component of `Vᴴ w` is rarely much smaller than `‖w‖`. -/
lemma haarU_component_le (w : Fin M → ℂ) (o : Fin M) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    haarU M {V | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ w) o‖ < r * √(∑ j, ‖w j‖ ^ 2)} ≤
      ENNReal.ofReal (r * K) + ENNReal.ofReal (2 * M / K ^ 2) := by
  set q := √(∑ j, ‖w j‖ ^ 2) with hq
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ j, ‖w j‖ ^ 2)) with h0 | h0
  · rw [← hq] at h0
    have e : {V : Matrix.unitaryGroup (Fin M) ℂ | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ w) o‖ < r * q} = ∅ := by
      ext V
      simp [← h0]
    rw [e, measure_empty]
    exact zero_le
  rw [← hq] at h0
  have hs : 0 < ∑ j, ‖w j‖ ^ 2 := Real.sqrt_pos.1 h0
  have hu : ∑ j, ‖(((q⁻¹ : ℝ) : ℂ) • w) j‖ ^ 2 = 1 := by
    have e : ∀ j, ‖(((q⁻¹ : ℝ) : ℂ) • w) j‖ ^ 2 = (q ^ 2)⁻¹ * ‖w j‖ ^ 2 := by
      intro j
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le), mul_pow, inv_pow]
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hq, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have e : {V : Matrix.unitaryGroup (Fin M) ℂ | ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ w) o‖ < r * q} =
      {V : Matrix.unitaryGroup (Fin M) ℂ |
        ‖((V : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ (((q⁻¹ : ℝ) : ℂ) • w)) o‖ < r} := by
    ext V
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_lt_iff₀ h0, mul_comm r]
  rw [e, haarU_component_eq hu o r]
  exact haarU_single_le o hr hK

end QD.M8Corner
