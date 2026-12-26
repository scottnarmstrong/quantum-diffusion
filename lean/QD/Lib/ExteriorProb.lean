module

public import QD.Lib.GaussMatrix
public import QD.Lib.ImaginaryTools
public import QD.Lib.MeasurableFrame
public import QD.Lib.SchurComplement
public import QD.Lib.SiteBounds
public import QD.Lib.VarsigmaCont
public import QD.Statements.M5.M5Minors

/-!
# Library: the exceptional events of the Gaussian estimates on a block

 Outside a small event `ς(Y_0)` and `ς(Y_0⁻¹)` are at most `T` (Markov and (9.2)); the entries of the
block are independent of the others, so a conditional small-value estimate integrates over the exterior (`measure_small_le`);
a leading eigenframe of `Γ` is chosen measurably from the exterior (`exists_exterior_frame`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.Lib.ExteriorProb

open QD.Lib.MeasurableFrame

lemma degree_le (Λ : Finset (Fin 3 → ℤ)) [DecidableRel (nnGraph Λ).Adj] (x : Λ) : (nnGraph Λ).degree x ≤ 27 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card fun y hy => ?_) (QD.Lib.SiteBounds.card_supDist_le_one x)
  rw [SimpleGraph.mem_neighborFinset, nnGraph, SimpleGraph.fromRel_adj] at hy
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.sup_le fun i _ => ?_⟩
  rcases hy.2 with h | h
  · exact (Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq h
  · have h1 := (Finset.single_le_sum (f := fun i => (y.1 i - x.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq h
    omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

/-! ### Measurability -/

lemma measurable_compressedResolvent {F : X → Matrix ι ι ℂ} (hF : Measurable F) (z : ℂ) (I : Finset ι) :
    Measurable fun x => compressedResolvent (F x) z I := by
  have hR : Measurable fun x => matResolvent (F x) z :=
    measurable_inv (F := fun x => F x - z • (1 : Matrix ι ι ℂ))
      (measurable_matrix fun a b => (measurable_entry hF a b).sub_const _)
  exact measurable_matrix fun a b => measurable_entry hR a.1 b.1

lemma measurable_compressionInverse {F : X → Matrix ι ι ℂ} (hF : Measurable F) (z : ℂ) (I : Finset ι) :
    Measurable fun x => compressionInverse (F x) z I :=
  measurable_inv (measurable_compressedResolvent hF z I)

lemma measurable_compressionGamma {F : X → Matrix ι ι ℂ} (hF : Measurable F) (z : ℂ) (I : Finset ι) :
    Measurable fun x => compressionGamma (F x) z I := by
  have hK := measurable_compressionInverse hF z I
  refine measurable_matrix fun a b => ?_
  simp only [compressionGamma, matImPart, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  exact (((measurable_entry hK a b).sub (continuous_star.measurable.comp (measurable_entry hK b a))).const_mul _).neg

lemma measurable_det' {κ : Type*} [Fintype κ] [DecidableEq κ] {F : X → Matrix κ κ ℂ} (hF : Measurable F) :
    Measurable fun x => (F x).det :=
  (Continuous.matrix_det (continuous_id : Continuous fun A : Matrix κ κ ℂ => A)).measurable.comp hF

lemma measurable_prescribedPoly {κ : Type*} [Fintype κ] [DecidableEq κ] {K Y : X → Matrix κ κ ℂ} (hK : Measurable K)
    (hY : Measurable Y) (I : Finset κ) {U : X → Matrix κ I ℂ} (hU : Measurable U) :
    Measurable fun x => prescribedPoly (K x) (Y x) I (U x) := by
  refine (measurable_det' hK).mul (measurable_det' (measurable_matrix fun a b => ?_))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  exact Finset.measurable_sum _ fun c _ =>
    (continuous_star.measurable.comp (measurable_entry hU c a)).mul (measurable_entry hY c b.1)

/-! ### The block on the region and the exterior -/

/-- The matrix with the entries of `H'` on `I × I` and those of `H₀` elsewhere. -/
def mixMat (I : Finset ι) (H' H₀ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if a ∈ I ∧ b ∈ I then H' a b else H₀ a b

lemma measurable_mixMat (I : Finset ι) {F G : X → Matrix ι ι ℂ} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun x => mixMat I (F x) (G x) := by
  refine measurable_matrix fun a b => ?_
  by_cases h : a ∈ I ∧ b ∈ I
  · simp only [mixMat, Matrix.of_apply, ite_eq_left h]
    exact measurable_entry hF a b
  · simp only [mixMat, Matrix.of_apply, ite_eq_right h]
    exact measurable_entry hG a b

omit [Fintype ι] in
lemma mixMat_mixMat (I : Finset ι) (H'' H' H₀ : Matrix ι ι ℂ) :
    mixMat I H'' (mixMat I H' H₀) = mixMat I H'' H₀ := by
  ext a b
  simp only [mixMat, Matrix.of_apply]
  split_ifs <;> rfl

omit [Fintype ι] in
lemma exteriorEntries_mixMat (I : Finset ι) (H' H₀ : Matrix ι ι ℂ) :
    exteriorEntries I (mixMat I H' H₀) = exteriorEntries I H₀ := by
  funext p
  simp only [exteriorEntries, mixMat, Matrix.of_apply, ite_eq_right p.2]

omit [Fintype ι] in
lemma isHermitian_mixMat (I : Finset ι) {H' H₀ : Matrix ι ι ℂ} (h' : H'.IsHermitian) (h₀ : H₀.IsHermitian) :
    (mixMat I H' H₀).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [mixMat, Matrix.of_apply, and_comm (a := b ∈ I)]
  split_ifs
  exacts [h'.apply a b, h₀.apply a b]

/-- Replacing the block on `I × I` by an independent copy preserves the Gaussian law. -/
lemma map_mixMat (sd : ι → ι → ℝ) (I : Finset ι) :
    ((gaussMatLaw sd).prod (gaussMatLaw sd)).map (fun p => mixMat I p.1 p.2) = gaussMatLaw sd := by
  classical
  set γ : Measure (ι × ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hγ
  set mixN : (ι × ι → ℝ) × (ι × ι → ℝ) → (ι × ι → ℝ) := fun p q => if q.1 ∈ I ∧ q.2 ∈ I then p.1 q else p.2 q with hN
  have hNm : Measurable mixN := by
    refine Measurable.of_eval fun q => ?_
    by_cases h : q.1 ∈ I ∧ q.2 ∈ I
    · simp only [hN, ite_eq_left h]
      exact (measurable_pi_apply q).comp measurable_fst
    · simp only [hN, ite_eq_right h]
      exact (measurable_pi_apply q).comp measurable_snd
  have hlaw : (γ.prod γ).map mixN = γ := by
    rw [hγ]
    refine (Measure.pi_eq (μ := fun _ : ι × ι => gaussianReal 0 1) fun s hs => ?_).symm
    rw [← hγ]
    have e : mixN ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun q => if q.1 ∈ I ∧ q.2 ∈ I then s q else Set.univ) ×ˢ
          (Set.univ.pi fun q => if q.1 ∈ I ∧ q.2 ∈ I then Set.univ else s q) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
      refine forall_congr' fun q => ?_
      by_cases h : q.1 ∈ I ∧ q.2 ∈ I <;> simp [hN, h]
    rw [Measure.map_apply hNm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, hγ, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hg : Measurable (gaussMatOfNoise sd) := (QD.Lib.GaussMatrix.continuous_gauss sd).measurable
  have hcomm : (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => mixMat I p.1 p.2) ∘
      Prod.map (gaussMatOfNoise sd) (gaussMatOfNoise sd) = gaussMatOfNoise sd ∘ mixN := by
    funext p
    ext a b
    by_cases h : a ∈ I ∧ b ∈ I
    · have h' : b ∈ I ∧ a ∈ I := h.symm
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, mixMat, Matrix.of_apply, ite_eq_left h,
        gaussMatOfNoise, hN, ite_eq_left h']
    · have h' : ¬ (b ∈ I ∧ a ∈ I) := fun c => h c.symm
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, mixMat, Matrix.of_apply, ite_eq_right h,
        gaussMatOfNoise, hN, ite_eq_right h']
  have hmm : Measurable fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => mixMat I p.1 p.2 :=
    measurable_mixMat I measurable_fst measurable_snd
  rw [gaussMatLaw, ← hγ, Measure.map_prod_map γ γ hg hg, Measure.map_map hmm (hg.prodMap hg), hcomm,
    ← Measure.map_map hg hNm, hlaw]

omit [DecidableEq ι] in
lemma isProbability_gaussMatLaw (sd : ι → ι → ℝ) : IsProbabilityMeasure (gaussMatLaw sd) :=
  (Measure.isProbabilityMeasure_map_iff (QD.Lib.GaussMatrix.continuous_gauss sd).measurable.aemeasurable).2
    inferInstance

/-- A conditional small-value estimate integrates over the exterior: the values are small, where the conditional probability of
small values is at most `β`, with probability at most `β`. -/
lemma measure_small_le (sd : ι → ι → ℝ) (I : Finset ι) {p : Matrix ι ι ℂ → ℂ} (hp : Measurable p) (ε : ℝ) (β : ℝ≥0∞) :
    gaussMatLaw sd {H | gaussMatLaw sd {H' | ‖p (mixMat I H' H)‖ < ε} ≤ β ∧ ‖p H‖ < ε} ≤ β := by
  set μ := gaussMatLaw sd with hμ
  have : IsProbabilityMeasure μ := isProbability_gaussMatLaw sd
  set g : Matrix ι ι ℂ → ℝ≥0∞ := fun H => μ {H' | ‖p (mixMat I H' H)‖ < ε} with hg
  have hmix : Measurable fun q : Matrix ι ι ℂ × Matrix ι ι ℂ => mixMat I q.1 q.2 :=
    measurable_mixMat I measurable_fst measurable_snd
  have hgm : Measurable g := by
    have hS : MeasurableSet {q : Matrix ι ι ℂ × Matrix ι ι ℂ | ‖p (mixMat I q.2 q.1)‖ < ε} :=
      measurableSet_lt (hp.comp (measurable_mixMat I measurable_snd measurable_fst)).norm measurable_const
    exact measurable_measure_prodMk_left hS
  have hC : MeasurableSet {H | g H ≤ β ∧ ‖p H‖ < ε} :=
    (measurableSet_le hgm measurable_const).inter (measurableSet_lt hp.norm measurable_const)
  have h1 : μ {H | g H ≤ β ∧ ‖p H‖ < ε} =
      (μ.prod μ) ((fun q => mixMat I q.1 q.2) ⁻¹' {H | g H ≤ β ∧ ‖p H‖ < ε}) := by
    have hm : (μ.prod μ).map (fun q => mixMat I q.1 q.2) = μ := map_mixMat sd I
    exact (congrArg (fun ν : Measure (Matrix ι ι ℂ) => ν {H | g H ≤ β ∧ ‖p H‖ < ε}) hm).symm.trans
      (Measure.map_apply hmix hC)
  change μ {H | g H ≤ β ∧ ‖p H‖ < ε} ≤ β
  rw [h1, Measure.prod_apply_symm (hmix hC)]
  refine (lintegral_mono (g := fun _ => β) fun H => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hH : g H ≤ β
  · refine le_trans (measure_mono fun H' hH' => ?_) hH
    exact hH'.2
  · have e : (fun H' => (H', H)) ⁻¹' ((fun q => mixMat I q.1 q.2) ⁻¹' {H | g H ≤ β ∧ ‖p H‖ < ε}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun H' hH' => hH ?_
      have h2 : g (mixMat I H' H) = g H := by
        simp only [hg, mixMat_mixMat]
      exact h2 ▸ hH'.1
    rw [e, measure_empty]
    exact bot_le

/-- A leading eigenframe of `Γ` chosen measurably from the exterior of the block. -/
lemma exists_exterior_frame (I : Finset ι) {z : ℂ} (hz : 0 < z.im) {q : ℕ} (hq : q ≤ I.card) :
    ∃ U : Matrix ι ι ℂ → Matrix I (Fin q) ℂ, Measurable U ∧ (∀ H' H, U (mixMat I H' H) = U H) ∧
      ∀ H : Matrix ι ι ℂ, H.IsHermitian → IsLeadingEigenframe (compressionGamma H z I) (U H) := by
  set ext : Matrix ι ι ℂ → Matrix ι ι ℂ := fun H => mixMat I 0 H with hext
  have hm : Measurable ext := measurable_mixMat I measurable_const measurable_id
  have hherm : ∀ H, (compressionGamma (ext H) z I).IsHermitian := fun H =>
    (QD.Lib.ImaginaryTools.isHermitian_matImPart _).neg
  obtain ⟨V, hV, h⟩ := exists_leading (A := fun H => compressionGamma (ext H) z I)
    (measurable_compressionGamma hm z I) hherm (q := q) (by rwa [Fintype.card_coe])
  refine ⟨fun H => V (ext H), hV.comp hm, fun H' H => ?_, fun H hH => ?_⟩
  · exact congrArg V (mixMat_mixMat I 0 H' H)
  · have e : compressionGamma H z I = compressionGamma (ext H) z I :=
      QD.Lib.SchurComplement.gamma_eq_of_exterior I hH hz (isHermitian_mixMat I Matrix.isHermitian_zero hH)
        (exteriorEntries_mixMat I 0 H).symm
    have e2 : ext (ext H) = ext H := mixMat_mixMat I 0 0 H
    have h' := h (ext H)
    rw [e2] at h'
    exact e ▸ h'

/-- `ς(Y_0)` and `ς(Y_0⁻¹)` are at most `T` outside a small event. -/
lemma measure_varsigma_le {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}
    (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)) (z : ℂ) (I : Finset (σ × Fin M)) {B T : ℝ} (hT : 0 < T)
    (h : ∫⁻ H, ENNReal.ofReal (varsigma (compressedResolvent H z I) ^ (1 / 8 : ℝ) +
        varsigma (compressionInverse H z I) ^ (1 / 8 : ℝ)) ∂μ ≤ ENNReal.ofReal B) :
    μ {H | T < varsigma (compressedResolvent H z I) ∨ T < varsigma (compressionInverse H z I)} ≤
      ENNReal.ofReal (B / T ^ (1 / 8 : ℝ)) := by
  set f : Matrix (σ × Fin M) (σ × Fin M) ℂ → ℝ≥0∞ := fun H =>
    ENNReal.ofReal (varsigma (compressedResolvent H z I) ^ (1 / 8 : ℝ) +
      varsigma (compressionInverse H z I) ^ (1 / 8 : ℝ)) with hf
  have h0 : ∀ Z : Matrix I I ℂ, 0 ≤ varsigma Z := QD.Lib.VarsigmaCont.vs_nonneg
  have hfm : Measurable f := by
    have h1 := QD.Lib.VarsigmaCont.continuous_vs.measurable.comp
      (measurable_compressedResolvent (F := fun H => H) measurable_id z I)
    have h2 := QD.Lib.VarsigmaCont.continuous_vs.measurable.comp
      (measurable_compressionInverse (F := fun H => H) measurable_id z I)
    exact ENNReal.measurable_ofReal.comp ((h1.pow_const _).add (h2.pow_const _))
  have hT8 : 0 < T ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hT _
  have hsub : {H | T < varsigma (compressedResolvent H z I) ∨ T < varsigma (compressionInverse H z I)} ⊆
      {H | ENNReal.ofReal (T ^ (1 / 8 : ℝ)) ≤ f H} := by
    intro H hH
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hH with hH | hH
    · exact (Real.rpow_le_rpow hT.le hH.le (by norm_num)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (h0 _) _))
    · exact (Real.rpow_le_rpow hT.le hH.le (by norm_num)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (h0 _) _))
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.2 hT8).ne' ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.ofReal_div_of_pos hT8]
  exact ENNReal.div_le_div_right h _

end QD.Lib.ExteriorProb
