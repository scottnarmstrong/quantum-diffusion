module

public import QD.Proofs.M5Block.Noise
public import QD.Defs.M5.Linear

/-!
# From the block Gaussian law to the noise of one site (for Lemma 9.8)

The compression of a matrix of law `QD.gaussMatLaw sd` to coordinates `O` on which `sd` is constant equal to `s` has the law of
`gue s` under the noise indexed by `O × O`. For measurable integrands this is a restriction of a product measure; when `O` is all
coordinates and `s ≠ 0` the matrix determines the noise, so the identity holds for every integrand. Reindexing the coordinates by
an equivalence preserves the noise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace QD.M5Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The noise of the pairs in `O × O`. -/
def restrictNoise (O : Finset ι) (g : ι × ι → ℝ) : O × O → ℝ := fun p => g (p.1.val, p.2.val)

/-- The pairs in `O × O` as a subtype of the pairs. -/
def pairEquiv (O : Finset ι) : {i : ι × ι // i.1 ∈ O ∧ i.2 ∈ O} ≃ O × O where
  toFun i := (⟨i.1.1, i.2.1⟩, ⟨i.1.2, i.2.2⟩)
  invFun j := ⟨(j.1.val, j.2.val), j.1.2, j.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma measurePreserving_restrictNoise (O : Finset ι) :
    MeasurePreserving (restrictNoise O) (Measure.pi fun _ : ι × ι => gaussianReal 0 1) (noise O) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι × ι => gaussianReal 0 1)
    (fun i : ι × ι => i.1 ∈ O ∧ i.2 ∈ O)
  have h2 := measurePreserving_fst (μ := Measure.pi fun _ : {i : ι × ι // i.1 ∈ O ∧ i.2 ∈ O} => gaussianReal 0 1)
    (ν := Measure.pi fun _ : {i : ι × ι // ¬(i.1 ∈ O ∧ i.2 ∈ O)} => gaussianReal 0 1)
  have h3 := measurePreserving_piCongrLeft (fun _ : O × O => gaussianReal 0 1) (pairEquiv O)
  have := h3.comp (h2.comp h1)
  convert this using 1
  · ext g j
    rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  · rfl

omit [Fintype ι] [DecidableEq ι] in
lemma measurableEmbedding_restrictNoise {O : Finset ι} (hO : ∀ i, i ∈ O) :
    MeasurableEmbedding (restrictNoise O) := by
  set inv : (O × O → ℝ) → ι × ι → ℝ := fun h i => h (⟨i.1, hO _⟩, ⟨i.2, hO _⟩)
  have hR : Measurable (restrictNoise O) := measurable_pi_iff.2 fun p => measurable_pi_apply _
  have hinv : Measurable inv := measurable_pi_iff.2 fun p => measurable_pi_apply _
  have hleft : Function.LeftInverse inv (restrictNoise O) := fun g => rfl
  have hright : Function.RightInverse inv (restrictNoise O) := fun h => rfl
  have hrange : Set.range (restrictNoise O) = Set.univ := Set.range_eq_univ.2 hright.surjective
  exact MeasurableEmbedding.of_measurable_inverse hR (by rw [hrange]; exact MeasurableSet.univ) hinv hleft

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_gaussMatOfNoise (sd : ι → ι → ℝ) : Continuous (gaussMatOfNoise sd) := by
  unfold gaussMatOfNoise
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
lemma compress_gaussMatOfNoise {O : Finset ι} {sd : ι → ι → ℝ} {s : ℝ} (hsd : ∀ a ∈ O, ∀ b ∈ O, sd a b = s)
    (g : ι × ι → ℝ) : compress (gaussMatOfNoise sd g) O = gue s (restrictNoise O g) := by
  ext a b
  simp only [compress, rectBlock, Matrix.submatrix_apply, gaussMatOfNoise, gue, restrictNoise, hsd a a.2 b b.2]

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_compress (O : Finset ι) : Continuous fun H : Matrix ι ι ℂ => compress H O := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  change Continuous fun H : Matrix ι ι ℂ => H (a : ι) (b : ι)
  exact (continuous_apply (b : ι)).comp (continuous_apply (a : ι))

/-- The compression to `O` under the block law, for a measurable integrand. -/
lemma lintegral_gaussMatLaw_compress {O : Finset ι} {sd : ι → ι → ℝ} {s : ℝ}
    (hsd : ∀ a ∈ O, ∀ b ∈ O, sd a b = s) {F : Matrix O O ℂ → ENNReal} (hF : Measurable F) :
    ∫⁻ H, F (compress H O) ∂gaussMatLaw sd = ∫⁻ g, F (gue s g) ∂noise O := by
  have hm : Measurable fun H : Matrix ι ι ℂ => F (compress H O) := hF.comp (continuous_compress O).measurable
  rw [gaussMatLaw, lintegral_map hm (continuous_gaussMatOfNoise sd).measurable]
  simp only [compress_gaussMatOfNoise hsd]
  exact (measurePreserving_restrictNoise O).lintegral_comp (hF.comp (measurable_gue s))

/-- The noise recovered from the matrix. -/
noncomputable def noiseOf (s : ℝ) (H : Matrix ι ι ℂ) : ι × ι → ℝ := fun p => ((H p.1 p.2).re + (H p.1 p.2).im) / s

omit [Fintype ι] [DecidableEq ι] in
lemma noiseOf_gaussMatOfNoise {s : ℝ} (hs : s ≠ 0) (g : ι × ι → ℝ) :
    noiseOf s (gaussMatOfNoise (fun _ _ => s) g) = g := by
  funext p
  simp only [noiseOf, gaussMatOfNoise, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

omit [DecidableEq ι] in
lemma measurableEmbedding_gaussMatOfNoise {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding (gaussMatOfNoise (ι := ι) fun _ _ => s) := by
  have hG := (continuous_gaussMatOfNoise (ι := ι) fun _ _ => s).measurable
  have hinv : Measurable (noiseOf (ι := ι) s) := by
    unfold noiseOf
    refine measurable_pi_iff.2 fun p => ?_
    have h1 : Measurable fun H : Matrix ι ι ℂ => H p.1 p.2 :=
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact ((Complex.measurable_re.comp h1).add (Complex.measurable_im.comp h1)).div_const _
  have hrange : Set.range (gaussMatOfNoise (ι := ι) fun _ _ => s) =
      {H | gaussMatOfNoise (fun _ _ => s) (noiseOf s H) = H} := by
    ext H
    constructor
    · rintro ⟨g, rfl⟩
      simp only [Set.mem_ofPred_eq, noiseOf_gaussMatOfNoise hs]
    · intro h
      exact ⟨_, h⟩
  refine MeasurableEmbedding.of_measurable_inverse hG ?_ hinv (noiseOf_gaussMatOfNoise hs)
  have hset : {H : Matrix ι ι ℂ | gaussMatOfNoise (fun _ _ => s) (noiseOf s H) = H} =
      ⋂ a, ⋂ b, {H : Matrix ι ι ℂ | gaussMatOfNoise (fun _ _ => s) (noiseOf s H) a b = H a b} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← Matrix.ext_iff]
  rw [hrange, hset]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_eq_fun ?_ ?_
  · exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hG.comp hinv))
  · exact (measurable_pi_apply b).comp (measurable_pi_apply a)

/-- The compression to all coordinates under the block law with one standard deviation, for every integrand. -/
lemma lintegral_gaussMatLaw_compress_univ {O : Finset ι} (hO : ∀ i, i ∈ O) {s : ℝ} (hs : s ≠ 0)
    (F : Matrix O O ℂ → ENNReal) :
    ∫⁻ H, F (compress H O) ∂gaussMatLaw (fun _ _ => s) = ∫⁻ g, F (gue s g) ∂noise O := by
  rw [gaussMatLaw, (measurableEmbedding_gaussMatOfNoise hs).lintegral_map]
  simp only [compress_gaussMatOfNoise (O := O) (fun _ _ _ _ => rfl)]
  exact (measurePreserving_restrictNoise O).lintegral_comp_emb (measurableEmbedding_restrictNoise hO)
    (fun g => F (gue s g))

/-! ### Reindexing -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma gue_comp_prodMap (s : ℝ) (e : n ≃ m) (g : m × m → ℝ) :
    gue s (fun p => g (e p.1, e p.2)) = (gue s g).submatrix e e := by
  ext a b
  simp [gue_apply]

omit [DecidableEq n] [DecidableEq m] in
lemma lintegral_noise_reindex (s : ℝ) (e : n ≃ m) {F : Matrix n n ℂ → ENNReal} (hF : Measurable F) :
    ∫⁻ g, F (gue s g) ∂noise n = ∫⁻ g, F ((gue s g).submatrix e e) ∂noise m := by
  have h := measurePreserving_piCongrLeft (fun _ : n × n => gaussianReal 0 1) (e.prodCongr e).symm
  have hT : (⇑(MeasurableEquiv.piCongrLeft (fun _ : n × n => ℝ) (e.prodCongr e).symm)) =
      fun (g : m × m → ℝ) (p : n × n) => g (e p.1, e p.2) := by
    ext g p
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [hT] at h
  have := h.lintegral_comp (hF.comp (measurable_gue s))
  simp only [Function.comp_apply, gue_comp_prodMap] at this
  exact this.symm

end QD.M5Block
