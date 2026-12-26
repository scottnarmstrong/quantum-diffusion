module

public import QD.Statements.M15.AvNormClaim
public import QD.Statements.Exist.ExistHamLaw
public import QD.Defs.Model.Examples
public import QD.Lib.WalkTranslate
public import QD.Lib.AhomEnergy
public import QD.Lib.CutBlock
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Claim `AvNormClaim`: the averaged norm of covariant random operators (20.8)

Paper: proof of Lemma 20.4, Step 2 of the proof of Lemma 20.4.

* The conditional law `hamLaw M (τ_v c)` is the image of `hamLaw M c` under the translation of the matrix (the paper:
  "translating the conditional Gaussian law in (H) translates its variance profile"); with (C1) the law of `(c, H)` is
  invariant. The measurability of `c ↦ hamLaw M c B` is read from `ExistHamLaw`.
* Products and adjoints of covariant operators are covariant.
* The column `∑_x ‖Φ_{xy}‖²_HS = ∑_o ‖Φ e_{y,o}‖²` is finite for every bounded `Φ`. The averaged norms are handled as
  lower Lebesgue integrals, so that `‖Φ^*‖_av = ‖Φ‖_av` holds before any finiteness is known, and the bound for right
  multiplication follows from the bound for left multiplication by taking adjoints.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal Matrix Topology

namespace QD.AvNormClaim

variable {M : ℕ}

/-! ### Entries of blocks, columns, products -/

/-- The entry of a block is a coordinate of the image of a basis vector. -/
lemma siteBlock_entry (A : Hil M →L[ℂ] Hil M) (x y : Site) (o o' : Fin M) :
    siteBlock M A x y o o' = (A (basisVec y o') : Site × Fin M → ℂ) (x, o) := by
  change ⟪basisVec x o, A (basisVec y o')⟫_ℂ = _
  rw [basisVec, lp.inner_single_left]
  simp

/-- The entries of the blocks of a product of bounded operators. -/
lemma hasSum_siteBlock_comp (A B : Hil M →L[ℂ] Hil M) (x y : Site) (o o' : Fin M) :
    HasSum (fun i : Site × Fin M => siteBlock M A x i.1 o i.2 * siteBlock M B i.1 y i.2 o')
      (siteBlock M (A ∘L B) x y o o') := by
  have h := lp.hasSum_single (E := fun _ : Site × Fin M => ℂ) (p := 2) (by simp) (B (basisVec y o'))
  have h2 := ((innerSL ℂ (basisVec x o)).comp A).hasSum h
  refine h2.congr_fun fun i => ?_
  have e : (lp.single 2 i ((B (basisVec y o') : Site × Fin M → ℂ) i) : Hil M)
      = (B (basisVec y o') : Site × Fin M → ℂ) i • basisVec i.1 i.2 := by
    have h := lp.single_smul (E := fun _ : Site × Fin M => ℂ) 2 i ((B (basisVec y o') : Site × Fin M → ℂ) i) (1 : ℂ)
    rwa [smul_eq_mul, mul_one] at h
  rw [siteBlock_entry B, ContinuousLinearMap.comp_apply, innerSL_apply_apply, e, map_smul, inner_smul_right, mul_comm]
  rfl

/-- Parseval for a column of blocks: `∑_x ‖A_{xy}‖²_HS = ∑_o ‖A e_{y,o}‖²`. -/
lemma hasSum_column (A : Hil M →L[ℂ] Hil M) (y : Site) :
    HasSum (fun x : Site => hsNorm (siteBlock M A x y) ^ 2) (∑ o : Fin M, ‖A (basisVec y o)‖ ^ 2) := by
  have h : ∀ o' : Fin M, HasSum (fun x : Site => ∑ o : Fin M, ‖siteBlock M A x y o o'‖ ^ 2)
      (‖A (basisVec y o')‖ ^ 2) := by
    intro o'
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) (A (basisVec y o'))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    refine h1.prod_fiberwise fun x => ?_
    simp only [siteBlock_entry]
    exact hasSum_fintype _
  refine (hasSum_sum fun o' (_ : o' ∈ Finset.univ) => h o').congr_fun fun x => ?_
  rw [hsNorm, Real.sq_sqrt (by positivity), Finset.sum_comm]

/-! ### The averaged column of an operator-valued function -/

/-- `M^{-1} ∑_x ‖T(s)_{xy}‖²_HS`. -/
noncomputable def colFn (T : Cond × Mat M → Hil M →L[ℂ] Hil M) (y : Site) (s : Cond × Mat M) : ℝ :=
  (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T s) x y) ^ 2

lemma colFn_nonneg (T : Cond × Mat M → Hil M →L[ℂ] Hil M) (y : Site) (s : Cond × Mat M) : 0 ≤ colFn T y s :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)

lemma colFn_comp_le (A B : Cond × Mat M → Hil M →L[ℂ] Hil M) (y : Site) (s : Cond × Mat M) {b : ℝ} (hb : ‖B s‖ ≤ b) :
    colFn (fun t => B t ∘L A t) y s ≤ b ^ 2 * colFn A y s := by
  unfold colFn
  rw [(hasSum_column _ y).tsum_eq, (hasSum_column _ y).tsum_eq, mul_left_comm, Finset.mul_sum (a := b ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => ?_) (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) 2

/-! ### Measurability of blocks -/

/-- All block entries of `T` are measurable functions of the sample. -/
def EntryMeas (T : Cond × Mat M → Hil M →L[ℂ] Hil M) : Prop :=
  ∀ (x y : Site) (o o' : Fin M), Measurable fun s => siteBlock M (T s) x y o o'

lemma entryMeas_of_block {T : Cond × Mat M → Hil M →L[ℂ] Hil M}
    (h : ∀ x y : Site, Measurable fun s => siteBlock M (T s) x y) : EntryMeas T :=
  fun x y o o' => (measurable_pi_apply o').comp ((measurable_pi_apply o).comp (h x y))

lemma EntryMeas.adjoint {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (h : EntryMeas T) :
    EntryMeas fun s => ContinuousLinearMap.adjoint (T s) := by
  intro x y o o'
  simp only [QD.Lib.CutBlock.siteBlock_adjoint, Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp (h y x o' o)

lemma EntryMeas.comp {A B : Cond × Mat M → Hil M →L[ℂ] Hil M} (hA : EntryMeas A) (hB : EntryMeas B) :
    EntryMeas fun s => A s ∘L B s := by
  intro x y o o'
  refine measurable_of_tendsto_metrizable' atTop (fun F : Finset (Site × Fin M) => ?_)
    (tendsto_pi_nhds.2 fun s => hasSum_siteBlock_comp (A s) (B s) x y o o')
  exact Finset.measurable_sum F fun i _ => (hA x i.1 o i.2).mul (hB i.1 y i.2 o')

lemma measurable_colFn {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (h : EntryMeas T) (y : Site) :
    Measurable (colFn T y) := by
  refine Measurable.const_mul ?_ _
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (F : Finset Site) s => ∑ x ∈ F, hsNorm (siteBlock M (T s) x y) ^ 2) (fun F => ?_)
    (tendsto_pi_nhds.2 fun s => (hasSum_column (T s) y).summable.hasSum)
  refine Finset.measurable_sum F fun x _ => Measurable.pow_const ?_ 2
  unfold hsNorm
  exact (Finset.measurable_sum _ fun o _ => Finset.measurable_sum _ fun o' _ => (h x y o o').norm.pow_const 2).sqrt

/-! ### Translations -/

/-- The translation of a sample: `(c, H) ↦ (τ_v c, H_{· + v, · + v})`. -/
def shiftSample (v : Site) (s : Cond × Mat M) : Cond × Mat M :=
  (translate v s.1, fun a b => s.2 (a.1 + v, a.2) (b.1 + v, b.2))

lemma measurable_shiftMatrix (v : Site) :
    Measurable fun (h : Mat M) (a b : Site × Fin M) => h (a.1 + v, a.2) (b.1 + v, b.2) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b =>
    (measurable_pi_apply (b.1 + v, b.2)).comp (measurable_pi_apply (a.1 + v, a.2))

lemma measurable_shiftSample (v : Site) : Measurable (shiftSample (M := M) v) :=
  ((QD.Lib.AhomEnergy.measurable_translate v).comp measurable_fst).prodMk
    ((measurable_shiftMatrix v).comp measurable_snd)

/-- Translating the field translates the conditional Gaussian law of `H`. -/
lemma hamLaw_translate (v : Site) (c : Cond) :
    hamLaw M (translate v c)
      = (hamLaw M c).map fun h a b => h (a.1 + v, a.2) (b.1 + v, b.2) := by
  let f : (Site × Fin M) × (Site × Fin M) → (Site × Fin M) × (Site × Fin M) :=
    fun p => ((p.1.1 + v, p.1.2), (p.2.1 + v, p.2.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨a', i'⟩, ⟨b', j'⟩⟩ h
    simp only [f, Prod.mk.injEq, add_left_inj] at h ⊢
    exact h
  have hr : Measurable fun (w : (Site × Fin M) × (Site × Fin M) → ℝ) p => w (f p) :=
    Measurable.of_eval fun p => measurable_pi_apply _
  have hγ := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1) hf
  have e : (fun h : Mat M => fun a b : Site × Fin M => h (a.1 + v, a.2) (b.1 + v, b.2)) ∘ hamOfNoise M c
      = hamOfNoise M (translate v c) ∘ fun w p => w (f p) := by
    funext w a b
    simp only [Function.comp_apply, hamOfNoise, entrySd, QD.Lib.WalkTranslate.walk_translate, f]
  unfold hamLaw
  rw [Measure.map_map (measurable_shiftMatrix v) (QD.ModelExamples.measurable_hamOfNoise M c), e,
    ← Measure.map_map (QD.ModelExamples.measurable_hamOfNoise M _) hr, hγ]

/-- **The law of `(c, H)` is invariant under translations.** -/
lemma map_shiftSample {μc : Measure Cond} (hstat : IsStationary μc)
    (hker : ∀ B : Set (Mat M), MeasurableSet B → Measurable fun c' : Cond => hamLaw M c' B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → Cond} {H : Ω → Mat M}
    (hlaw : P.map c = μc) (hH : IsConditionalHamiltonian M P c H) (v : Site) :
    P.map (fun w => shiftSample v (c w, H w)) = P.map fun w => (c w, H w) := by
  obtain ⟨hc, hHm, hjoint⟩ := hH
  have hsmp : Measurable fun w => (c w, H w) := hc.prodMk hHm
  have hτ : Measurable fun w => shiftSample v (c w, H w) := (measurable_shiftSample v).comp hsmp
  have : IsProbabilityMeasure (P.map fun w => (c w, H w)) :=
    (Measure.isProbabilityMeasure_map_iff hsmp.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun w => shiftSample v (c w, H w)) :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hT := QD.Lib.AhomEnergy.measurable_translate v
  have hS := measurable_shiftMatrix (M := M) v
  rw [Measure.map_apply hτ (hA.prod hB), Measure.map_apply hsmp (hA.prod hB)]
  change P (c ⁻¹' (translate v ⁻¹' A) ∩ H ⁻¹' ((fun h a b => h (a.1 + v, a.2) (b.1 + v, b.2)) ⁻¹' B))
    = P (c ⁻¹' A ∩ H ⁻¹' B)
  rw [hjoint _ _ (hT hA) (hS hB), hjoint A B hA hB, hlaw]
  have e : ∀ c' : Cond, hamLaw M c' ((fun h a b => h (a.1 + v, a.2) (b.1 + v, b.2)) ⁻¹' B)
      = hamLaw M (translate v c') B := fun c' => by
    rw [hamLaw_translate, Measure.map_apply hS hB]
  simp only [e]
  rw [← setLIntegral_map hA (hker B hB) hT, hstat v]

/-! ### Covariant operators -/

section Covariant

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {smp : Ω → Cond × Mat M}

/-- `T(τ_v s)_{xy} = θ(v) T(s)_{x+v,y+v}` almost surely. -/
def Covariant (P : Measure Ω) (smp : Ω → Cond × Mat M) (θ : Site → ℂ)
    (T : Cond × Mat M → Hil M →L[ℂ] Hil M) : Prop :=
  ∀ v : Site, ∀ᵐ w ∂P, ∀ x y : Site,
    siteBlock M (T (shiftSample v (smp w))) x y = θ v • siteBlock M (T (smp w)) (x + v) (y + v)

lemma Covariant.adjoint {θ : Site → ℂ} {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (h : Covariant P smp θ T) :
    Covariant P smp (fun v => star (θ v)) fun s => ContinuousLinearMap.adjoint (T s) := by
  intro v
  filter_upwards [h v] with w hw x y
  rw [QD.Lib.CutBlock.siteBlock_adjoint, QD.Lib.CutBlock.siteBlock_adjoint, hw y x, Matrix.conjTranspose_smul]

lemma Covariant.comp {θ θ' : Site → ℂ} {A B : Cond × Mat M → Hil M →L[ℂ] Hil M} (hA : Covariant P smp θ A)
    (hB : Covariant P smp θ' B) : Covariant P smp (fun v => θ v * θ' v) fun s => A s ∘L B s := by
  intro v
  filter_upwards [hA v, hB v] with w hAw hBw x y
  ext o o'
  rw [Matrix.smul_apply, smul_eq_mul]
  have h1 := hasSum_siteBlock_comp (A (shiftSample v (smp w))) (B (shiftSample v (smp w))) x y o o'
  have h2 := hasSum_siteBlock_comp (A (smp w)) (B (smp w)) (x + v) (y + v) o o'
  have h3 := ((Equiv.prodCongr (Equiv.addRight v) (Equiv.refl (Fin M))).hasSum_iff.2 h2).mul_left (θ v * θ' v)
  refine h1.unique (h3.congr_fun fun i => ?_)
  rw [hAw, hBw]
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The expectation of the averaged column of `T` at `y`, as a lower Lebesgue integral. -/
noncomputable def avL (P : Measure Ω) (smp : Ω → Cond × Mat M) (T : Cond × Mat M → Hil M →L[ℂ] Hil M)
    (y : Site) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (colFn T y (smp w)) ∂P

lemma integrable_colFn_iff (hsmp : Measurable smp) {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (hT : EntryMeas T)
    (y : Site) : Integrable (fun w => colFn T y (smp w)) P ↔ avL P smp T y ≠ ∞ :=
  (lintegral_ofReal_ne_top_iff_integrable ((measurable_colFn hT y).comp hsmp).aestronglyMeasurable
    (ae_of_all _ fun _ => colFn_nonneg _ _ _)).symm

lemma integral_colFn (hsmp : Measurable smp) {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (hT : EntryMeas T)
    (y : Site) : ∫ w, colFn T y (smp w) ∂P = (avL P smp T y).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => colFn_nonneg _ _ _)
    ((measurable_colFn hT y).comp hsmp).aestronglyMeasurable

/-- The hypothesis of translation invariance of the law of the sample. -/
def Invariant (P : Measure Ω) (smp : Ω → Cond × Mat M) : Prop :=
  ∀ v : Site, P.map (fun w => shiftSample v (smp w)) = P.map smp

lemma Invariant.lintegral_eq (hinv : Invariant P smp) (hsmp : Measurable smp) (v : Site)
    {f : Cond × Mat M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (shiftSample v (smp w)) ∂P = ∫⁻ w, f (smp w) ∂P := by
  have hτ : Measurable fun w => shiftSample v (smp w) := (measurable_shiftSample v).comp hsmp
  rw [← lintegral_map hf hτ, hinv v, lintegral_map hf hsmp]

/-- The starting site of the averaged norm can be chosen arbitrarily. -/
lemma avL_site (hinv : Invariant P smp) (hsmp : Measurable smp) {θ : Site → ℂ} (hθ : ∀ v, ‖θ v‖ = 1)
    {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (hT : EntryMeas T) (hc : Covariant P smp θ T) (y : Site) :
    avL P smp T y = avL P smp T 0 := by
  unfold avL
  rw [← hinv.lintegral_eq hsmp y (measurable_colFn hT 0).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hc y] with w hw
  have e : colFn T 0 (shiftSample y (smp w)) = colFn T y (smp w) := by
    unfold colFn
    refine congrArg _ ?_
    rw [← (Equiv.addRight y).tsum_eq fun x => hsNorm (siteBlock M (T (smp w)) x y) ^ 2]
    refine tsum_congr fun x => ?_
    rw [hw x 0, zero_add, Equiv.coe_addRight]
    simp only [hsNorm, Matrix.smul_apply, norm_smul, hθ, one_mul]
  rw [e]

/-- `‖Φ^*‖_av = ‖Φ‖_av`. -/
lemma avL_adjoint (hinv : Invariant P smp) (hsmp : Measurable smp) {θ : Site → ℂ} (hθ : ∀ v, ‖θ v‖ = 1)
    {T : Cond × Mat M → Hil M →L[ℂ] Hil M} (hT : EntryMeas T) (hc : Covariant P smp θ T) :
    avL P smp (fun s => ContinuousLinearMap.adjoint (T s)) 0 = avL P smp T 0 := by
  let e : Site → Site → Cond × Mat M → ℝ≥0∞ := fun x y s =>
    ENNReal.ofReal ((M : ℝ)⁻¹) * ENNReal.ofReal (hsNorm (siteBlock M (T s) x y) ^ 2)
  have hm : ∀ x y, Measurable (e x y) := by
    intro x y
    refine Measurable.const_mul (Measurable.ennreal_ofReal (Measurable.pow_const ?_ 2)) _
    unfold hsNorm
    exact (Finset.measurable_sum _ fun o _ => Finset.measurable_sum _ fun o' _ => (hT x y o o').norm.pow_const 2).sqrt
  -- the column and the row as sums of the integrals of single blocks
  have hcol : avL P smp T 0 = ∑' x, ∫⁻ w, e x 0 (smp w) ∂P := by
    refine Eq.trans (lintegral_congr fun w => ?_) (lintegral_tsum fun x => ((hm x 0).comp hsmp).aemeasurable)
    rw [ENNReal.tsum_mul_left, colFn, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_column _ _).summable]
  have hrow : avL P smp (fun s => ContinuousLinearMap.adjoint (T s)) 0 = ∑' x, ∫⁻ w, e 0 x (smp w) ∂P := by
    refine Eq.trans (lintegral_congr fun w => ?_) (lintegral_tsum fun x => ((hm 0 x).comp hsmp).aemeasurable)
    rw [ENNReal.tsum_mul_left, colFn, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_column _ _).summable]
    simp only [QD.Lib.CutBlock.siteBlock_adjoint, QD.Lib.WalkTranslate.hsNorm_conjTranspose]
  -- translate by `x` in each summand
  have hterm : ∀ x : Site, ∫⁻ w, e 0 x (smp w) ∂P = ∫⁻ w, e (-x) 0 (smp w) ∂P := by
    intro x
    rw [← hinv.lintegral_eq hsmp x (hm (-x) 0)]
    refine lintegral_congr_ae ?_
    filter_upwards [hc x] with w hw
    simp only [e]
    rw [hw (-x) 0, neg_add_cancel, zero_add]
    simp only [hsNorm, Matrix.smul_apply, norm_smul, hθ, one_mul]
  rw [hrow, hcol, tsum_congr hterm]
  exact (Equiv.neg Site).tsum_eq fun x => ∫⁻ w, e x 0 (smp w) ∂P

/-- Left multiplication by an almost surely bounded factor. -/
lemma avL_comp_le {b : ℝ} {A B : Cond × Mat M → Hil M →L[ℂ] Hil M} (hB : ∀ᵐ w ∂P, ‖B (smp w)‖ ≤ b) :
    avL P smp (fun s => B s ∘L A s) 0 ≤ ENNReal.ofReal (b ^ 2) * avL P smp A 0 := by
  unfold avL
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hB] with w hw
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (colFn_comp_le A B 0 _ hw)

/-- **(20.8)** for the lower integrals: both factors, the right one by taking adjoints. -/
lemma avL_product_le (hinv : Invariant P smp) (hsmp : Measurable smp) {θ θ₂ : Site → ℂ} (hθ : ∀ v, ‖θ v‖ = 1)
    (hθ₂ : ∀ v, ‖θ₂ v‖ = 1) {T₁ T T₂ : Cond × Mat M → Hil M →L[ℂ] Hil M} {b₁ b₂ : ℝ} (hT : EntryMeas T)
    (hT₂ : EntryMeas T₂) (hc : Covariant P smp θ T) (hc₂ : Covariant P smp θ₂ T₂)
    (h₁ : ∀ᵐ w ∂P, ‖T₁ (smp w)‖ ≤ b₁) (h₂ : ∀ᵐ w ∂P, ‖T₂ (smp w)‖ ≤ b₂) :
    avL P smp (fun s => T₁ s ∘L T s ∘L T₂ s) 0
      ≤ ENNReal.ofReal (b₁ ^ 2) * (ENNReal.ofReal (b₂ ^ 2) * avL P smp T 0) := by
  refine (avL_comp_le h₁).trans (mul_le_mul_right ?_ _)
  have hθθ : ∀ v, ‖θ v * θ₂ v‖ = 1 := fun v => by rw [norm_mul, hθ, hθ₂, one_mul]
  rw [← avL_adjoint hinv hsmp hθθ (hT.comp hT₂) (hc.comp hc₂), ← avL_adjoint hinv hsmp hθ hT hc]
  simp only [ContinuousLinearMap.adjoint_comp]
  refine avL_comp_le ?_
  filter_upwards [h₂] with w hw
  rwa [LinearIsometryEquiv.norm_map]

end Covariant

/-! ### The claim -/

/-- **Claim `AvNormClaim`** (proof of Lemma 20.4). -/
theorem proof : QD.ExistHamLaw.Stmt → QD.AvNormClaim.Stmt := by
  intro hex μc cstar Rdep hμc M Ω _ P c H hP hlaw hH smp τ Meas IsCov col FinAt av adj
  have hsmp : Measurable smp := hH.1.prodMk hH.2.1
  have hinv : Invariant P smp := fun v => map_shiftSample hμc.2.2.2.2.1 (hex.2.1 M) hlaw hH v
  have hfin : ∀ (T : Cond × Mat M → Hil M →L[ℂ] Hil M) (y : Site), EntryMeas T →
      (FinAt T y ↔ avL P smp T y ≠ ∞) := by
    intro T y hT
    refine ⟨fun h => (integrable_colFn_iff hsmp hT y).1 h.2, fun h => ?_⟩
    exact ⟨ae_of_all _ fun w => (hasSum_column (T (smp w)) y).summable, (integrable_colFn_iff hsmp hT y).2 h⟩
  have hint : ∀ (T : Cond × Mat M → Hil M →L[ℂ] Hil M) (y : Site), EntryMeas T →
      ∫ w, col T y w ∂P = (avL P smp T y).toReal := fun T y hT => integral_colFn hsmp hT y
  have hav : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, EntryMeas T → av T = (avL P smp T 0).toReal :=
    fun T hT => hint T 0 hT
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rintro T T' ⟨θ, hθ, hc⟩ ⟨θ', hθ', hc'⟩
    refine ⟨⟨fun v => star (θ v), fun v => ?_, Covariant.adjoint (smp := smp) hc⟩,
      ⟨fun v => θ v * θ' v, fun v => ?_, Covariant.comp (smp := smp) hc hc'⟩⟩
    · rw [norm_star, hθ]
    · rw [norm_mul, hθ, hθ', one_mul]
  · rintro T hM ⟨θ, hθ, hc⟩ h0
    have hT := entryMeas_of_block hM
    have h0' := (hfin T 0 hT).1 h0
    have hsite := avL_site hinv hsmp hθ hT hc
    have hadj := avL_adjoint hinv hsmp hθ hT hc
    refine ⟨fun y => ⟨(hfin T y hT).2 (by rwa [hsite]), ?_⟩, (hfin _ 0 hT.adjoint).2 (by rwa [hadj]), ?_⟩
    · rw [hint T y hT, hav T hT, hsite]
    · change av (fun s => ContinuousLinearMap.adjoint (T s)) = av T
      rw [hav _ hT.adjoint, hav T hT, hadj]
  · intro T₁ T T₂ b₁ b₂ hM₁ hM hM₂ _ hcov hcov₂ h₁ h₂ h0 T₃
    obtain ⟨θ, hθ, hc⟩ := hcov
    obtain ⟨θ₂, hθ₂, hc₂⟩ := hcov₂
    have hT := entryMeas_of_block hM
    have hT₂ := entryMeas_of_block hM₂
    have hT₃ : EntryMeas T₃ := (entryMeas_of_block hM₁).comp (hT.comp hT₂)
    have hle : avL P smp T₃ 0 ≤ ENNReal.ofReal (b₁ ^ 2) * (ENNReal.ofReal (b₂ ^ 2) * avL P smp T 0) :=
      avL_product_le hinv hsmp hθ hθ₂ hT hT₂ hc hc₂ h₁ h₂
    have htop : ENNReal.ofReal (b₁ ^ 2) * (ENNReal.ofReal (b₂ ^ 2) * avL P smp T 0) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hfin T 0 hT).1 h0))
    refine ⟨(hfin T₃ 0 hT₃).2 (ne_top_of_le_ne_top htop hle), ?_⟩
    have hb₁ : 0 ≤ b₁ := by
      obtain ⟨w, hw⟩ := h₁.exists
      exact (norm_nonneg _).trans hw
    have hb₂ : 0 ≤ b₂ := by
      obtain ⟨w, hw⟩ := h₂.exists
      exact (norm_nonneg _).trans hw
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _), ← hav T₃ hT₃, ← hav T hT, ← mul_assoc, ← mul_pow] at hreal
    refine (Real.sqrt_le_sqrt hreal).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hb₁ hb₂)]

end QD.AvNormClaim
