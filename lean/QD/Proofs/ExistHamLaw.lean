module

public import QD.Statements.Exist.ExistHamLaw
public import QD.Defs.Model.Examples
public import QD.Lib.Walk
public import QD.Lib.WalkNonneg
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The law `hamLaw` is the law (H) (Theorem 1, §1.2)

`H_ab` is a function of the two independent standard Gaussians `g(a,b)`, `g(b,a)`: its real and imaginary parts are
`σ_ab/2` times their sum and difference, and index pairs no two of which are transposes of each other use disjoint noise
coordinates. The position measure of a unit vector has mass `∑_x ‖P_x v‖² = ‖v‖² = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.ExistHamLaw

open QD.Lib.WalkNonneg

variable {M : ℕ} {c : Cond}

/-- The law of the independent standard Gaussians from which `hamLaw` is built. -/
noncomputable def noiseLaw (M : ℕ) : Measure ((Site × Fin M) × (Site × Fin M) → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 1

instance noiseLaw.instIsProbabilityMeasure : IsProbabilityMeasure (noiseLaw M) := by
  unfold noiseLaw
  infer_instance

lemma hamLaw_eq (M : ℕ) (c : Cond) : hamLaw M c = (noiseLaw M).map (hamOfNoise M c) :=
  rfl

lemma hasLaw_noise (j : (Site × Fin M) × (Site × Fin M)) :
    HasLaw (fun g => g j) (gaussianReal 0 1) (noiseLaw M) :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

lemma indepFun_noise {i j : (Site × Fin M) × (Site × Fin M)} (h : i ≠ j) :
    IndepFun (fun g => g i) (fun g => g j) (noiseLaw M) :=
  (iIndepFun_infinitePi (P := fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1)
    (X := fun _ x => x) fun _ => measurable_id).indepFun h

/-! ### The entries -/

lemma re_hamOfNoise (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).re = entrySd M c a b / 2 * (g (a, b) + g (b, a)) := by
  simp only [hamOfNoise, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma im_hamOfNoise (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).im = entrySd M c a b / 2 * (g (a, b) - g (b, a)) := by
  simp only [hamOfNoise, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma sq_entrySd (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (a b : Site × Fin M) :
    entrySd M c a b ^ 2 = walk c a.1 b.1 / M :=
  Real.sq_sqrt (div_nonneg (walk_nonneg hc hdeg _ _) (Nat.cast_nonneg M))

/-- A multiple of a centred Gaussian variable. -/
lemma map_const_mul_of_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℝ} {v w : NNReal}
    (hZ : HasLaw Z (gaussianReal 0 v) P) (t : ℝ) (h : t ^ 2 * v = w) :
    P.map (fun ω => t * Z ω) = gaussianReal 0 w := by
  rw [(gaussianReal_const_mul hZ t).map_eq, mul_zero]
  congr 1
  exact NNReal.eq h

lemma hasLaw_add_noise {i j : (Site × Fin M) × (Site × Fin M)} (h : i ≠ j) :
    HasLaw (fun g => g i + g j) (gaussianReal 0 2) (noiseLaw M) := by
  refine ⟨by fun_prop, ?_⟩
  have := gaussianReal_add_gaussianReal_of_indepFun (indepFun_noise h) (hasLaw_noise i) (hasLaw_noise j)
  rwa [add_zero, one_add_one_eq_two] at this

lemma hasLaw_sub_noise {i j : (Site × Fin M) × (Site × Fin M)} (h : i ≠ j) :
    HasLaw (fun g => g i - g j) (gaussianReal 0 2) (noiseLaw M) := by
  refine ⟨by fun_prop, ?_⟩
  have hn := gaussianReal_neg (hasLaw_noise (M := M) j)
  have hi : IndepFun (fun g => g i) (fun g => -g j) (noiseLaw M) :=
    (indepFun_noise h).comp measurable_id measurable_neg
  have := gaussianReal_add_gaussianReal_of_indepFun hi (hasLaw_noise i) hn
  rw [neg_zero, add_zero, one_add_one_eq_two] at this
  simpa only [sub_eq_add_neg, Pi.add_def] using this

/-- The sum and the difference of two independent standard Gaussians are independent. -/
lemma indepFun_add_sub_noise {i j : (Site × Fin M) × (Site × Fin M)} (h : i ≠ j) :
    IndepFun (fun g => g i + g j) (fun g => g i - g j) (noiseLaw M) := by
  have hi := hasLaw_noise (M := M) i
  have hj := hasLaw_noise (M := M) j
  have gi := hi.hasGaussianLaw
  have gj := hj.hasGaussianLaw
  have joint := (indepFun_noise h).hasGaussianLaw gi gj
  refine HasGaussianLaw.indepFun_of_covariance_eq_zero
    (joint.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))) ?_
  have mi := gi.memLp_two
  have mj := gj.memLp_two
  have vi : Var[fun g => g i; noiseLaw M] = 1 := by
    rw [hi.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have vj : Var[fun g => g j; noiseLaw M] = 1 := by
    rw [hj.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  change covariance ((fun g => g i) + (fun g => g j)) ((fun g => g i) - (fun g => g j)) (noiseLaw M) = 0
  rw [covariance_add_left mi mj (mi.sub mj), covariance_sub_right mi mi mj, covariance_sub_right mj mi mj,
    covariance_self mi.aemeasurable, covariance_self mj.aemeasurable, vi, vj, covariance_comm]
  ring

/-! ### Transport to `hamLaw` -/

lemma measurable_entry (a b : Site × Fin M) : Measurable fun H : Mat M => H a b :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

lemma map_hamLaw {β : Type*} [MeasurableSpace β] {f : Mat M → β} (hf : Measurable f) :
    (hamLaw M c).map f = (noiseLaw M).map (fun g => f (hamOfNoise M c g)) := by
  rw [hamLaw_eq, Measure.map_map hf (QD.ModelExamples.measurable_hamOfNoise M c)]
  rfl

lemma ae_hamLaw {p : Mat M → Prop} (hp : MeasurableSet {H | p H}) (h : ∀ g, p (hamOfNoise M c g)) :
    ∀ᵐ H ∂hamLaw M c, p H := by
  rw [hamLaw_eq]
  exact (ae_map_iff (QD.ModelExamples.measurable_hamOfNoise M c).aemeasurable hp).2 (ae_of_all _ h)

lemma indepFun_hamLaw {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : Mat M → β} {f' : Mat M → γ}
    (hf : Measurable f) (hf' : Measurable f')
    (h : IndepFun (fun g => f (hamOfNoise M c g)) (fun g => f' (hamOfNoise M c g)) (noiseLaw M)) :
    IndepFun f f' (hamLaw M c) := by
  have hm := QD.ModelExamples.measurable_hamOfNoise M c
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hf'.aemeasurable, map_hamLaw (hf.prodMk hf'),
    map_hamLaw hf, map_hamLaw hf']
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hm).aemeasurable (hf'.comp hm).aemeasurable).1 h

lemma iIndepFun_hamLaw {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Mat M → β i}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun (fun i g => f i (hamOfNoise M c g)) (noiseLaw M)) :
    iIndepFun f (hamLaw M c) := by
  have hm := QD.ModelExamples.measurable_hamOfNoise M c
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  rw [hamLaw_eq, Measure.map_apply hm (S.measurableSet_biInter fun i hi => hf i (hsets i hi)), Set.preimage_iInter₂]
  exact (h S hsets).trans (Finset.prod_congr rfl fun i hi => (Measure.map_apply hm (hf i (hsets i hi))).symm)

/-- (N4): entries at index pairs no two of which are transposes use disjoint noise coordinates. -/
lemma iIndepFun_entries (U : Set ((Site × Fin M) × (Site × Fin M))) (hU : ∀ p ∈ U, ∀ q ∈ U, q = p.swap → p = q) :
    iIndepFun (fun (p : U) g => hamOfNoise M c g p.1.1 p.1.2) (noiseLaw M) := by
  let κ : U → Type := fun p => {j : (Site × Fin M) × (Site × Fin M) // j = p.1 ∨ j = p.1.swap}
  let f : (Σ p : U, κ p) → (Site × Fin M) × (Site × Fin M) := fun s => s.2.1
  have hf : Function.Injective f := by
    rintro ⟨p, j, hj⟩ ⟨q, k, hk⟩ h
    change j = k at h
    subst h
    have hpq : p = q := by
      refine Subtype.ext ?_
      rcases hj with hj | hj <;> rcases hk with hk | hk
      · exact hj.symm.trans hk
      · exact (hU q.1 q.2 p.1 p.2 (hj.symm.trans hk)).symm
      · exact hU p.1 p.2 q.1 q.2 (hk.symm.trans hj)
      · exact Prod.swap_injective (hj.symm.trans hk)
    subst hpq
    rfl
  let Φ : ((Site × Fin M) × (Site × Fin M) → ℝ) → (p : U) → κ p → ℝ := fun g _ j => g j.1
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun _ => Measurable.of_eval fun j => measurable_pi_apply j.1
  have hmap : (noiseLaw M).map Φ =
      Measure.infinitePi fun p : U => Measure.infinitePi fun _ : κ p => gaussianReal 0 1 := by
    have e : Φ = MeasurableEquiv.piCurry (fun (p : U) (_ : κ p) => ℝ) ∘ fun g s => g (f s) := rfl
    have hr : Measurable fun (g : (Site × Fin M) × (Site × Fin M) → ℝ) (s : Σ p : U, κ p) => g (f s) :=
      Measurable.of_eval fun s => measurable_pi_apply (f s)
    rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) hr, noiseLaw,
      Measure.map_infinitePi_infinitePi_of_inj hf]
    exact Measure.infinitePi_map_piCurry (X := fun (p : U) (_ : κ p) => ℝ) fun _ _ => gaussianReal 0 1
  have hblock : iIndepFun (fun (p : U) g => Φ g p) (noiseLaw M) := by
    have hp : ∀ p, Measurable fun g => Φ g p := fun p => (measurable_pi_apply p).comp hΦ
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hp]
    refine hmap.trans (congrArg Measure.infinitePi (funext fun p => ?_))
    change _ = (noiseLaw M).map (Function.eval p ∘ Φ)
    rw [← Measure.map_map (measurable_pi_apply p) hΦ, hmap, Measure.infinitePi_map_eval]
  refine hblock.comp (fun p v => ((entrySd M c p.1.1 p.1.2 / 2 : ℝ) : ℂ) *
    (((v ⟨p.1, Or.inl rfl⟩ + v ⟨p.1.swap, Or.inr rfl⟩ : ℝ) : ℂ) +
      Complex.I * ((v ⟨p.1, Or.inl rfl⟩ - v ⟨p.1.swap, Or.inr rfl⟩ : ℝ) : ℂ))) fun p => ?_
  fun_prop

/-! ### Measurability in the field -/

lemma measurable_walk (x y : Site) : Measurable fun c : Cond => walk c x y := by
  have h : ∀ (z : Site) (j : Fin 3), Measurable fun c : Cond => c z j := fun z j =>
    (measurable_pi_apply j).comp (measurable_pi_apply z)
  unfold walk Cond.degree Cond.bond
  by_cases hxy : x = y
  · simp only [ite_eq_left hxy]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ => (h _ _).add (h _ _))
  · simp only [ite_eq_right hxy]
    refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_
    · exact Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const
    · exact Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const

lemma measurable_hamOfNoise_field (M : ℕ) :
    Measurable fun p : Cond × ((Site × Fin M) × (Site × Fin M) → ℝ) => hamOfNoise M p.1 p.2 := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  have hsd : Measurable fun p : Cond × ((Site × Fin M) × (Site × Fin M) → ℝ) => entrySd M p.1 a b :=
    (((measurable_walk a.1 b.1).comp measurable_fst).div_const _).sqrt
  have hg : ∀ j, Measurable fun p : Cond × ((Site × Fin M) × (Site × Fin M) → ℝ) => p.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  unfold hamOfNoise
  exact (Complex.measurable_ofReal.comp (hsd.div_const _)).mul
    ((Complex.measurable_ofReal.comp ((hg _).add (hg _))).add
      (measurable_const.mul (Complex.measurable_ofReal.comp ((hg _).sub (hg _)))))

lemma measurable_hamLaw_apply (M : ℕ) {B : Set (Mat M)} (hB : MeasurableSet B) :
    Measurable fun c : Cond => hamLaw M c B := by
  have h : (fun c : Cond => hamLaw M c B) = fun c => noiseLaw M
      (Prod.mk c ⁻¹' ((fun p : Cond × ((Site × Fin M) × (Site × Fin M) → ℝ) => hamOfNoise M p.1 p.2) ⁻¹' B)) := by
    funext c
    rw [hamLaw_eq, Measure.map_apply (QD.ModelExamples.measurable_hamOfNoise M c) hB]
    rfl
  rw [h]
  exact measurable_measure_prodMk_left (measurable_hamOfNoise_field M hB)

/-! ### Nearest neighbours -/

lemma walk_eq_zero_of_far {x y : Site} (hxy : x ≠ y) (h : ¬ IsNNBond x y) : walk c x y = 0 := by
  have hb : ∀ (z : Site) (j : Fin 3), IsNNBond z (z + coordVec j) ∧ IsNNBond (z + coordVec j) z := by
    intro z j
    constructor <;>
      · unfold IsNNBond
        simp [coordVec, Pi.single_apply, apply_ite Int.natAbs]
  unfold walk Cond.bond
  rw [ite_eq_right hxy]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ¬ y = x + coordVec j := fun e => h (e ▸ (hb x j).1)
  have h2 : ¬ x = y + coordVec j := fun e => h (e ▸ (hb y j).2)
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

lemma finite_support_column {H : Mat M}
    (hH : ∀ a b : Site × Fin M, a.1 ≠ b.1 → ¬ IsNNBond a.1 b.1 → H a b = 0) (b : Site × Fin M) :
    (Function.support fun a => H a b).Finite := by
  refine ((Finset.Icc (b.1 - 1) (b.1 + 1)).finite_toSet.prod (Set.finite_univ (α := Fin M))).subset fun a ha => ?_
  refine ⟨?_, Set.mem_univ _⟩
  have hnear : a.1 = b.1 ∨ IsNNBond a.1 b.1 := by
    by_contra hcon
    push Not at hcon
    exact ha (hH a b hcon.1 hcon.2)
  have hle : ∀ i, (a.1 i - b.1 i).natAbs ≤ 1 := by
    intro i
    rcases hnear with h | h
    · simp [h]
    · exact (Finset.single_le_sum (f := fun i => (a.1 i - b.1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans h.le
  rw [Finset.coe_Icc]
  constructor <;> intro i <;> have := hle i <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] <;> omega

/-! ### The position measure -/

/-- `P_x v` has the amplitudes of `v` at the site `x`. -/
lemma siteProjection_eq_sum (x : Site) (v : Hil M) :
    siteProjection M x v = ∑ o : Fin M, lp.single 2 (x, o) (v (x, o)) := by
  classical
  have hs : ∀ (o : Fin M) (z : ℂ), lp.single (E := fun _ : Site × Fin M => ℂ) 2 (x, o) z = z • basisVec x o := by
    intro o z
    rw [basisVec, ← lp.single_smul, smul_eq_mul, mul_one]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · refine Submodule.sum_mem _ fun o _ => ?_
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  · have h : siteSubspace M x ≤ (ℂ ∙ (v - ∑ o : Fin M, lp.single 2 (x, o) (v (x, o))))ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨o, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [← inner_conj_symm, basisVec, lp.inner_single_left, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum,
        Finset.sum_apply, Finset.sum_eq_single o]
      · simp
      · intro o' _ ho'
        exact lp.single_apply_ne (E := fun _ : Site × Fin M => ℂ) 2 (x, o') _
          fun e => ho' (Prod.ext_iff.1 e).2.symm
      · exact fun h => absurd (Finset.mem_univ _) h
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h hw)

lemma sq_norm_siteProjection (x : Site) (v : Hil M) :
    ‖siteProjection M x v‖ ^ 2 = ∑ o : Fin M, ‖v (x, o)‖ ^ 2 := by
  classical
  have h := lp.norm_sum_single (E := fun _ : Site × Fin M => ℂ) (p := 2) (by norm_num) v
    (Finset.univ.map ⟨fun o : Fin M => (x, o), Prod.mk_right_injective x⟩)
  rw [Finset.sum_map, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk, ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [siteProjection_eq_sum]
  exact h

lemma hasSum_sq_norm_siteProjection (v : Hil M) :
    HasSum (fun x : Site => ‖siteProjection M x v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  refine h.prod_fiberwise fun x => ?_
  rw [sq_norm_siteProjection]
  exact hasSum_fintype _

lemma isProbabilityMeasure_posMeasure {v : Hil M} (hv : ‖v‖ = 1) (r : ℝ) :
    IsProbabilityMeasure (posMeasure M v r) := by
  refine ⟨?_⟩
  have h := hasSum_sq_norm_siteProjection v
  rw [posMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq, hv, one_pow, ENNReal.ofReal_one]

/-- **Claim `ExistHamLaw`** (Theorem 1, §1.2). -/
theorem proof : QD.ExistHamLaw.Stmt := by
  refine ⟨?_, fun M B hB => measurable_hamLaw_apply M hB, fun M v hv r => isProbabilityMeasure_posMeasure hv r⟩
  intro cstar hcs _ c hc hdeg M _ μH
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hre : ∀ a b : Site × Fin M, Measurable fun H : Mat M => (H a b).re := fun a b =>
    Complex.measurable_re.comp (measurable_entry a b)
  have him : ∀ a b : Site × Fin M, Measurable fun H : Mat M => (H a b).im := fun a b =>
    Complex.measurable_im.comp (measurable_entry a b)
  refine ⟨QD.ModelExamples.hamLaw.instIsProbabilityMeasure M c, ?_, fun a => ⟨?_, ?_⟩, fun a b hab => ?_,
    fun U hU => iIndepFun_hamLaw (fun p => measurable_entry _ _) (iIndepFun_entries U hU), ?_⟩
  · refine ae_hamLaw ?_ fun g a b => ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        measurableSet_eq_fun (measurable_entry b a) (Complex.continuous_conj.measurable.comp (measurable_entry a b))
    · refine Complex.ext ?_ ?_
      · rw [Complex.conj_re, re_hamOfNoise, re_hamOfNoise, entrySd, entrySd, QD.ModelExamples.walk_symm, add_comm]
      · rw [Complex.conj_im, im_hamOfNoise, im_hamOfNoise, entrySd, entrySd, QD.ModelExamples.walk_symm]
        ring
  · refine ae_hamLaw (measurableSet_eq_fun (him a a) measurable_const) fun g => ?_
    rw [im_hamOfNoise, sub_self, mul_zero]
  · have e : (fun g => (hamOfNoise M c g a a).re) = fun g => entrySd M c a a * g (a, a) := by
      funext g
      rw [re_hamOfNoise]
      ring
    rw [map_hamLaw (hre a a), e]
    refine map_const_mul_of_law (hasLaw_noise _) _ ?_
    rw [sq_entrySd hc0 hdeg, NNReal.coe_one, mul_one,
      Real.coe_toNNReal _ (div_nonneg (walk_nonneg hc0 hdeg _ _) (Nat.cast_nonneg M))]
  · have hne : ((a, b) : (Site × Fin M) × (Site × Fin M)) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
    have hv : (entrySd M c a b / 2) ^ 2 * ((2 : NNReal) : ℝ) = Real.toNNReal (walk c a.1 b.1 / (2 * M)) := by
      rw [Real.coe_toNNReal _ (div_nonneg (walk_nonneg hc0 hdeg _ _) (by positivity)), div_pow,
        sq_entrySd hc0 hdeg, NNReal.coe_ofNat]
      ring
    refine ⟨?_, ?_, indepFun_hamLaw (hre a b) (him a b) ?_⟩
    · rw [map_hamLaw (hre a b)]
      simp only [re_hamOfNoise]
      exact map_const_mul_of_law (hasLaw_add_noise hne) _ hv
    · rw [map_hamLaw (him a b)]
      simp only [im_hamOfNoise]
      exact map_const_mul_of_law (hasLaw_sub_noise hne) _ hv
    · simp only [re_hamOfNoise, im_hamOfNoise]
      exact (indepFun_add_sub_noise hne).comp (measurable_const_mul (entrySd M c a b / 2))
        (measurable_const_mul (entrySd M c a b / 2))
  · have hz : ∀ g, ∀ a b : Site × Fin M, a.1 ≠ b.1 → ¬ IsNNBond a.1 b.1 → hamOfNoise M c g a b = 0 := by
      intro g a b h1 h2
      simp [hamOfNoise, entrySd, walk_eq_zero_of_far h1 h2]
    have hmeas : MeasurableSet {H : Mat M |
        ∀ a b : Site × Fin M, a.1 ≠ b.1 → ¬ IsNNBond a.1 b.1 → H a b = 0} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_entry a b) measurable_const
    filter_upwards [ae_hamLaw (c := c) hmeas hz] with H hH
    exact ⟨hH, finite_support_column hH⟩

end QD.ExistHamLaw
