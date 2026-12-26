module

public import QD.Lib.ResolventLimit
public import QD.Lib.GoodShift
public import QD.Lib.ColumnParseval
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Library: one Borel calculus for every matrix, measurable and translation covariant

proof of Lemma 20.4 uses the functions of `H` as random operators. `psi h` is a Borel calculus of `h` for every
good matrix `h` (`QD.Lib.ResolventLimit.Good`) and `0` otherwise. For continuous compactly supported functions:

* `calc_unique`: every Borel calculus of a good matrix agrees with `psi` (Stieltjes inversion, `tendsto_stieltjes`);
* `measurable_entry_psi`: the matrix entries of `f(H)` are measurable in `H`;
* `psi_shift`: translating the matrix conjugates `f(H)` by the translation of `ℓ²(ℤ³ × Fin M)`.

`EntryMeasurable`: compositions and forms of operator-valued functions with measurable entries are measurable.

Taken from `QD.Proofs.IncrementsTime.Calculus` and `.Shift`, with the uniqueness of the calculus on these functions
proved here instead of assumed.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Real

namespace QD.Lib.MatrixCalculus

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

variable {M : ℕ} {h : Mat M} {f : ℝ → ℂ}

open Classical in
/-- A Borel calculus of the matrix `h`, chosen on the good matrices, and `0` elsewhere. -/
noncomputable def psi (h : Mat M) : (ℝ → ℂ) → Hil M →L[ℂ] Hil M :=
  if hg : QD.Lib.ResolventLimit.Good h then Classical.choose hg.exists_calculus else 0

lemma psi_calc (g : QD.Lib.ResolventLimit.Good h) : IsBorelCalculus (hamOp h).closure (psi h) := by
  unfold psi
  rw [dite_eq_left g]
  exact Classical.choose_spec g.exists_calculus

lemma psi_bad (hg : ¬ QD.Lib.ResolventLimit.Good h) (f : ℝ → ℂ) : psi h f = 0 := by
  unfold psi
  rw [dite_eq_right hg]
  rfl

/-- The resolvent symbol. -/
noncomputable def rsym (z : ℂ) (s : ℝ) : ℂ :=
  ((s : ℂ) - z)⁻¹

lemma norm_rsym_le {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) : ‖rsym z s‖ ≤ |z.im|⁻¹ := by
  rw [rsym, norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  have k := Complex.abs_im_le_norm ((s : ℂ) - z)
  rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at k

lemma measurable_rsym (z : ℂ) : Measurable (rsym z) :=
  (Complex.measurable_ofReal.sub_const _).inv

lemma integrable_rsym (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) : Integrable (rsym z) μ :=
  Integrable.of_bound (measurable_rsym _).aestronglyMeasurable _ (ae_of_all _ (norm_rsym_le hz))

lemma res_bad (g : ¬ QD.Lib.ResolventLimit.Good h) (z : ℂ) (a b : Site × Fin M) : res z a b h = 0 := by
  have e : (fun k => truncRes z a b k h) = fun _ => (0 : ℂ) := funext fun k => dite_eq_right fun c => g c.1
  rw [res, e, tendsto_const_nhds.limUnder_eq]

/-- The Poisson average of `f` at height `η` about `s`. -/
noncomputable def poissonAvg (f : ℝ → ℂ) (η s : ℝ) : ℂ :=
  (π⁻¹ : ℝ) • ∫ t : ℝ, (1 + t ^ 2)⁻¹ • f (s + η * t)

lemma integral_poisson (f : ℝ → ℂ) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∫ l : ℝ, (π⁻¹ * (η / ((s - l) ^ 2 + η ^ 2))) • f l = poissonAvg f η s := by
  set F : ℝ → ℂ := fun l => (π⁻¹ * (η / ((s - l) ^ 2 + η ^ 2))) • f l with hF
  have h1 : ∫ l, F l = ∫ l, F (s + l) := (integral_add_left_eq_self F s).symm
  have h2 : ∫ t, F (s + η * t) = |η⁻¹| • ∫ l, F (s + l) :=
    Measure.integral_comp_mul_left (fun l => F (s + l)) η
  have h3 : ∫ l, F (s + l) = η • ∫ t, F (s + η * t) := by
    rw [h2, abs_of_pos (inv_pos.2 hη), smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
  rw [h1, h3, poissonAvg, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hF, smul_smul]
  congr 1
  have e : (s - (s + η * t)) ^ 2 + η ^ 2 = η ^ 2 * (1 + t ^ 2) := by ring
  rw [e]
  field_simp

lemma tendsto_poissonAvg (hf : Continuous f) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (s : ℝ) : Tendsto (fun n => poissonAvg f (η n) s) atTop (𝓝 (f s)) := by
  have key : Tendsto (fun n => ∫ t : ℝ, (1 + t ^ 2)⁻¹ • f (s + η n * t)) atTop
      (𝓝 (∫ t : ℝ, (1 + t ^ 2)⁻¹ • f s)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => (1 + t ^ 2)⁻¹ * B)
      (fun n => ?_) (integrable_inv_one_add_sq.mul_const _) (fun n => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => ?_)
    · have c : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun t => by positivity
      exact (c.smul (hf.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
    · have h0 : Tendsto (fun n => s + η n * t) atTop (𝓝 s) := by
        simpa using (hη.mul_const t).const_add s
      exact ((hf.tendsto s).comp h0).const_smul _
  rw [integral_smul_const, integral_univ_inv_one_add_sq] at key
  have k := key.const_smul (π⁻¹ : ℝ)
  rwa [smul_smul, inv_mul_cancel₀ Real.pi_ne_zero, one_smul] at k

lemma norm_poissonAvg_le {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) (η s : ℝ) : ‖poissonAvg f η s‖ ≤ B := by
  have h1 : ‖∫ t : ℝ, (1 + t ^ 2)⁻¹ • f (s + η * t)‖ ≤ π * B := by
    refine (norm_integral_le_of_norm_le (g := fun t => (1 + t ^ 2)⁻¹ * B)
      (integrable_inv_one_add_sq.mul_const _) (ae_of_all _ fun t => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
    · rw [integral_mul_const, integral_univ_inv_one_add_sq]
  rw [poissonAvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 Real.pi_pos.le)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

lemma continuous_poissonAvg (hf : Continuous f) {B : ℝ} (hB : ∀ s, ‖f s‖ ≤ B) (η : ℝ) :
    Continuous (poissonAvg f η) := by
  refine Continuous.const_smul (c := (π⁻¹ : ℝ)) ?_
  refine continuous_of_dominated (bound := fun t => (1 + t ^ 2)⁻¹ * B) (fun s => ?_)
    (fun s => ae_of_all _ fun t => ?_) (integrable_inv_one_add_sq.mul_const _) (ae_of_all _ fun t => ?_)
  · have c : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun t => by positivity
    exact (c.smul (hf.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  · exact (hf.comp (continuous_id.add continuous_const)).const_smul ((1 + t ^ 2)⁻¹ : ℝ)

/-- The difference of the two resolvent symbols is the Poisson kernel. -/
lemma rsym_sub (s l : ℝ) {η : ℝ} (hη : 0 < η) :
    (2 * π * Complex.I)⁻¹ * (rsym ((l : ℂ) + (η : ℂ) * Complex.I) s -
      rsym ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) s) = ((π⁻¹ * (η / ((s - l) ^ 2 + η ^ 2)) : ℝ) : ℂ) := by
  have h1 : (s : ℂ) - ((l : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := fun k => hη.ne' (by
    have := congrArg Complex.im k
    simpa using this)
  have h2 : (s : ℂ) - ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) ≠ 0 := fun k => hη.ne' (by
    have := congrArg Complex.im k
    simpa using this)
  have h3 : ((s : ℂ) - l) ^ 2 + (η : ℂ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < (s - l) ^ 2 + η ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : rsym ((l : ℂ) + (η : ℂ) * Complex.I) s - rsym ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) s =
      2 * Complex.I * η / (((s : ℂ) - l) ^ 2 + (η : ℂ) ^ 2) := by
    rw [rsym, rsym, inv_sub_inv h1 h2]
    congr 1
    · push_cast
      ring
    · push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  rw [e]
  push_cast
  field_simp

/-! ### Stieltjes inversion -/

/-- The imaginary parts of the points at which the resolvent is read. -/
lemma im_add_mul_I (l σ : ℝ) : ((l : ℂ) + (σ : ℂ) * Complex.I).im = σ := by
  simp

/-- The average of `f` against the jump of the Stieltjes transform `F` across the real axis at height `η`. -/
noncomputable def jumpAvg (f : ℝ → ℂ) (F : ℂ → ℂ) (η : ℝ) : ℂ :=
  ∫ l : ℝ, f l * ((2 * π * Complex.I)⁻¹ *
    (F ((l : ℂ) + (η : ℂ) * Complex.I) - F ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I)))

lemma jumpAvg_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Continuous f) (hc : HasCompactSupport f) {η : ℝ}
    (hη : 0 < η) : jumpAvg f (fun z => ∫ s, rsym z s ∂μ) η = ∫ s, poissonAvg f η s ∂μ := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  set K : ℝ → ℝ → ℂ := fun l s => (π⁻¹ * (η / ((s - l) ^ 2 + η ^ 2))) • f l with hK
  have him : ∀ l : ℝ, ((l : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 ∧ ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I).im ≠ 0 :=
    fun l => ⟨by simpa using hη.ne', by simpa using hη.ne'⟩
  have h1 : ∀ l : ℝ, f l * ((2 * π * Complex.I)⁻¹ * ((∫ s, rsym ((l : ℂ) + (η : ℂ) * Complex.I) s ∂μ) -
      ∫ s, rsym ((l : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) s ∂μ)) = ∫ s, K l s ∂μ := by
    intro l
    rw [← integral_sub (integrable_rsym μ (him l).1) (integrable_rsym μ (him l).2), ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [hK, Complex.real_smul]
    rw [rsym_sub s l hη, mul_comm]
  have hint : Integrable (Function.uncurry K) (volume.prod μ) := by
    refine Integrable.mono' (g := fun p : ℝ × ℝ => (‖f p.1‖ * (π⁻¹ * η⁻¹)) * 1)
      ((hfi.norm.mul_const _).mul_prod (integrable_const (1 : ℝ))) ?_ (ae_of_all _ fun p => ?_)
    · have c : Continuous (Function.uncurry K) := by
        have hd : ∀ p : ℝ × ℝ, (p.2 - p.1) ^ 2 + η ^ 2 ≠ 0 := fun p =>
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
        exact (continuous_const.mul (continuous_const.div
          (((continuous_snd.sub continuous_fst).pow 2).add continuous_const) hd)).smul (hf.comp continuous_fst)
      exact c.aestronglyMeasurable
    · have hk : η / ((p.2 - p.1) ^ 2 + η ^ 2) ≤ η⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
        nlinarith only [sq_nonneg (p.2 - p.1)]
      rw [Function.uncurry, hK, mul_one, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm ‖f p.1‖]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (norm_nonneg _)
  simp only [jumpAvg, h1]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun s => integral_poisson f hη s)

/-- **Stieltjes inversion**: a finite measure integrates a continuous compactly supported function through its Stieltjes
transform alone. -/
lemma tendsto_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => jumpAvg f (fun z => ∫ s, rsym z s ∂μ) (1 / ((n : ℝ) + 1))) atTop (𝓝 (∫ s, f s ∂μ)) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf
  have e : ∀ n : ℕ, jumpAvg f (fun z => ∫ s, rsym z s ∂μ) (1 / ((n : ℝ) + 1)) =
      ∫ s, poissonAvg f (1 / ((n : ℝ) + 1)) s ∂μ := fun n => jumpAvg_eq μ hf hc (by positivity)
  simp only [e]
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (continuous_poissonAvg hf hB _).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun s => norm_poissonAvg_le hB _ s)
    (ae_of_all _ fun s => tendsto_poissonAvg hf hB tendsto_one_div_add_atTop_nhds_zero_nat s)

/-! ### The quadratic form of the resolvent -/

/-- The quadratic form of the resolvent at `e_a + w e_b`, as a function of the matrix alone. -/
noncomputable def resForm (w : ℂ) (a b : Site × Fin M) (z : ℂ) (h : Mat M) : ℂ :=
  res z a a h + w * res z a b h + conj w * res z b a h + conj w * w * res z b b h

lemma resForm_eq (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (w : ℂ) (a b : Site × Fin M) {z : ℂ} (hz : z.im ≠ 0) :
    resForm w a b z h = ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2,
      Φ (rsym z) (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ := by
  have e : ∀ u v : Site × Fin M, res z u v h = ⟪basisVec u.1 u.2, Φ (rsym z) (basisVec v.1 v.2)⟫_ℂ :=
    fun u v => res_eq g hΦ hz u v
  simp only [resForm, e, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  ring

/-- **The form of `f(H)` is the limit of the resolvent averages**, for every Borel calculus of a good matrix. -/
lemma tendsto_resForm (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hf : Continuous f) (hc : HasCompactSupport f) (w : ℂ)
    (a b : Site × Fin M) :
    Tendsto (fun n : ℕ => jumpAvg f (fun z => resForm w a b z h) (1 / ((n : ℝ) + 1))) atTop
      (𝓝 ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2, Φ f (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ) := by
  obtain ⟨μ, hμ, hcal⟩ := hΦ.2 (basisVec a.1 a.2 + w • basisVec b.1 b.2)
  have : IsFiniteMeasure μ := hμ.1
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf
  rw [hcal f hf.measurable ⟨B, hB⟩]
  refine (tendsto_stieltjes μ hf hc).congr fun n => ?_
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have e : ∀ z : ℂ, z.im ≠ 0 → ∫ s, rsym z s ∂μ = resForm w a b z h := fun z hz => by
    rw [resForm_eq g hΦ w a b hz, hcal _ (measurable_rsym z) ⟨_, norm_rsym_le hz⟩]
  unfold jumpAvg
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  rw [e _ (by rw [im_add_mul_I]; exact hη.ne'), e _ (by rw [im_add_mul_I]; exact neg_ne_zero.2 hη.ne')]

/-- A form `⟨e_a, T e_b⟩` by polarization from the forms at `e_a + w e_b`. -/
lemma entry_eq_polarization (T : Hil M →L[ℂ] Hil M) (u v : Hil M) :
    ⟪u, T v⟫_ℂ = ((⟪u + (1 : ℂ) • v, T (u + (1 : ℂ) • v)⟫_ℂ - ⟪u + (-1 : ℂ) • v, T (u + (-1 : ℂ) • v)⟫_ℂ) -
      Complex.I * (⟪u + Complex.I • v, T (u + Complex.I • v)⟫_ℂ -
        ⟪u + (-Complex.I) • v, T (u + (-Complex.I) • v)⟫_ℂ)) / 4 := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_neg,
    map_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Bounded operators on `ℓ²` with the same matrix entries are equal. -/
lemma ext_entries {S T : Hil M →L[ℂ] Hil M}
    (hST : ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, S (basisVec b.1 b.2)⟫_ℂ = ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ) :
    S = T := by
  have hb : ∀ b : Site × Fin M, S (basisVec b.1 b.2) = T (basisVec b.1 b.2) := by
    intro b
    ext a
    have k := hST a b
    rw [basisVec, basisVec, lp.inner_single_left, lp.inner_single_left] at k
    simpa [basisVec] using k
  refine ContinuousLinearMap.ext fun v => ?_
  have hv := lp.hasSum_single (p := 2) (by norm_num) v
  have e : ∀ c : Site × Fin M, S (lp.single 2 c ((v : Site × Fin M → ℂ) c)) =
      T (lp.single 2 c ((v : Site × Fin M → ℂ) c)) := by
    intro c
    have e1 : lp.single (E := fun _ : Site × Fin M => ℂ) 2 c ((v : Site × Fin M → ℂ) c) =
        ((v : Site × Fin M → ℂ) c) • basisVec c.1 c.2 := by
      have e2 : (basisVec c.1 c.2 : Hil M) = lp.single (E := fun _ : Site × Fin M => ℂ) 2 c (1 : ℂ) := rfl
      rw [e2, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [e1, map_smul, map_smul, hb]
  have h1 := hv.mapL S
  have h2 := hv.mapL T
  simp only [e] at h1
  exact h1.unique h2

/-- **The calculus of a good matrix is unique** on continuous compactly supported functions. -/
lemma calc_unique (g : QD.Lib.ResolventLimit.Good h) {Φ Φ' : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hΦ' : IsBorelCalculus (hamOp h).closure Φ') (hf : Continuous f)
    (hc : HasCompactSupport f) : Φ f = Φ' f := by
  have key : ∀ (w : ℂ) (a b : Site × Fin M),
      ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2, Φ f (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ =
        ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2, Φ' f (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ :=
    fun w a b => tendsto_nhds_unique (tendsto_resForm g hΦ hf hc w a b) (tendsto_resForm g hΦ' hf hc w a b)
  refine ext_entries fun a b => ?_
  rw [entry_eq_polarization (Φ f), entry_eq_polarization (Φ' f), key, key, key, key]

/-! ### Measurability in the matrix -/

/-- A function continuous in the parameter and measurable in the point is jointly measurable. -/
lemma stronglyMeasurable_of_param {X : Type*} [MeasurableSpace X] (u : ℝ → X → ℂ)
    (h₁ : ∀ x, Continuous fun l => u l x) (h₂ : ∀ l, StronglyMeasurable (u l)) :
    StronglyMeasurable fun p : X × ℝ => u p.2 p.1 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h₁ h₂).comp_measurable
    (measurable_swap : Measurable (Prod.swap : X × ℝ → ℝ × X))

lemma stronglyMeasurable_resForm (w : ℂ) (a b : Site × Fin M) {σ : ℝ} (hσ : σ ≠ 0) :
    StronglyMeasurable fun p : Mat M × ℝ => resForm w a b ((p.2 : ℂ) + (σ : ℂ) * Complex.I) p.1 := by
  have him : ∀ l : ℝ, ((l : ℂ) + (σ : ℂ) * Complex.I).im = σ := fun l => by simp
  have hcont : ∀ h : Mat M, Continuous fun l : ℝ => resForm w a b ((l : ℂ) + (σ : ℂ) * Complex.I) h := by
    intro h
    have hz : ∀ l : ℝ, ((l : ℂ) + (σ : ℂ) * Complex.I).im ≠ 0 := fun l => by
      rw [him]
      exact hσ
    by_cases g : QD.Lib.ResolventLimit.Good h
    · have e0 : (fun l : ℝ => resForm w a b ((l : ℂ) + (σ : ℂ) * Complex.I) h) =
          fun l : ℝ => ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2,
            psi h (rsym ((l : ℂ) + (σ : ℂ) * Complex.I)) (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ :=
        funext fun l => resForm_eq g (psi_calc g) w a b (hz l)
      rw [e0]
      set ψ : Hil M := basisVec a.1 a.2 + w • basisVec b.1 b.2
      obtain ⟨μ, hμ, hf⟩ := (psi_calc g).2 ψ
      have : IsFiniteMeasure μ := hμ.1
      have e : (fun l : ℝ => ⟪ψ, psi h (rsym ((l : ℂ) + (σ : ℂ) * Complex.I)) ψ⟫_ℂ) =
          fun l : ℝ => ∫ s, rsym ((l : ℂ) + (σ : ℂ) * Complex.I) s ∂μ := by
        funext l
        exact hf _ (measurable_rsym _) ⟨_, norm_rsym_le (hz l)⟩
      rw [e]
      refine continuous_of_dominated (bound := fun _ => |σ|⁻¹) (fun l => (measurable_rsym _).aestronglyMeasurable)
        (fun l => ae_of_all _ fun s => ?_) (integrable_const _) (ae_of_all _ fun s => ?_)
      · have k := norm_rsym_le (z := (l : ℂ) + (σ : ℂ) * Complex.I) (by rw [him]; exact hσ) s
        rwa [him] at k
      · refine Continuous.inv₀ (by fun_prop) fun l k => hσ ?_
        have := congrArg Complex.im k
        simpa using this
    · simp only [resForm, res_bad g, mul_zero, add_zero]
      exact continuous_const
  have hm : ∀ l : ℝ, StronglyMeasurable fun h : Mat M => resForm w a b ((l : ℂ) + (σ : ℂ) * Complex.I) h := by
    intro l
    have k : ((l : ℂ) + (σ : ℂ) * Complex.I).im ≠ 0 := by
      rw [him]
      exact hσ
    exact ((((measurable_res k a a).add ((measurable_res k a b).const_mul _)).add
      ((measurable_res k b a).const_mul _)).add ((measurable_res k b b).const_mul _)).stronglyMeasurable
  exact stronglyMeasurable_of_param (fun (l : ℝ) (h : Mat M) => resForm w a b ((l : ℂ) + (σ : ℂ) * Complex.I) h)
    hcont hm

lemma measurable_form (w : ℂ) (a b : Site × Fin M) (hf : Continuous f) (hc : HasCompactSupport f) :
    Measurable fun h : Mat M => ⟪basisVec a.1 a.2 + w • basisVec b.1 b.2,
      psi h f (basisVec a.1 a.2 + w • basisVec b.1 b.2)⟫_ℂ := by
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hηd
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hm : ∀ n, Measurable fun h : Mat M => jumpAvg f (fun z => resForm w a b z h) (η n) := by
    intro n
    refine (StronglyMeasurable.integral_prod_right' (f := fun p : Mat M × ℝ => f p.2 * ((2 * π * Complex.I)⁻¹ *
      (resForm w a b ((p.2 : ℂ) + (η n : ℂ) * Complex.I) p.1 -
        resForm w a b ((p.2 : ℂ) + ((-η n : ℝ) : ℂ) * Complex.I) p.1))) ?_).measurable
    refine (hf.comp continuous_snd).stronglyMeasurable.mul (stronglyMeasurable_const.mul ?_)
    exact (stronglyMeasurable_resForm w a b (hη n).ne').sub
      (stronglyMeasurable_resForm w a b (neg_ne_zero.2 (hη n).ne'))
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun h => ?_)
  by_cases g : QD.Lib.ResolventLimit.Good h
  · exact tendsto_resForm g (psi_calc g) hf hc w a b
  · have e : ∀ n, jumpAvg f (fun z => resForm w a b z h) (η n) = 0 := fun n => by
      simp only [jumpAvg, resForm, res_bad g, mul_zero, add_zero, sub_zero, integral_zero]
    simp only [e, psi_bad g, zero_apply, inner_zero_right]
    exact tendsto_const_nhds

/-- **The entries of `f(H)` are measurable in the matrix**, for `f` continuous with compact support. -/
lemma measurable_entry_psi (a b : Site × Fin M) (hf : Continuous f) (hc : HasCompactSupport f) :
    Measurable fun h : Mat M => ⟪basisVec a.1 a.2, psi h f (basisVec b.1 b.2)⟫_ℂ := by
  have key : (fun h : Mat M => ⟪basisVec a.1 a.2, psi h f (basisVec b.1 b.2)⟫_ℂ) = fun h => _ :=
    funext fun h => entry_eq_polarization (psi h f) (basisVec a.1 a.2) (basisVec b.1 b.2)
  rw [key]
  have m := fun w : ℂ => measurable_form w a b hf hc
  exact (((m 1).sub (m (-1))).sub (((m Complex.I).sub (m (-Complex.I))).const_mul _)).div_const _

/-! ### Translating the matrix -/

/-- The translated matrix. -/
def shiftH (v : Site) (h : Mat M) : Mat M :=
  fun a b => h (a.1 + v, a.2) (b.1 + v, b.2)

/-- The translation of the site index. -/
def shiftIdx (M : ℕ) (v : Site) : Site × Fin M ≃ Site × Fin M :=
  (Equiv.addRight v).prodCongr (Equiv.refl (Fin M))

lemma memℓp_reindex (e : Site × Fin M ≃ Site × Fin M) (ψ : Hil M) :
    Memℓp (fun a => (ψ : Site × Fin M → ℂ) (e a)) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine memℓp_gen ?_
  exact (e.summable_iff (f := fun a => ‖(ψ : Site × Fin M → ℂ) a‖ ^ (2 : ENNReal).toReal)).2
    ((lp.memℓp ψ).summable hp)

/-- A permutation of the basis, as a unitary of `ℓ²`. -/
noncomputable def reindexHil (e : Site × Fin M ≃ Site × Fin M) : Hil M ≃ₗᵢ[ℂ] Hil M where
  toFun ψ := ⟨fun a => (ψ : Site × Fin M → ℂ) (e a), memℓp_reindex e ψ⟩
  invFun ψ := ⟨fun a => (ψ : Site × Fin M → ℂ) (e.symm a), memℓp_reindex e.symm ψ⟩
  map_add' ψ φ := by
    ext a
    rfl
  map_smul' c ψ := by
    ext a
    rfl
  left_inv ψ := by
    ext a
    change (ψ : Site × Fin M → ℂ) (e (e.symm a)) = (ψ : Site × Fin M → ℂ) a
    rw [e.apply_symm_apply]
  right_inv ψ := by
    ext a
    change (ψ : Site × Fin M → ℂ) (e.symm (e a)) = (ψ : Site × Fin M → ℂ) a
    rw [e.symm_apply_apply]
  norm_map' ψ := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact e.tsum_eq fun a => ‖(ψ : Site × Fin M → ℂ) a‖ ^ (2 : ENNReal).toReal

lemma reindexHil_symm_apply (e : Site × Fin M ≃ Site × Fin M) (ψ : Hil M) (a : Site × Fin M) :
    ((reindexHil e).symm ψ : Site × Fin M → ℂ) a = (ψ : Site × Fin M → ℂ) (e.symm a) :=
  rfl

lemma reindexHil_symm_basis (v x : Site) (o : Fin M) :
    (reindexHil (shiftIdx M v)).symm (basisVec x o) = basisVec (x + v) o := by
  ext a
  rw [reindexHil_symm_apply, basisVec, basisVec, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  exact ite_congr (propext (Equiv.symm_apply_eq _)) (fun _ => rfl) fun _ => rfl

/-- The graph of the translated operator on finitely supported vectors. -/
lemma hamOp_shift (g : QD.Lib.ResolventLimit.Good h) (v : Site) (x : (hamOp (shiftH v h)).domain) :
    ∃ y : (hamOp h).domain, (y : Hil M) = (reindexHil (shiftIdx M v)).symm (x : Hil M) ∧
      hamOp h y = (reindexHil (shiftIdx M v)).symm (hamOp (shiftH v h) x) := by
  set T := reindexHil (shiftIdx M v) with hT
  have hfin : (Function.support ((x : Hil M) : Site × Fin M → ℂ)).Finite := x.2
  set F := hfin.toFinset with hF
  have hF0 : ∀ b, b ∉ F → (x : Hil M) b = 0 := fun b hb => by
    by_contra k
    exact hb (hfin.mem_toFinset.2 k)
  set G := F.map (shiftIdx M v).toEmbedding with hG
  have hG0 : ∀ b, b ∉ G → (T.symm (x : Hil M)) b = 0 := by
    intro b hb
    rw [hT, reindexHil_symm_apply]
    refine hF0 _ fun k => hb ?_
    rw [hG, Finset.mem_map_equiv]
    exact k
  have hmem : T.symm (x : Hil M) ∈ (hamOp h).domain := by
    change (Function.support ((T.symm (x : Hil M) : Hil M) : Site × Fin M → ℂ)).Finite
    refine G.finite_toSet.subset fun b hb => ?_
    by_contra k
    exact hb (hG0 b k)
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  ext a
  have h1 := hamOp_apply g.near_zero ⟨_, hmem⟩ G hG0 a
  have gv : QD.Lib.ResolventLimit.Good (shiftH v h) := QD.Lib.GoodShift.good_translate g v
  have h2 := hamOp_apply gv.near_zero x F hF0 ((shiftIdx M v).symm a)
  change _ = (hamOp (shiftH v h) x : Site × Fin M → ℂ) ((shiftIdx M v).symm a)
  rw [h1, h2, hG, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : shiftH v h ((shiftIdx M v).symm a) b = h a (shiftIdx M v b) := by
    change h (shiftIdx M v ((shiftIdx M v).symm a)) (shiftIdx M v b) = _
    rw [Equiv.apply_symm_apply]
  have e2 : (T.symm (x : Hil M)) (shiftIdx M v b) = (x : Hil M) b := by
    rw [hT, reindexHil_symm_apply, Equiv.symm_apply_apply]
  rw [e1]
  change h a (shiftIdx M v b) * (T.symm (x : Hil M)) (shiftIdx M v b) = _
  rw [e2]

lemma closable_of_good (g : QD.Lib.ResolventLimit.Good h) : (hamOp h).IsClosable := by
  by_contra hc
  have hsa : IsSelfAdjoint (hamOp h).closure := g.essentiallySelfAdjoint
  rw [LinearPMap.closure_def' hc] at hsa
  exact hc hsa.isClosed.isClosable

/-- The graph of the translated closure. -/
lemma closure_shift (g : QD.Lib.ResolventLimit.Good h) (v : Site) (x : (hamOp (shiftH v h)).closure.domain) :
    ∃ y : (hamOp h).closure.domain, (y : Hil M) = (reindexHil (shiftIdx M v)).symm (x : Hil M) ∧
      (hamOp h).closure y = (reindexHil (shiftIdx M v)).symm ((hamOp (shiftH v h)).closure x) := by
  set T := reindexHil (shiftIdx M v) with hT
  have c1 := closable_of_good g
  have gv : QD.Lib.ResolventLimit.Good (shiftH v h) := QD.Lib.GoodShift.good_translate g v
  have c2 := closable_of_good gv
  have hx := (hamOp (shiftH v h)).closure.mem_graph x
  rw [← c2.graph_closure_eq_closure_graph] at hx
  have hmap : Set.MapsTo (fun p : Hil M × Hil M => (T.symm p.1, T.symm p.2))
      ((hamOp (shiftH v h)).graph : Set (Hil M × Hil M)) ((hamOp h).graph : Set (Hil M × Hil M)) := by
    intro p hp
    obtain ⟨z, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
    obtain ⟨y, e1, e2⟩ := hamOp_shift g v z
    refine (LinearPMap.mem_graph_iff _).2 ⟨y, ?_, ?_⟩
    · rw [e1, h1]
    · rw [e2, h2]
  have hcont : Continuous fun p : Hil M × Hil M => (T.symm p.1, T.symm p.2) :=
    (T.symm.continuous.comp continuous_fst).prodMk (T.symm.continuous.comp continuous_snd)
  have k := map_mem_closure hcont hx hmap
  have k' : (T.symm (x : Hil M), T.symm ((hamOp (shiftH v h)).closure x)) ∈ (hamOp h).closure.graph := by
    rw [← c1.graph_closure_eq_closure_graph]
    exact k
  obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 k'
  exact ⟨y, h1, h2⟩

/-- **The calculus of the translated matrix** is the conjugate of the calculus of the matrix. -/
lemma psi_shift (g : QD.Lib.ResolventLimit.Good h) (v : Site) (hf : Continuous f) (hc : HasCompactSupport f)
    (x y : Site) (o o' : Fin M) :
    ⟪basisVec x o, psi (shiftH v h) f (basisVec y o')⟫_ℂ =
      ⟪basisVec (x + v) o, psi h f (basisVec (y + v) o')⟫_ℂ := by
  set T := reindexHil (shiftIdx M v) with hT
  set Φ' : (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun f =>
    (T.toContinuousLinearEquiv : Hil M →L[ℂ] Hil M) ∘L psi h f ∘L
      (T.symm.toContinuousLinearEquiv : Hil M →L[ℂ] Hil M) with hΦ'
  have hin : ∀ (a b : Hil M), ⟪a, T b⟫_ℂ = ⟪T.symm a, b⟫_ℂ := fun a b => by
    conv_lhs => rw [← T.apply_symm_apply a]
    exact T.inner_map_map _ _
  have happ : ∀ (f : ℝ → ℂ) (ψ : Hil M), Φ' f ψ = T (psi h f (T.symm ψ)) := fun f ψ => rfl
  have gv : QD.Lib.ResolventLimit.Good (shiftH v h) := QD.Lib.GoodShift.good_translate g v
  have hc' := psi_calc gv
  have hcalc : IsBorelCalculus (hamOp (shiftH v h)).closure Φ' := by
    refine ⟨hc'.1, fun ψ => ?_⟩
    obtain ⟨μ, hμ, hcal⟩ := (psi_calc g).2 (T.symm ψ)
    refine ⟨μ, ⟨hμ.1, fun z hz φ hφ => ?_⟩, fun f hfm hfb => ?_⟩
    · obtain ⟨w, e1, e2⟩ := closure_shift g v φ
      have k : (hamOp h).closure w - z • (w : Hil M) = T.symm ψ := by
        rw [e1, e2, ← hT, ← hφ, map_sub, map_smul]
      rw [hμ.2 z hz w k, e1, ← hT, T.symm.inner_map_map]
    · rw [happ, hin]
      exact hcal f hfm hfb
  have key : Φ' f = psi (shiftH v h) f := calc_unique gv hcalc hc' hf hc
  rw [← key, happ, hin, reindexHil_symm_basis, reindexHil_symm_basis]

/-! ### Measurability of operators through their entries -/

/-- All matrix entries of the operator-valued function are measurable. -/
def EntryMeasurable {X : Type*} [MeasurableSpace X] (T : X → Hil M →L[ℂ] Hil M) : Prop :=
  ∀ a b : Site × Fin M, Measurable fun x => ⟪basisVec a.1 a.2, T x (basisVec b.1 b.2)⟫_ℂ

/-- A vector is the sum of its coordinates times the basis vectors. -/
lemma hasSum_coord (v : Hil M) :
    HasSum (fun c : Site × Fin M => (v : Site × Fin M → ℂ) c • (basisVec c.1 c.2 : Hil M)) v := by
  refine (lp.hasSum_single (p := 2) (by norm_num) v).congr_fun fun c => ?_
  have e2 : (basisVec c.1 c.2 : Hil M) = lp.single (E := fun _ : Site × Fin M => ℂ) 2 c (1 : ℂ) := rfl
  rw [e2, ← lp.single_smul, smul_eq_mul, mul_one]

/-- A form of a measurable family of operators is measurable. -/
lemma EntryMeasurable.form {X : Type*} [MeasurableSpace X] {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T)
    (u v : Hil M) : Measurable fun x => ⟪u, T x v⟫_ℂ := by
  have hcol : ∀ a : Site × Fin M, Measurable fun x => ⟪basisVec a.1 a.2, T x v⟫_ℂ := by
    intro a
    refine measurable_of_tendsto_metrizable' atTop
      (f := fun (F : Finset (Site × Fin M)) (x : X) => ∑ c ∈ F,
        (v : Site × Fin M → ℂ) c * ⟪basisVec a.1 a.2, T x (basisVec c.1 c.2)⟫_ℂ)
      (fun F => Finset.measurable_fun_sum _ fun c _ => (hT a c).const_mul _) (tendsto_pi_nhds.2 fun x => ?_)
    have h := ((innerSL ℂ (basisVec a.1 a.2 : Hil M)).comp (T x)).hasSum (hasSum_coord v)
    refine HasSum.congr_fun h fun c => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (F : Finset (Site × Fin M)) (x : X) => ∑ c ∈ F,
      conj ((u : Site × Fin M → ℂ) c) * ⟪basisVec c.1 c.2, T x v⟫_ℂ)
    (fun F => Finset.measurable_fun_sum _ fun c _ => (hcol c).const_mul _) (tendsto_pi_nhds.2 fun x => ?_)
  have h := ((innerSL ℂ).flip (T x v)).hasSum (R₂ := ℂ) (hasSum_coord u)
  refine HasSum.congr_fun h fun c => ?_
  rw [map_smulₛₗ, smul_eq_mul]
  rfl

/-- The entries of a composition of measurable families are measurable. -/
lemma EntryMeasurable.comp {X : Type*} [MeasurableSpace X] {T S : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T)
    (hS : EntryMeasurable S) : EntryMeasurable fun x => T x ∘L S x := by
  intro a b
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (F : Finset (Site × Fin M)) (x : X) => ∑ c ∈ F,
      ⟪basisVec c.1 c.2, S x (basisVec b.1 b.2)⟫_ℂ * ⟪basisVec a.1 a.2, T x (basisVec c.1 c.2)⟫_ℂ)
    (fun F => Finset.measurable_fun_sum _ fun c _ => (hS c b).mul (hT a c)) (tendsto_pi_nhds.2 fun x => ?_)
  have h := ((innerSL ℂ (basisVec a.1 a.2 : Hil M)).comp (T x)).hasSum (hasSum_coord (S x (basisVec b.1 b.2)))
  refine HasSum.congr_fun h fun c => ?_
  rw [map_smul, smul_eq_mul, QD.Lib.ColumnParseval.inner_basisVec_left (S x (basisVec b.1 b.2)) c.1 c.2]
  rfl

end QD.Lib.MatrixCalculus
