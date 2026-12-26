module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointTilt
public import QD.Proofs.FollmerDrift.EndpointGaussianShift
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# The heat density process `h_t = P_{1-t} f`

For a Borel `f : ℝ^ι → ℝ≥0∞` and `t ∈ [0,1]`, `heatDensity f t w = P_{1-t} f (w)`, the convolution
of `f` with the Gaussian law `N(0, (1-t) I)`. For an endpoint density `f` (normalized against
`γ = stdGaussian`) the process `h_t(W_t)` is the density martingale of `P = f(W₁) 𝒲` with respect
to the Wiener filtration.

## Main definitions

* `heatDensity f t w`: `∫⁻ f(w + z) dN(0, (1-t) I)(z)`, valued in `ℝ≥0∞`, defined for every
  `f` (no hypothesis), with variance `Real.toNNReal (1 - t)`.

## Main results

* `heatDensity_eq_lintegral_stdGaussian`: `P_{1-t} f(w) = ∫⁻ f(w + √(1-t) G) dγ(G)` (Borel `f`).
* `heatDensity_one`: `h_1 = f`; `heatDensity_zero_zero`: `h_0(0) = ∫⁻ f dγ`.
* `heatDensity_eq_lintegral_density`: the explicit density ratio `p_{1-t}(z - w) / p_1(z)`.
* `measurable_heatDensity`, `measurable_heatDensity_family`: joint measurability in `(t, w)` and
  in `(u, t, w)` for a Borel family `f_u`.
* `lintegral_heatDensity_add`: the **heat semigroup identity**
  `∫⁻ h_{t'}(w + x) dN(0, (t'-t) I)(x) = h_t(w)` for `t ≤ t'`, obtained from the semigroup law
  `QD.FollmerDrift.gaussianHeatENNReal_semigroup` of `QD.FollmerDrift.GaussianHeat.Heat` through
  `heatDensity_eq_gaussianHeatENNReal`.
* `setLIntegral_eval_increment_eq`: the conditional identity for Borel functions of
  `(W_t, W₁ - W_t)` (the increment is independent of `𝓕_t`, with law `N(0, (1-t) I)`).
* `setLIntegral_endpoint_eq_heatDensity`: **the conditional density identity**
  `h_t(W_t) = E_𝒲[f(W₁) | 𝓕_t]`, as `∫⁻_A f(W₁) d𝒲 = ∫⁻_A h_t(W_t) d𝒲` for every
  `A ∈ 𝓕_t`; real `condExp` form `condExp_endpoint_eq_heatDensity`.
* Consequences: adaptedness, start and terminal values, the density of the tilt restricted to
  `𝓕_t` (`trim_endpointTilt_eq_withDensity`), the martingale property
  (`setLIntegral_heatDensity_martingale`, `martingale_heatDensity`).

The proofs reuse `gaussianHeatENNReal_semigroup` , `indep_past_wienerMeasure` and
`map_increment_wienerMeasure` . Only the Gaussian shift density
(`QD.FollmerDrift.Endpoint.GaussianShift`) is new.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift.Endpoint

variable {ι : Type*} [Fintype ι]

/-! ### Definition and the value lemma -/

/-- **The heat density** `h_t(w) = P_{1-t} f(w)`: the integral of `f(w + z)` against the Gaussian
law `N(0, (1-t) I)`, as an extended nonnegative number. It is defined for every `f : ℝ^ι → ℝ≥0∞`
and every `t : [0,1]` and `w`, with no fallback branch: at `t = 1` the Gaussian is the Dirac mass
and `h_1 = f` (`heatDensity_one`). The variance `1 - t` is written `Real.toNNReal (1 - t)`,
whose coercion to `ℝ` is exactly `1 - t` for `t ∈ [0,1]`. -/
noncomputable def heatDensity (f : EuclideanSpace ℝ ι → ℝ≥0∞) (t : unitInterval)
    (w : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ z, f (w + z) ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The variance `Real.toNNReal (1 - t)` of the heat Gaussian is `1 - t`. -/
private theorem coe_toNNReal_one_sub (t : unitInterval) :
    ((Real.toNNReal (1 - (t : ℝ)) : ℝ≥0) : ℝ) = 1 - t :=
  Real.coe_toNNReal _ (sub_nonneg.2 t.2.2)

/-- `P_{1-t} f (w) = ∫⁻ f(w + √(1-t) G) dγ(G)` with `G` standard Gaussian (Borel `f`). -/
theorem heatDensity_eq_lintegral_stdGaussian (hf : Measurable f) (t : unitInterval)
    (w : EuclideanSpace ℝ ι) :
    heatDensity f t w =
      ∫⁻ z, f (w + Real.sqrt (1 - (t : ℝ)) • z) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  unfold heatDensity
  rw [gaussianVec_eq_map_smul, lintegral_map (f := fun z => f (w + z))
    (hf.comp (measurable_const_add w)) (measurable_const_smul _)]
  simp only [coe_toNNReal_one_sub]

/-- **Joint measurability** of `(t, w) ↦ h_t(w)` for a Borel `f`. -/
theorem measurable_heatDensity (hf : Measurable f) :
    Measurable (fun p : unitInterval × EuclideanSpace ℝ ι => heatDensity f p.1 p.2) := by
  simp_rw [heatDensity_eq_lintegral_stdGaussian hf]
  have hs : Measurable (fun q : (unitInterval × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι =>
      Real.sqrt (1 - (q.1.1 : ℝ))) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  have : Measurable (fun q : (unitInterval × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι =>
      f (q.1.2 + Real.sqrt (1 - (q.1.1 : ℝ)) • q.2)) :=
    hf.comp ((measurable_snd.comp measurable_fst).add (hs.smul measurable_snd))
  exact this.lintegral_prod_right'

/-- For fixed `t`, `w ↦ h_t(w)` is Borel. -/
theorem measurable_heatDensity_right (hf : Measurable f) (t : unitInterval) :
    Measurable (heatDensity f t) :=
  (measurable_heatDensity hf).comp (measurable_prodMk_left (x := t))

/-! ### Boundary values -/

/-- The Gaussian with variance zero is the Dirac mass at the origin. -/
theorem gaussianVec_zero : gaussianVec ι 0 = Measure.dirac 0 := by
  rw [gaussianVec_eq_map_smul]
  simp [Measure.map_const]

/-- At `t = 0` the heat density is `∫⁻ f(w + z) dγ(z)`. -/
theorem heatDensity_zero (f : EuclideanSpace ℝ ι → ℝ≥0∞) (w : EuclideanSpace ℝ ι) :
    heatDensity f 0 w = ∫⁻ z, f (w + z) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  unfold heatDensity
  simp [← gaussianVec_one]

/-- **Start value:** `h_0(0) = ∫⁻ f dγ`. -/
theorem heatDensity_zero_zero (f : EuclideanSpace ℝ ι → ℝ≥0∞) :
    heatDensity f 0 0 = ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  simp [heatDensity_zero]

/-! ### The bridge to the finite Gaussian heat averaging of `QD.FollmerDrift.GaussianHeat.Heat` -/

/-- **Bridge to L13.** For a Borel `f` the Gaussian average `∫⁻ f(w + z) dN(0, v I)(z)` is
`QD.FollmerDrift.gaussianHeatENNReal` with covariance `v • 1` of `f ∘ toLp` at `ofLp w`
(`EuclideanSpace ℝ ι ≃ (ι → ℝ)`). -/
theorem lintegral_gaussianVec_eq_gaussianHeatENNReal [DecidableEq ι] (hf : Measurable f)
    (v : ℝ≥0) (w : EuclideanSpace ℝ ι) :
    ∫⁻ z, f (w + z) ∂gaussianVec ι v =
      QD.FollmerDrift.gaussianHeatENNReal (Matrix.PosSemidef.one.smul v.2)
        (fun x : ι → ℝ => f (WithLp.toLp 2 x)) (WithLp.ofLp w) := by
  rw [gaussianVec_eq_map_gaussianPi v, lintegral_map (f := fun z => f (w + z))
    (hf.comp (measurable_const_add w)) (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable]
  unfold QD.FollmerDrift.gaussianHeatENNReal
  rfl

/-- The nonnegative Gaussian heat average on `ι → ℝ` of a Borel test is Borel. -/
theorem measurable_gaussianHeatENNReal [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (QD.FollmerDrift.gaussianHeatENNReal hC F) := by
  unfold QD.FollmerDrift.gaussianHeatENNReal
  exact (hF.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    (ν := QD.FollmerDrift.gaussianPi C hC)

/-- **The Gaussian semigroup law** for `gaussianVec`: averaging `f(w + x + z)` first over
`z ~ N(0, b I)` and then over `x ~ N(0, a I)` is averaging over `N(0, (a + b) I)`. This is
`QD.FollmerDrift.gaussianHeatENNReal_semigroup` transported along `EuclideanSpace ℝ ι ≃ (ι → ℝ)`. -/
theorem lintegral_lintegral_gaussianVec_add (hf : Measurable f) (a b : ℝ≥0)
    (w : EuclideanSpace ℝ ι) :
    ∫⁻ x, (∫⁻ z, f (w + x + z) ∂gaussianVec ι b) ∂gaussianVec ι a =
      ∫⁻ z, f (w + z) ∂gaussianVec ι (a + b) := by
  classical
  have hF : Measurable (fun x : ι → ℝ => f (WithLp.toLp 2 x)) :=
    hf.comp (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
  have hb : Measurable (QD.FollmerDrift.gaussianHeatENNReal (Matrix.PosSemidef.one.smul b.2)
      (fun x : ι → ℝ => f (WithLp.toLp 2 x))) := measurable_gaussianHeatENNReal _ hF
  have h1 : ∀ x : EuclideanSpace ℝ ι, ∫⁻ z, f (w + x + z) ∂gaussianVec ι b =
      QD.FollmerDrift.gaussianHeatENNReal (Matrix.PosSemidef.one.smul b.2)
        (fun x : ι → ℝ => f (WithLp.toLp 2 x)) (WithLp.ofLp w + WithLp.ofLp x) := fun x => by
    rw [lintegral_gaussianVec_eq_gaussianHeatENNReal hf b (w + x)]
    rfl
  simp_rw [h1]
  have hG : Measurable (fun x : EuclideanSpace ℝ ι => QD.FollmerDrift.gaussianHeatENNReal
      (Matrix.PosSemidef.one.smul b.2) (fun x : ι → ℝ => f (WithLp.toLp 2 x))
      (WithLp.ofLp w + WithLp.ofLp x)) :=
    hb.comp ((measurable_const_add _).comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable)
  rw [gaussianVec_eq_map_gaussianPi a, lintegral_map hG
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable,
    lintegral_gaussianVec_eq_gaussianHeatENNReal hf (a + b) w]
  have hs := QD.FollmerDrift.gaussianHeatENNReal_semigroup (Matrix.PosSemidef.one.smul a.2)
    (Matrix.PosSemidef.one.smul b.2) hF (WithLp.ofLp w)
  refine Eq.trans hs ?_
  exact congr_fun (QD.FollmerDrift.gaussianHeatENNReal_congr _ _ (by simp [add_smul]) _) _

/-- **The heat semigroup identity** `P_{t'-t} P_{1-t'} f = P_{1-t} f`: for `t ≤ t'`,
`∫⁻ h_{t'}(w + x) dN(0, (t' - t) I)(x) = h_t(w)`. -/
theorem lintegral_heatDensity_add (hf : Measurable f) {s t : unitInterval} (hst : s ≤ t)
    (w : EuclideanSpace ℝ ι) :
    ∫⁻ x, heatDensity f t (w + x) ∂(gaussianVec ι (Real.toNNReal ((t : ℝ) - s))) =
      heatDensity f s w := by
  have h := lintegral_lintegral_gaussianVec_add hf (Real.toNNReal ((t : ℝ) - s))
    (Real.toNNReal (1 - (t : ℝ))) w
  rw [← Real.toNNReal_add (sub_nonneg.2 (by exact_mod_cast hst)) (sub_nonneg.2 t.2.2)] at h
  have e : (t : ℝ) - s + (1 - t) = 1 - s := by ring
  rw [e] at h
  exact h

/-! ### The density ratio, finiteness and positivity -/

section Density

/-- **The heat density as a density-ratio integral.** For `t < 1`,
`P_{1-t} f(w) = ∫⁻ f(z) · (1-t)^{-d/2} exp(|z|²/2 - |z - w|²/(2(1-t))) dγ(z)`, the factor being
the Gaussian ratio `p_{1-t}(z - w) / p_1(z)`. -/
theorem heatDensity_eq_lintegral_density (hf : Measurable f) {t : unitInterval}
    (ht : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    heatDensity f t w = ∫⁻ z, ENNReal.ofReal ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
      Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ))))) * f z
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hv : Real.toNNReal (1 - (t : ℝ)) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith
  have hR : Measurable (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal
      ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ)))))) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    have h1 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z‖) := measurable_norm
    have h2 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z - w‖) :=
      (measurable_id.sub_const w).norm
    exact (h1.pow_const 2 |>.div_const 2).sub ((h2.pow_const 2).div_const _)
  unfold heatDensity
  rw [← lintegral_map (f := f) hf (measurable_const_add w)]
  have := map_add_gaussianVec_eq_withDensity (ι := ι) (Real.toNNReal (1 - (t : ℝ))) hv w
  simp only [coe_toNNReal_one_sub] at this
  rw [this, lintegral_withDensity_eq_lintegral_mul _ hR hf]
  rfl

/-- The exponent of the Gaussian density ratio is bounded: for `v, t > 0` with `v + t = 1`,
`|z|²/2 - |z - w|²/(2v) ≤ |w|²/(2t)`. -/
theorem gaussianRatio_exponent_le {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (hvt : v + t = 1)
    (z w : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v) ≤ ‖w‖ ^ 2 / (2 * t) := by
  have h1 : ‖z - t⁻¹ • w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (t⁻¹ * inner ℝ z w) + t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have h2 : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z w + ‖w‖ ^ 2 := norm_sub_sq_real z w
  have h3 : 0 ≤ t / (2 * v) * ‖z - t⁻¹ • w‖ ^ 2 := by positivity
  have hv' : v = 1 - t := by linarith
  subst hv'
  rw [h1] at h3
  rw [h2]
  have ht' : t ≠ 0 := ht.ne'
  have hv'' : (1 - t) ≠ 0 := hv.ne'
  have key : ‖w‖ ^ 2 / (2 * t) - (‖z‖ ^ 2 / 2 -
      (‖z‖ ^ 2 - 2 * inner ℝ z w + ‖w‖ ^ 2) / (2 * (1 - t))) =
      t / (2 * (1 - t)) * (‖z‖ ^ 2 - 2 * (t⁻¹ * inner ℝ z w) + t⁻¹ ^ 2 * ‖w‖ ^ 2) := by
    field_simp
    ring
  linarith

/-- **The ratio bound**: for `0 < t < 1` and Borel `f`,
`P_{1-t} f(w) ≤ (1-t)^{-d/2} e^{|w|²/(2t)} ∫⁻ f dγ` for **every** `w`. The density ratio
`p_{1-t}(z - w)/p_1(z)` is bounded uniformly in `z` because its exponent is a quadratic with
strictly negative leading coefficient `-t/(2(1-t))`. -/
theorem heatDensity_le_mul (hf : Measurable f) {t : unitInterval} (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    heatDensity f t w ≤ ENNReal.ofReal ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
      Real.exp (‖w‖ ^ 2 / (2 * (t : ℝ)))) * ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [heatDensity_eq_lintegral_density hf h1, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun z => ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact gaussianRatio_exponent_le (v := 1 - (t : ℝ)) (by linarith) h0 (by ring) z w

/-- **Finiteness of the heat density at interior times.** If `∫⁻ f dγ < ∞`, then `h_t(w) < ∞`
for all `0 < t < 1` and every `w`. -/
theorem heatDensity_lt_top (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    heatDensity f t w < ∞ :=
  lt_of_le_of_lt (heatDensity_le_mul hf h0 h1 w)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)

/-- **Positivity of the heat density.** If `∫⁻ f dγ ≠ 0` then `h_t(w) > 0` for every `t < 1`
and every `w` (a nondegenerate Gaussian is equivalent to the standard Gaussian). -/
theorem heatDensity_pos (hf : Measurable f)
    (hpos : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ 0) {t : unitInterval}
    (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) : 0 < heatDensity f t w := by
  have hR : ∀ z : EuclideanSpace ℝ ι, 0 < ENNReal.ofReal
      ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ))))) := fun z =>
    ENNReal.ofReal_pos.2 (by
      have : 0 < Real.sqrt (1 - (t : ℝ)) := Real.sqrt_pos.2 (by linarith)
      positivity)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal
      ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ)))))) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ?_))
    have h1 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z‖) := measurable_norm
    have h2 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z - w‖) :=
      (measurable_id.sub_const w).norm
    exact (h1.pow_const 2 |>.div_const 2).sub ((h2.pow_const 2).div_const _)
  have hmf : Measurable (fun z : EuclideanSpace ℝ ι => ENNReal.ofReal
      ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ))))) * f z) := hmeas.mul hf
  rw [heatDensity_eq_lintegral_density hf h1, lintegral_pos_iff_support hmf]
  have hsupp : Function.support (fun z => ENNReal.ofReal
      ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * (1 - (t : ℝ))))) * f z) =
      Function.support f := by
    ext z
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨(hR z).ne', h⟩⟩
  rw [hsupp, ← lintegral_pos_iff_support hf]
  exact pos_iff_ne_zero.2 hpos

end Density

/-! ### The conditional density identity -/

section Conditional

/-- **Freezing lemma.** If `U` and `Y` are independent under a probability measure `μ`, then
`∫⁻ Φ(U, Y) dμ = ∫⁻ (∫⁻ Φ(U(ω), y) d(μ ∘ Y⁻¹)(y)) dμ(ω)`. -/
theorem lintegral_pair_of_indepFun {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → S} {Y : Ω → T}
    (hU : Measurable U) (hY : Measurable Y) (h : IndepFun U Y μ) {Φ : S × T → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (U ω, Y ω) ∂μ = ∫⁻ ω, ∫⁻ y, Φ (U ω, y) ∂(μ.map Y) ∂μ := by
  have h1 : μ.map (fun ω => (U ω, Y ω)) = (μ.map U).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hY.aemeasurable).1 h
  calc ∫⁻ ω, Φ (U ω, Y ω) ∂μ = ∫⁻ p, Φ p ∂(μ.map (fun ω => (U ω, Y ω))) :=
        (lintegral_map hΦ (hU.prodMk hY)).symm
    _ = ∫⁻ p, Φ p ∂((μ.map U).prod (μ.map Y)) := by rw [h1]
    _ = ∫⁻ s, ∫⁻ y, Φ (s, y) ∂(μ.map Y) ∂(μ.map U) := lintegral_prod _ hΦ.aemeasurable
    _ = ∫⁻ ω, ∫⁻ y, Φ (U ω, y) ∂(μ.map Y) ∂μ :=
        lintegral_map (hΦ.lintegral_prod_right') hU

/-- **The conditional identity for functions of `(W_t, W₁ - W_t)`.** For a Borel
`g : ℝ^ι × ℝ^ι → ℝ≥0∞`, a time `t` and every `A ∈ 𝓕_t`,
`∫⁻_A g(W_t, W₁ - W_t) d𝒲 = ∫⁻_A (∫⁻ g(W_t, x) dN(0, (1-t) I)(x)) d𝒲`: the increment `W₁ - W_t`
is independent of `𝓕_t` with law `N(0, (1-t) I)` (`indep_past_wienerMeasure`,
`map_increment_wienerMeasure`), so it may be integrated out with `W_t` frozen. No integrability
is needed (values in `ℝ≥0∞`). The conditional density identity
`setLIntegral_endpoint_eq_heatDensity` is the case `g(a, x) = f(a + x)`. -/
theorem setLIntegral_eval_increment_eq (t : unitInterval)
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞} (hg : Measurable g)
    {A : Set (WienerPath ι)} (hA : MeasurableSet[wienerFiltration ι t] A) :
    ∫⁻ w in A, g (w t, w 1 - w t) ∂(wienerMeasure ι) =
      ∫⁻ w in A, ∫⁻ x, g (w t, x) ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))
        ∂(wienerMeasure ι) := by
  have hle := (wienerFiltration ι).le t
  have hAm : MeasurableSet A := hle _ hA
  let Y : WienerPath ι → EuclideanSpace ℝ ι := fun w => w 1 - w t
  let U : WienerPath ι → EuclideanSpace ℝ ι × ℝ≥0∞ :=
    fun w => (w t, A.indicator (fun _ => (1 : ℝ≥0∞)) w)
  have hY : Measurable Y :=
    (continuous_eval_const (1 : unitInterval)).measurable.sub (continuous_eval_const t).measurable
  have hU_t : Measurable[wienerFiltration ι t] U := by
    let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
    exact (measurable_eval_wienerFiltration le_rfl).prodMk (measurable_const.indicator hA)
  have hU : Measurable U := hU_t.mono hle le_rfl
  have hind : IndepFun U Y (wienerMeasure ι) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_past_wienerMeasure ι (s := t) (t := 1)
      unitInterval.le_one') hU_t.comap_le
  have hΦ : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ≥0∞) × EuclideanSpace ℝ ι =>
      p.1.2 * g (p.1.1, p.2)) :=
    (measurable_snd.comp measurable_fst).mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hlaw : (wienerMeasure ι).map Y = gaussianVec ι (Real.toNNReal (1 - (t : ℝ))) := by
    simpa using map_increment_wienerMeasure ι (s := t) (t := 1) unitInterval.le_one'
  have hfrozen := lintegral_pair_of_indepFun hU hY hind hΦ
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
  have e1 : ∀ w : WienerPath ι, A.indicator (fun w => g (w t, w 1 - w t)) w =
      (U w).2 * g ((U w).1, Y w) := by
    intro w
    by_cases hw : w ∈ A
    · simp [U, Y, hw]
    · simp [U, hw]
  have e2 : ∀ w : WienerPath ι, A.indicator (fun w => ∫⁻ x, g (w t, x)
      ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))) w =
      ∫⁻ y, (U w).2 * g ((U w).1, y) ∂((wienerMeasure ι).map Y) := by
    intro w
    rw [hlaw, lintegral_const_mul (f := fun y => g ((U w).1, y)) _
      (hg.comp measurable_prodMk_left)]
    by_cases hw : w ∈ A
    · simp [U, hw]
    · simp [U, hw]
  simp_rw [e1, e2]
  exact hfrozen

/-- **The conditional density identity** `h_t(W_t) = E_𝒲[f(W₁) | 𝓕_t]` (source: "Under `𝒲`,
independent future increments show that `h_t(W_t) = E_𝒲[f(W₁) | 𝓕_t]`"). For a Borel `f`
(no integrability needed, values in `ℝ≥0∞`), a time `t`, and every `A` measurable for the Wiener
filtration `𝓕_t = σ(W_r : r ≤ t)`,
`∫⁻_A f(W₁) d𝒲 = ∫⁻_A h_t(W_t) d𝒲`.
Proof: `W₁ = W_t + (W₁ - W_t)`, the increment is independent of `𝓕_t` with law
`N(0, (1-t) I)` (`indep_past_wienerMeasure`, `map_increment_wienerMeasure`). -/
theorem setLIntegral_endpoint_eq_heatDensity (hf : Measurable f) (t : unitInterval)
    {A : Set (WienerPath ι)} (hA : MeasurableSet[wienerFiltration ι t] A) :
    ∫⁻ w in A, f (w 1) ∂(wienerMeasure ι) =
      ∫⁻ w in A, heatDensity f t (w t) ∂(wienerMeasure ι) := by
  simpa [heatDensity] using setLIntegral_eval_increment_eq t (g := fun p => f (p.1 + p.2))
    (hf.comp (measurable_fst.add measurable_snd)) hA

end Conditional

/-! ### Consequences: adaptedness, boundary values, restriction of the tilt, martingale -/

section Process

/-- **Adaptedness.** `w ↦ h_t(W_t)` is measurable for the Wiener σ-algebra `𝓕_t`. -/
theorem measurable_heatDensity_eval (hf : Measurable f) (t : unitInterval) :
    Measurable[wienerFiltration ι t] (fun w : WienerPath ι => heatDensity f t (w t)) := by
  let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
  exact (measurable_heatDensity_right hf t).comp (measurable_eval_wienerFiltration le_rfl)

/-- **Start value:** `h_0(W_0) = ∫⁻ f dγ` almost surely (`W_0 = 0`). -/
theorem ae_heatDensity_zero_eval (f : EuclideanSpace ℝ ι → ℝ≥0∞) :
    ∀ᵐ w ∂(wienerMeasure ι),
      heatDensity f 0 (w 0) = ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  filter_upwards [start_wienerMeasure ι] with w hw
  rw [hw, heatDensity_zero_zero]

/-- **Start value for an endpoint density:** `h_0(W_0) = 1` almost surely. -/
theorem IsEndpointDensity.ae_heatDensity_zero_eval (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(wienerMeasure ι), heatDensity f 0 (w 0) = 1 := by
  filter_upwards [QD.FollmerDrift.Endpoint.ae_heatDensity_zero_eval f] with w hw
  rw [hw, hf.lintegral_eq_one]

/-- **Restriction of the tilt to `𝓕_t`.** The restriction of `f(W₁) 𝒲` to the σ-algebra
`𝓕_t = σ(W_r : r ≤ t)` is the restriction of `𝒲` to `𝓕_t` with density `h_t(W_t)`. -/
theorem trim_endpointTilt_eq_withDensity (hf : Measurable f) (t : unitInterval) :
    (endpointTilt ι f).trim ((wienerFiltration ι).le t) =
      @Measure.withDensity _ (wienerFiltration ι t)
        ((wienerMeasure ι).trim ((wienerFiltration ι).le t))
        (fun w : WienerPath ι => heatDensity f t (w t)) := by
  refine @Measure.ext _ (wienerFiltration ι t) _ _ fun A hA => ?_
  have hle := (wienerFiltration ι).le t
  rw [trim_measurableSet_eq hle hA, @withDensity_apply _ (wienerFiltration ι t) _ _ _ hA,
    setLIntegral_trim hle (measurable_heatDensity_eval hf t) hA, endpointTilt_apply (hle _ hA)]
  exact setLIntegral_endpoint_eq_heatDensity hf t hA

/-- The total mass `∫⁻ h_t(W_t) d𝒲 = ∫⁻ f dγ` is constant in `t`. -/
theorem lintegral_heatDensity_eval (hf : Measurable f) (t : unitInterval) :
    ∫⁻ w, heatDensity f t (w t) ∂(wienerMeasure ι) =
      ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have h := setLIntegral_endpoint_eq_heatDensity hf t (A := Set.univ)
    (@MeasurableSet.univ _ (wienerFiltration ι t))
  simp only [Measure.restrict_univ] at h
  rw [← h, ← map_eval_one_wienerMeasure ι, lintegral_map hf measurable_eval_one]

end Process

/-! ### The real conditional expectation and the martingale -/

section CondExp

/-- `∫⁻ f(W₁) d𝒲 = ∫⁻ f dγ`. -/
theorem lintegral_eval_one_wienerMeasure (hf : Measurable f) :
    ∫⁻ w, f (w 1) ∂(wienerMeasure ι) = ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← map_eval_one_wienerMeasure ι, lintegral_map hf measurable_eval_one]

/-- **The conditional density identity in real form** (source: "`h_t(W_t) = E_𝒲[f(W₁) | 𝓕_t]`"):
if `∫⁻ f dγ < ∞` then `𝒲[f(W₁) | 𝓕_t] = h_t(W_t)` almost surely, with real values. -/
theorem condExp_endpoint_eq_heatDensity (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) (t : unitInterval) :
    condExp (wienerFiltration ι t) (wienerMeasure ι) (fun w : WienerPath ι => (f (w 1)).toReal) =ᵐ[
      wienerMeasure ι] fun w => (heatDensity f t (w t)).toReal := by
  have hle := (wienerFiltration ι).le t
  have hf1 : Measurable (fun w : WienerPath ι => f (w 1)) :=
    hf.comp (measurable_eval_one (ι := ι))
  have hh : Measurable (fun w : WienerPath ι => heatDensity f t (w t)) :=
    (measurable_heatDensity_eval hf t).mono hle le_rfl
  have hfin1 : ∫⁻ w, f (w 1) ∂(wienerMeasure ι) ≠ ∞ := by
    rwa [lintegral_eval_one_wienerMeasure hf]
  have hfin2 : ∫⁻ w, heatDensity f t (w t) ∂(wienerMeasure ι) ≠ ∞ := by
    rwa [lintegral_heatDensity_eval hf t]
  have hint : Integrable (fun w : WienerPath ι => (f (w 1)).toReal) (wienerMeasure ι) :=
    integrable_toReal_of_lintegral_ne_top hf1.aemeasurable hfin1
  have hint2 : Integrable (fun w : WienerPath ι => (heatDensity f t (w t)).toReal)
      (wienerMeasure ι) := integrable_toReal_of_lintegral_ne_top hh.aemeasurable hfin2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hint
    (fun s _ _ => hint2.integrableOn) (fun A hA _ => ?_) ?_).symm
  · have hAm : MeasurableSet A := hle _ hA
    have hid := setLIntegral_endpoint_eq_heatDensity hf t hA
    have hlt1 : ∀ᵐ w ∂(wienerMeasure ι).restrict A, f (w 1) < ∞ :=
      ae_restrict_of_ae (ae_lt_top hf1 hfin1)
    have hlt2 : ∀ᵐ w ∂(wienerMeasure ι).restrict A, heatDensity f t (w t) < ∞ :=
      ae_restrict_of_ae (ae_lt_top hh hfin2)
    rw [integral_toReal hh.aemeasurable hlt2, integral_toReal hf1.aemeasurable hlt1, hid]
  · let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
    exact (ENNReal.measurable_toReal.comp
      (measurable_heatDensity_eval hf t)).stronglyMeasurable.aestronglyMeasurable

end CondExp

end QD.FollmerDrift.Endpoint
