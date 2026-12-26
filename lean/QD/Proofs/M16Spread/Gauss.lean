module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Matrix.Order
public import QD.Defs.Observables.Laws

/-!
# Lemma 22.4: the two Gaussian mixtures through one standard Gaussian vector

proof of Lemma 22.4: "Take `ω` with law `Γ` and an independent standard Gaussian vector `Y`. Add to `x₀/r` the vector
`√(2𝒟_M(E)) Y` multiplied by `√|t - ω/(r²δ)|` or by `√|t|`."
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace QD.M16Spread

/-- `|√a - √b| ≤ √|a - b|`. -/
lemma abs_sqrt_sub_sqrt_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√a - √b| ≤ √|a - b| := by
  refine Real.abs_le_sqrt ?_
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

/-- `(x + y)^p ≤ 2^p (x^p + y^p)`. -/
lemma add_rpow_le_two_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h : (x + y) ^ p ≤ (2 * max x y) ^ p :=
    Real.rpow_le_rpow (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) hp
  refine h.trans ?_
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left hx)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · rw [max_eq_left hxy]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

/-- `(√s)^p = s^{p/2}`. -/
lemma sqrt_rpow_eq {s : ℝ} (hs : 0 ≤ s) (p : ℝ) : √s ^ p = s ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
  ring_nf

section Root

variable {D : Matrix (Fin 3) (Fin 3) ℝ} {Dmax : ℝ}

/-- `√(2D)` as an operator on `ℝ³`. -/
noncomputable def rootOp (D : Matrix (Fin 3) (Fin 3) ℝ) : R3 →L[ℝ] R3 :=
  toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt ((2 : ℝ) • D))

lemma sqrt_smul_posSemidef {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    CFC.sqrt (s • S) = √s • CFC.sqrt S := by
  refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _))
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hs, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- `N(a, 2sD)` is the image of the standard Gaussian under `y ↦ a + √s √(2D) y`. -/
lemma gaussianLaw_smul_eq (hD : D.PosSemidef) (a : R3) {s : ℝ} (hs : 0 ≤ s) :
    gaussianLaw a ((2 * s) • D) = (stdGaussian R3).map fun y => a + √s • rootOp D y := by
  have h : (2 * s) • D = s • ((2 : ℝ) • D) := by rw [smul_smul, mul_comm]
  rw [gaussianLaw, multivariateGaussian, h, sqrt_smul_posSemidef (hD.smul zero_le_two) hs, map_smul]
  rfl

lemma norm_rootOp_le (hD : D.PosSemidef) (h : ∀ ξ : Fin 3 → ℝ, ξ ⬝ᵥ (D *ᵥ ξ) ≤ Dmax * (ξ ⬝ᵥ ξ)) (y : R3) :
    ‖rootOp D y‖ ≤ √(2 * max Dmax 0) * ‖y‖ := by
  have h2 : ((2 : ℝ) • D).PosSemidef := hD.smul zero_le_two
  have hsa : (rootOp D).adjoint = rootOp D :=
    ((CFC.sqrt_nonneg ((2 : ℝ) • D)).isSelfAdjoint.map _).adjoint_eq
  have hsq : (rootOp D).adjoint ∘L rootOp D = toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • D) := by
    rw [hsa, ← ContinuousLinearMap.mul_def, rootOp, ← map_mul, CFC.sqrt_mul_sqrt_self _ h2.nonneg]
  have hn : ‖rootOp D y‖ ^ 2 = 2 * (y.ofLp ⬝ᵥ (D *ᵥ y.ofLp)) := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hsq]
    simp only [PiLp.inner_apply, ofLp_toEuclideanCLM, smul_mulVec, RCLike.re_to_real,
      Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hy : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hn, mul_pow, Real.sq_sqrt (by positivity)]
  have h3 := (h y.ofLp).trans (mul_le_mul_of_nonneg_right (le_max_left Dmax 0)
    (hy ▸ sq_nonneg _))
  rw [hy] at h3
  linarith

end Root

/-- Moments of the standard Gaussian vector. -/
lemma integrable_norm_rpow_stdGaussian {p : ℝ} (hp : 0 < p) :
    Integrable (fun y : R3 => ‖y‖ ^ p) (stdGaussian R3) := by
  have h := (IsGaussian.memLp_id (stdGaussian R3) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le] using h

/-- The constant of the two estimates. -/
noncomputable def mixConst (p Dmax K : ℝ) : ℝ :=
  2 ^ p + 2 ^ p * 2 ^ p * √(2 * max Dmax 0) ^ p * (∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3) * (1 + max K 0)

/-- The arithmetic of the moment bound. -/
lemma moment_arith {P m N K A T B V : ℝ} (hP : 0 ≤ P) (hm : 0 ≤ m) (hN : 0 ≤ N) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hV : V ≤ K * N) :
    P * A + P * P * m * (T * N + B * V) ≤ (P + P * P * m * N * (1 + K)) * (A + T + B) := by
  have hc : 0 ≤ P * P * m := mul_nonneg (mul_nonneg hP hP) hm
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (T * N)) (mul_le_mul_of_nonneg_left hV hB)) hc
  have h5 : 0 ≤ P * P * m * N * (K * T + B) := by positivity
  have h6 : 0 ≤ P * (T + B) + P * P * m * N * (1 + K) * A := by positivity
  linear_combination h3 + h5 + h6

/-- The arithmetic of the coupling bound. -/
lemma coupling_arith {P m N K B V : ℝ} (hP : 1 ≤ P) (hm : 0 ≤ m) (hN : 0 ≤ N) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hV : V ≤ K * N) : B * m * V ≤ (P + P * P * m * N * (1 + K)) * B := by
  have h1 := mul_le_mul_of_nonneg_left hV (mul_nonneg hB hm)
  have h2 : m * N * K ≤ P * P * (m * N * (1 + K)) := by
    have h3 : (1 : ℝ) ≤ P * P := one_le_mul_of_one_le_of_one_le hP hP
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h3)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hm hN)
  have h4 := mul_le_mul_of_nonneg_left h2 hB
  have h5 : 0 ≤ P * B := mul_nonneg (zero_le_one.trans hP) hB
  linear_combination h1 + h4 + h5

/-- The mixture `∫ N(a, 2|t - w/β| D) Γ(dw)` is the law of `a + √|t - w/β| √(2D) y`. -/
lemma bind_gaussianLaw_eq_map (Γ : Measure ℝ) {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosSemidef) (a : R3) (t β : ℝ) :
    (Γ.bind fun w => gaussianLaw a ((2 * |t - w / β|) • D)) =
      (Γ.prod (stdGaussian R3)).map fun z => a + √|t - z.1 / β| • rootOp D z.2 := by
  set X : ℝ × R3 → R3 := fun z => a + √|t - z.1 / β| • rootOp D z.2 with hX
  have hXm : Measurable X := by fun_prop
  have hker : (fun w => gaussianLaw a ((2 * |t - w / β|) • D)) = fun w => (stdGaussian R3).map fun y => X (w, y) :=
    funext fun w => gaussianLaw_smul_eq hD a (abs_nonneg _)
  have hmeas : Measurable fun w : ℝ => (stdGaussian R3).map fun y => X (w, y) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ w : ℝ, ((stdGaussian R3).map fun y => X (w, y)) s = stdGaussian R3 (Prod.mk w ⁻¹' (X ⁻¹' s)) :=
      fun w => Measure.map_apply (hXm.comp measurable_prodMk_left) hs
    simp only [h1]
    exact measurable_measure_prodMk_left (hXm hs)
  refine Measure.ext fun s hs => ?_
  rw [hker, Measure.bind_apply hs hmeas.aemeasurable, Measure.map_apply hXm hs, Measure.prod_apply (hXm hs)]
  exact lintegral_congr fun w => Measure.map_apply (hXm.comp measurable_prodMk_left) hs

lemma abs_sqrt_shift_le (t w : ℝ) {β : ℝ} (hβ : 0 < β) : |(√|t - w / β| - √|t|)| ≤ √(|w| / β) := by
  refine (abs_sqrt_sub_sqrt_le_sqrt (abs_nonneg _) (abs_nonneg _)).trans (Real.sqrt_le_sqrt ?_)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hβ]

lemma div_rpow_half (w p : ℝ) {β : ℝ} (hβ : 0 < β) :
    (|w| / β) ^ (p / 2) = |w| ^ (p / 2) * β ^ (-(p / 2)) := by
  rw [Real.div_rpow (abs_nonneg _) hβ.le, Real.rpow_neg hβ.le, div_eq_mul_inv]

lemma norm_shift_rpow_le (a v : R3) (t w : ℝ) {β m n p : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 < p)
    (hv : ‖v‖ ≤ m * n) :
    ‖a + √|t - w / β| • v‖ ^ p ≤ 2 ^ p * ‖a‖ ^ p +
      2 ^ p * 2 ^ p * m ^ p * (|t| ^ (p / 2) * n ^ p + β ^ (-(p / 2)) * (|w| ^ (p / 2) * n ^ p)) := by
  have hs : √|t - w / β| ≤ √|t| + √(|w| / β) := by
    linarith [(le_abs_self _).trans (abs_sqrt_shift_le t w hβ)]
  have h1 : ‖a + √|t - w / β| • v‖ ≤ ‖a‖ + (√|t| + √(|w| / β)) * (m * n) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs hv (norm_nonneg _) (by positivity)
  have h2 : (√|t| + √(|w| / β)) ^ p ≤ 2 ^ p * (|t| ^ (p / 2) + |w| ^ (p / 2) * β ^ (-(p / 2))) := by
    refine (add_rpow_le_two_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp.le).trans_eq ?_
    rw [sqrt_rpow_eq (abs_nonneg _), sqrt_rpow_eq (div_nonneg (abs_nonneg _) hβ.le), div_rpow_half _ _ hβ]
  have h2p : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg zero_le_two _
  calc ‖a + √|t - w / β| • v‖ ^ p ≤ (‖a‖ + (√|t| + √(|w| / β)) * (m * n)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
    _ ≤ 2 ^ p * (‖a‖ ^ p + ((√|t| + √(|w| / β)) * (m * n)) ^ p) :=
        add_rpow_le_two_rpow (norm_nonneg _) (by positivity) hp.le
    _ = 2 ^ p * ‖a‖ ^ p + 2 ^ p * ((√|t| + √(|w| / β)) ^ p * (m ^ p * n ^ p)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hm hn, mul_add]
    _ ≤ 2 ^ p * ‖a‖ ^ p +
        2 ^ p * (2 ^ p * (|t| ^ (p / 2) + |w| ^ (p / 2) * β ^ (-(p / 2))) * (m ^ p * n ^ p)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ?_) h2p)
        exact mul_nonneg (Real.rpow_nonneg hm _) (Real.rpow_nonneg hn _)
    _ = _ := by ring

lemma norm_shift_sub_rpow_le (a v : R3) (t w : ℝ) {β m n p : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 < p)
    (hv : ‖v‖ ≤ m * n) :
    ‖(a + √|t - w / β| • v) - (a + √|t| • v)‖ ^ p ≤ β ^ (-(p / 2)) * m ^ p * (|w| ^ (p / 2) * n ^ p) := by
  have h1 : ‖(a + √|t - w / β| • v) - (a + √|t| • v)‖ ≤ √(|w| / β) * (m * n) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_sqrt_shift_le t w hβ) hv (norm_nonneg _) (Real.sqrt_nonneg _)
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 hp.le).trans_eq ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (mul_nonneg hm hn), Real.mul_rpow hm hn,
    sqrt_rpow_eq (div_nonneg (abs_nonneg _) hβ.le), div_rpow_half _ _ hβ]
  ring

/-- **The comparison law** (proof of Lemma 22.4): the `p`th moment of `∫ N(a, 2|t - w/β| D) Γ(dw)`, from the moment of
order `p/2`
of `Γ`. -/
lemma mixture_moment {Γ : Measure ℝ} [IsProbabilityMeasure Γ] {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosSemidef)
    {Dmax : ℝ} (hmax : ∀ ξ : Fin 3 → ℝ, ξ ⬝ᵥ (D *ᵥ ξ) ≤ Dmax * (ξ ⬝ᵥ ξ)) {p K : ℝ} (hp : 0 < p)
    (hint : Integrable (fun w : ℝ => |w| ^ (p / 2)) Γ) (hK : ∫ w, |w| ^ (p / 2) ∂Γ ≤ K)
    (a : R3) (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    let ρ := Γ.bind fun w => gaussianLaw a ((2 * |t - w / β|) • D)
    IsProbabilityMeasure ρ ∧ Integrable (fun x : R3 => ‖x‖ ^ p) ρ ∧
      ∫ x, ‖x‖ ^ p ∂ρ ≤ mixConst p Dmax K * (‖a‖ ^ p + |t| ^ (p / 2) + β ^ (-(p / 2))) := by
  intro ρ
  have hρ : ρ = _ := bind_gaussianLaw_eq_map Γ hD a t β
  have hXm : Measurable fun z : ℝ × R3 => a + √|t - z.1 / β| • rootOp D z.2 := by fun_prop
  have hNi := integrable_norm_rpow_stdGaussian hp
  have hI1 : Integrable (fun z : ℝ × R3 => ‖z.2‖ ^ p) (Γ.prod (stdGaussian R3)) := by
    simpa using (integrable_const (1 : ℝ) (μ := Γ)).mul_prod hNi
  have hI2 : Integrable (fun z : ℝ × R3 => |z.1| ^ (p / 2) * ‖z.2‖ ^ p) (Γ.prod (stdGaussian R3)) := hint.mul_prod hNi
  have hV1 : ∫ z : ℝ × R3, ‖z.2‖ ^ p ∂(Γ.prod (stdGaussian R3)) = ∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3 := by
    rw [integral_fun_snd fun y : R3 => ‖y‖ ^ p, probReal_univ, one_smul]
  have hN0 : 0 ≤ ∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3 := integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hV2 : ∫ z : ℝ × R3, |z.1| ^ (p / 2) * ‖z.2‖ ^ p ∂(Γ.prod (stdGaussian R3)) ≤
      max K 0 * ∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3 := by
    rw [integral_prod_mul (fun w : ℝ => |w| ^ (p / 2)) (fun y : R3 => ‖y‖ ^ p)]
    exact mul_le_mul_of_nonneg_right (hK.trans (le_max_left _ _)) hN0
  have hXc : Continuous fun x : R3 => ‖x‖ ^ p := continuous_norm.rpow_const fun _ => Or.inr hp.le
  have hbound := fun z : ℝ × R3 => norm_shift_rpow_le a (rootOp D z.2) t z.1 hβ (Real.sqrt_nonneg (2 * max Dmax 0))
    (norm_nonneg z.2) hp (norm_rootOp_le hD hmax z.2)
  have hi1 : Integrable (fun z : ℝ × R3 => |t| ^ (p / 2) * ‖z.2‖ ^ p +
      β ^ (-(p / 2)) * (|z.1| ^ (p / 2) * ‖z.2‖ ^ p)) (Γ.prod (stdGaussian R3)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hbi := (integrable_const (μ := Γ.prod (stdGaussian R3)) (2 ^ p * ‖a‖ ^ p)).add
    (hi1.const_mul (2 ^ p * 2 ^ p * √(2 * max Dmax 0) ^ p))
  have hXi : Integrable (fun z : ℝ × R3 => ‖a + √|t - z.1 / β| • rootOp D z.2‖ ^ p) (Γ.prod (stdGaussian R3)) := by
    refine hbi.mono' (hXc.measurable.comp hXm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbound z
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ]
    exact (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  · rw [hρ, integrable_map_measure hXc.aestronglyMeasurable hXm.aemeasurable]
    exact hXi
  · rw [hρ, integral_map hXm.aemeasurable hXc.aestronglyMeasurable]
    refine (integral_mono hXi hbi hbound).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hi1.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
      hV1]
    exact moment_arith (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hN0
      (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg hβ.le _) hV2

/-- **The coupling** (proof of Lemma 22.4) of `∫ N(a, 2|t - w/β| D) Γ(dw)` with `N(a, 2|t| D)` through one standard Gaussian
vector. -/
lemma mixture_coupling {Γ : Measure ℝ} [IsProbabilityMeasure Γ] {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.PosSemidef)
    {Dmax : ℝ} (hmax : ∀ ξ : Fin 3 → ℝ, ξ ⬝ᵥ (D *ᵥ ξ) ≤ Dmax * (ξ ⬝ᵥ ξ)) {p K : ℝ} (hp : 0 < p)
    (hint : Integrable (fun w : ℝ => |w| ^ (p / 2)) Γ) (hK : ∫ w, |w| ^ (p / 2) ∂Γ ≤ K)
    (a : R3) (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ π : Measure (R3 × R3), π.map Prod.fst = (Γ.bind fun w => gaussianLaw a ((2 * |t - w / β|) • D)) ∧
      π.map Prod.snd = gaussianLaw a ((2 * |t|) • D) ∧
      Integrable (fun q : R3 × R3 => ‖q.1 - q.2‖ ^ p) π ∧
      ∫ q, ‖q.1 - q.2‖ ^ p ∂π ≤ mixConst p Dmax K * β ^ (-(p / 2)) := by
  have hXm : Measurable fun z : ℝ × R3 => a + √|t - z.1 / β| • rootOp D z.2 := by fun_prop
  have hZm : Measurable fun z : ℝ × R3 => a + √|t| • rootOp D z.2 := by fun_prop
  have hNi := integrable_norm_rpow_stdGaussian hp
  have hI2 : Integrable (fun z : ℝ × R3 => |z.1| ^ (p / 2) * ‖z.2‖ ^ p) (Γ.prod (stdGaussian R3)) := hint.mul_prod hNi
  have hN0 : 0 ≤ ∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3 := integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hV2 : ∫ z : ℝ × R3, |z.1| ^ (p / 2) * ‖z.2‖ ^ p ∂(Γ.prod (stdGaussian R3)) ≤
      max K 0 * ∫ y : R3, ‖y‖ ^ p ∂stdGaussian R3 := by
    rw [integral_prod_mul (fun w : ℝ => |w| ^ (p / 2)) (fun y : R3 => ‖y‖ ^ p)]
    exact mul_le_mul_of_nonneg_right (hK.trans (le_max_left _ _)) hN0
  have hc : Continuous fun q : R3 × R3 => ‖q.1 - q.2‖ ^ p :=
    (continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hp.le
  have hdiff := fun z : ℝ × R3 => norm_shift_sub_rpow_le a (rootOp D z.2) t z.1 hβ
    (Real.sqrt_nonneg (2 * max Dmax 0)) (norm_nonneg z.2) hp (norm_rootOp_le hD hmax z.2)
  have hbi := hI2.const_mul (β ^ (-(p / 2)) * √(2 * max Dmax 0) ^ p)
  have hdi : Integrable (fun z : ℝ × R3 =>
      ‖(a + √|t - z.1 / β| • rootOp D z.2) - (a + √|t| • rootOp D z.2)‖ ^ p) (Γ.prod (stdGaussian R3)) := by
    refine hbi.mono' (hc.measurable.comp (hXm.prodMk hZm)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hdiff z
  refine ⟨(Γ.prod (stdGaussian R3)).map fun z =>
    (a + √|t - z.1 / β| • rootOp D z.2, a + √|t| • rootOp D z.2), ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (hXm.prodMk hZm), bind_gaussianLaw_eq_map Γ hD]
    rfl
  · rw [Measure.map_map measurable_snd (hXm.prodMk hZm), gaussianLaw_smul_eq hD a (abs_nonneg t)]
    have h1 : (Prod.snd ∘ fun z : ℝ × R3 => (a + √|t - z.1 / β| • rootOp D z.2, a + √|t| • rootOp D z.2)) =
        (fun y : R3 => a + √|t| • rootOp D y) ∘ Prod.snd := rfl
    have h2 : Measurable fun y : R3 => a + √|t| • rootOp D y := by fun_prop
    rw [h1, ← Measure.map_map h2 measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  · rw [integrable_map_measure hc.aestronglyMeasurable (hXm.prodMk hZm).aemeasurable]
    exact hdi
  · rw [integral_map (hXm.prodMk hZm).aemeasurable hc.aestronglyMeasurable]
    refine (integral_mono hdi hbi hdiff).trans ?_
    rw [integral_const_mul]
    exact coupling_arith (Real.one_le_rpow one_le_two hp.le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hN0
      (le_max_right _ _) (Real.rpow_nonneg hβ.le _) hV2

end QD.M16Spread
