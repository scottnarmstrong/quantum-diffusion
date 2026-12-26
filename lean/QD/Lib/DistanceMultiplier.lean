module

public import QD.Defs.Setting.Boundary
public import QD.Lib.ColumnParseval
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Library: distance multipliers of bounded operators on `ℓ²(ℤ³ × Fin M)`

proof of Lemma 20.4 and the proof of Lemma 20.5. For a bounded `T` and a function `m(ξ) = ∫ e^{2πi w·ξ} g(w) dw` with
`g ∈ L¹`, the matrix `m((x - y)/R) T_xy` is the matrix of a bounded operator of norm at most `‖g‖_{L¹} ‖T‖`, being the average of
conjugates of `T` by characters.

* `exists_multiplier`: the bound for `m` smooth with compact support;
* `exists_multiplier_character`: for `(e^{i p·ξ} - 1) m(ξ)` the norm is at most `C |p| ‖T‖`, since the Fourier transform of this
  product is a difference of translates.

Generalizes `exists_cut` of `QD.Proofs.IncrementsTime.Operators`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff RealInnerProductSpace

namespace QD.Lib.DistanceMultiplier

open QD.Lib.ColumnParseval

variable {M : ℕ}

lemma siteMultiplier_apply {g : Site → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (v : Hil M) (a : Site × Fin M) :
    (siteMultiplier M g v : Site × Fin M → ℂ) a = g a.1 * (v : Site × Fin M → ℂ) a := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := ⟨1, zero_le_one, hg⟩
  rw [siteMultiplier, dite_eq_left h]
  rfl

lemma norm_siteMultiplier_le {g : Site → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (v : Hil M) : ‖siteMultiplier M g v‖ ≤ ‖v‖ := by
  have e : siteMultiplier M g v = siteMulLin g hg v := by
    ext a
    rw [siteMultiplier_apply hg]
    rfl
  rw [e]
  exact (norm_siteMulLin_le g hg zero_le_one v).trans_eq (one_mul _)

/-- The character `x ↦ e^{2πi ξ·x/R}` of the lattice. -/
noncomputable def latChar (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (x : Site) : ℂ :=
  (Real.fourierChar ⟪ξ, R⁻¹ • Site.toE x⟫ : ℂ)

lemma norm_latChar (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (x : Site) : ‖latChar R ξ x‖ ≤ 1 :=
  (Circle.norm_coe _).le

lemma continuous_latChar (R : ℝ) (x : Site) : Continuous fun ξ => latChar R ξ x :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

lemma continuous_multiplier (R : ℝ) (v : Hil M) : Continuous fun ξ => siteMultiplier M (latChar R ξ) v := by
  have h := lp.hasSum_single (p := 2) (by norm_num) v
  have key : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (c : Site × Fin M) (z : ℂ),
      siteMultiplier M (latChar R ξ) (lp.single 2 c z) = latChar R ξ c.1 • lp.single 2 c z := by
    intro ξ c z
    ext a
    rw [siteMultiplier_apply (norm_latChar R ξ), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    split_ifs with k
    · rw [k]
    · rw [mul_zero, mul_zero]
  have hu : TendstoUniformly
      (fun (F : Finset (Site × Fin M)) ξ => ∑ c ∈ F, latChar R ξ c.1 • lp.single 2 c ((v : Site × Fin M → ℂ) c))
      (fun ξ => siteMultiplier M (latChar R ξ) v) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with F hF ξ
    have e : ∑ c ∈ F, latChar R ξ c.1 • lp.single 2 c ((v : Site × Fin M → ℂ) c) =
        siteMultiplier M (latChar R ξ) (∑ c ∈ F, lp.single 2 c ((v : Site × Fin M → ℂ) c)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun c _ => (key ξ c _).symm
    rw [e, dist_eq_norm, ← map_sub]
    refine (norm_siteMultiplier_le (norm_latChar R ξ) _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hF
  exact hu.continuous (Frequently.of_forall fun F => continuous_finsetSum _ fun c _ =>
    (continuous_latChar R c.1).smul continuous_const)

/-- **The multiplier with an integrable Fourier density** `g`: the matrix `(∫ e^{2πi w·(x-y)/R} g(w) dw) T_xy` is that of a
bounded operator of norm at most `‖g‖_{L¹} ‖T‖`. -/
lemma exists_density_multiplier {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hint : Integrable g) (hcont : Continuous g)
    (R : ℝ) (T : Hil M →L[ℂ] Hil M) : ∃ C : Hil M →L[ℂ] Hil M, ‖C‖ ≤ (∫ w, ‖g w‖) * ‖T‖ ∧
      ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, C (basisVec b.1 b.2)⟫_ℂ =
        (∫ w, (Real.fourierChar ⟪w, R⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℂ) * g w) *
          ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  set F : EuclideanSpace ℝ (Fin 3) → Hil M → Hil M := fun ξ v =>
    siteMultiplier M (latChar R ξ) (T (siteMultiplier M (latChar R (-ξ)) v)) with hF
  have hFn : ∀ ξ v, ‖F ξ v‖ ≤ ‖T‖ * ‖v‖ := fun ξ v =>
    (norm_siteMultiplier_le (norm_latChar R ξ) _).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_siteMultiplier_le (norm_latChar R _) v) (norm_nonneg _)))
  have hFc : ∀ v, Continuous fun ξ => F ξ v := by
    intro v
    have hw : Continuous fun ξ => T (siteMultiplier M (latChar R (-ξ)) v) :=
      T.continuous.comp ((continuous_multiplier R v).comp continuous_neg)
    refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Tendsto (fun ξ => ‖T (siteMultiplier M (latChar R (-ξ)) v) - T (siteMultiplier M (latChar R (-ξ₀)) v)‖)
        (𝓝 ξ₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (hw.tendsto ξ₀)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1
      ((continuous_multiplier R (T (siteMultiplier M (latChar R (-ξ₀)) v))).tendsto ξ₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ξ => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (siteMultiplier M (latChar R ξ) (T (siteMultiplier M (latChar R (-ξ₀)) v))) _).trans
      (add_le_add ?_ le_rfl)
    simp only [hF]
    rw [← map_sub]
    exact norm_siteMultiplier_le (norm_latChar R ξ) _
  have hbd : ∀ v ξ, ‖g ξ • F ξ v‖ ≤ ‖g ξ‖ * (‖T‖ * ‖v‖) := fun v ξ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hFn ξ v) (norm_nonneg _)
  have hFi : ∀ v, Integrable fun ξ => g ξ • F ξ v := fun v =>
    (hint.norm.mul_const _).mono' (hcont.smul (hFc v)).aestronglyMeasurable (ae_of_all _ (hbd v))
  set L : Hil M →ₗ[ℂ] Hil M :=
    { toFun := fun v => ∫ ξ, g ξ • F ξ v
      map_add' := fun v w => by
        rw [← integral_add (hFi v) (hFi w)]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only [hF, map_add, smul_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only [hF, map_smul]
        exact smul_comm _ _ _ } with hL
  have hLn : ∀ v, ‖L v‖ ≤ (∫ ξ, ‖g ξ‖) * ‖T‖ * ‖v‖ := by
    intro v
    rw [mul_assoc, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hint.norm.mul_const _) (ae_of_all _ (hbd v))
  refine ⟨L.mkContinuous _ hLn, L.mkContinuous_norm_le
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)) hLn, fun a b => ?_⟩
  change ⟪basisVec a.1 a.2, ∫ ξ, g ξ • F ξ (basisVec b.1 b.2)⟫_ℂ = _
  rw [← integral_inner (hFi _)]
  have hpt : ∀ ξ, ⟪basisVec a.1 a.2, g ξ • F ξ (basisVec b.1 b.2)⟫_ℂ =
      ((Real.fourierChar ⟪ξ, R⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℂ) * g ξ) *
        ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
    intro ξ
    have hb : siteMultiplier M (latChar R (-ξ)) (basisVec b.1 b.2) = latChar R (-ξ) b.1 • basisVec b.1 b.2 := by
      ext c
      rw [siteMultiplier_apply (norm_latChar R _), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec,
        lp.single_apply, Pi.single_apply]
      split_ifs with k
      · rw [k]
      · rw [mul_zero, mul_zero]
    have hchar : (Real.fourierChar ⟪ξ, R⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℂ) =
        latChar R ξ a.1 * latChar R (-ξ) b.1 := by
      rw [latChar, latChar, smul_sub, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul,
        inner_neg_left]
    rw [inner_smul_right, inner_basisVec_left]
    simp only [hF]
    rw [siteMultiplier_apply (norm_latChar R _), hb, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ← inner_basisVec_left, hchar]
    ring
  simp only [hpt]
  rw [integral_mul_const]

/-- A Fourier density of a smooth compactly supported function on `ℝ³`, together with its translation estimate. -/
lemma exists_density {m : EuclideanSpace ℝ (Fin 3) → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℂ, Integrable g ∧ Continuous g ∧
      (∀ v, m v = ∫ w, (Real.fourierChar ⟪w, v⟫ : ℂ) * g w) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ∫ w, ‖g (w - s) - g w‖ ≤ K * ‖s‖ := by
  set G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := FourierTransform.fourier (hc.toSchwartzMap hm) with hG
  have hrep : ∀ v, m v = ∫ w, (Real.fourierChar ⟪w, v⟫ : ℂ) * G w := by
    intro v
    have h1 : FourierTransformInv.fourierInv G = hc.toSchwartzMap hm := FourierTransform.fourierInv_fourier_eq _
    have h2 := congrArg (fun u : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ => u v) h1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h2
    exact h2.symm
  set D : SchwartzMap (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :=
    SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ G with hD
  have hDi : Integrable D := D.integrable
  have hder : ∀ w, HasFDerivAt G (D w) w := fun w => by
    rw [hD, SchwartzMap.fderivCLM_apply]
    exact G.differentiableAt.hasFDerivAt
  refine ⟨G, G.integrable, G.continuous, hrep, ∫ w, ‖D w‖, integral_nonneg fun _ => norm_nonneg _, fun s => ?_⟩
  have hseg : ∀ w, G (w - s) - G w = ∫ t in (0 : ℝ)..1, D (w - t • s) (-s) := by
    intro w
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (w - t • s)) (D (w - t • s) (-s)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => w - t • s) (-s) t := by
        simpa using ((hasDerivAt_id t).smul_const s).const_sub w
      exact (hder _).comp_hasDerivAt t h1
    have hco : Continuous fun t : ℝ => D (w - t • s) (-s) :=
      (D.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hco.intervalIntegrable _ _), one_smul,
      zero_smul, sub_zero]
  have hI : Integrable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) => ‖D (w - t • s)‖ * ‖s‖)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hco : Continuous (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) => ‖D (w - t • s)‖ * ‖s‖) :=
      ((D.continuous.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).norm).mul continuous_const
    refine (integrable_prod_iff' hco.aestronglyMeasurable).2 ⟨ae_of_all _ fun t => ?_, ?_⟩
    · exact (hDi.norm.comp_sub_right (t • s)).mul_const _
    · have e : (fun t : ℝ => ∫ w, ‖Function.uncurry
          (fun (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) => ‖D (w - t • s)‖ * ‖s‖) (w, t)‖) =
          fun _ => (∫ w, ‖D w‖) * ‖s‖ := by
        funext t
        simp only [Function.uncurry, norm_mul, norm_norm]
        rw [integral_mul_const, integral_sub_right_eq_self (fun w => ‖D w‖) (t • s)]
      rw [e]
      exact integrable_const _
  have hb : ∀ w, ‖G (w - s) - G w‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖D (w - t • s)‖ * ‖s‖ := by
    intro w
    rw [hseg, intervalIntegral.integral_of_le zero_le_one]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun t => ?_)
    · have hco : Continuous fun t : ℝ => ‖D (w - t • s)‖ * ‖s‖ :=
        ((D.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm).mul continuous_const
      exact hco.integrableOn_Ioc
    · refine ((D (w - t • s)).le_opNorm _).trans_eq ?_
      rw [norm_neg]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI.integral_prod_left
    (ae_of_all _ hb)).trans_eq ?_
  change ∫ w : EuclideanSpace ℝ (Fin 3), (∫ t in Set.Ioc (0 : ℝ) 1, ‖D (w - t • s)‖ * ‖s‖) = _
  rw [integral_integral_swap (f := fun (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) => ‖D (w - t • s)‖ * ‖s‖) hI]
  have e : ∀ t : ℝ, ∫ w, ‖D (w - t • s)‖ * ‖s‖ = (∫ w, ‖D w‖) * ‖s‖ := fun t => by
    rw [integral_mul_const, integral_sub_right_eq_self (fun w => ‖D w‖) (t • s)]
  simp only [e]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

/-- **Distance multipliers by a smooth compactly supported function**, with a norm bound independent of `R`. -/
lemma exists_multiplier {m : EuclideanSpace ℝ (Fin 3) → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M, ‖C‖ ≤ K * ‖T‖ ∧
      ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, C (basisVec b.1 b.2)⟫_ℂ =
        m (R⁻¹ • (Site.toE a.1 - Site.toE b.1)) * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  obtain ⟨g, hint, hcont, hrep, -⟩ := exists_density hm hc
  refine ⟨∫ w, ‖g w‖, integral_nonneg fun _ => norm_nonneg _, fun M R T => ?_⟩
  obtain ⟨C, hC, he⟩ := exists_density_multiplier hint hcont R T
  exact ⟨C, hC, fun a b => by rw [he, ← hrep]⟩

/-- **Distance multipliers by `(e^{i p·ξ} - 1) m(ξ)`**: the norm is at most `K |p| ‖T‖`, with `K` independent of `R` and `p`. -/
lemma exists_multiplier_character {m : EuclideanSpace ℝ (Fin 3) → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (R : ℝ) (p : EuclideanSpace ℝ (Fin 3))
      (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M, ‖C‖ ≤ K * ‖p‖ * ‖T‖ ∧
      ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, C (basisVec b.1 b.2)⟫_ℂ =
        (Complex.exp (Complex.I * (⟪p, R⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℝ)) - 1) *
          m (R⁻¹ • (Site.toE a.1 - Site.toE b.1)) * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  obtain ⟨g, hint, hcont, hrep, K, hK0, hK⟩ := exists_density hm hc
  refine ⟨K, hK0, fun M R p T => ?_⟩
  set s : EuclideanSpace ℝ (Fin 3) := (2 * Real.pi)⁻¹ • p with hs
  have hgs : Integrable fun w => g (w - s) := hint.comp_sub_right s
  obtain ⟨C, hC, he⟩ := exists_density_multiplier (g := fun w => g (w - s) - g w) (hgs.sub hint)
    ((hcont.comp (continuous_id.sub continuous_const)).sub hcont) R T
  have hsp : ‖s‖ ≤ ‖p‖ := by
    rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
    refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
    linarith only [Real.two_le_pi]
  refine ⟨C, hC.trans (mul_le_mul_of_nonneg_right ((hK s).trans (mul_le_mul_of_nonneg_left hsp hK0))
    (norm_nonneg _)), fun a b => ?_⟩
  rw [he]
  congr 1
  set v := R⁻¹ • (Site.toE a.1 - Site.toE b.1) with hv
  have hint' : ∀ g' : EuclideanSpace ℝ (Fin 3) → ℂ, Integrable g' →
      Integrable fun w => (Real.fourierChar ⟪w, v⟫ : ℂ) * g' w := fun g' hg' => by
    refine hg'.bdd_mul (c := 1) ?_ (ae_of_all _ fun w => (Circle.norm_coe _).le)
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable
  have hshift : ∫ w, (Real.fourierChar ⟪w, v⟫ : ℂ) * g (w - s) = (Real.fourierChar ⟪s, v⟫ : ℂ) * m v := by
    rw [← integral_add_right_eq_self (fun w => (Real.fourierChar ⟪w, v⟫ : ℂ) * g (w - s)) s, hrep,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hch : (Real.fourierChar ⟪s, v⟫ : ℂ) = Complex.exp (Complex.I * (⟪p, v⟫ : ℝ)) := by
    rw [Real.fourierChar_apply]
    congr 1
    rw [hs, real_inner_smul_left, mul_inv_cancel_left₀ Real.two_pi_pos.ne', mul_comm]
  have e : (fun w => (Real.fourierChar ⟪w, v⟫ : ℂ) * (g (w - s) - g w)) =
      fun w => (Real.fourierChar ⟪w, v⟫ : ℂ) * g (w - s) - (Real.fourierChar ⟪w, v⟫ : ℂ) * g w := by
    funext w
    rw [mul_sub]
  rw [e, integral_sub (hint' _ hgs) (hint' _ hint), hshift, ← hrep, hch]
  ring

end QD.Lib.DistanceMultiplier
