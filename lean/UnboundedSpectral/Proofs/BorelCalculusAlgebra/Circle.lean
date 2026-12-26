module

public import UnboundedSpectral.Proofs.BorelCalculusExists.BorelCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The bounded Borel calculus on the spectrum of a normal operator is multiplicative

For a normal `T` with spectral measures `ν x` on `σ(T)`, let `h(T)` be the operator with `⟪x, h(T) x⟫ = ∫ h dν x`
(`exists_op_integral_specMeasure`). It is linear in `h`, equals the continuous functional calculus on continuous `h`, and
bounded pointwise convergence `hₙ → h` gives weak convergence `hₙ(T) → h(T)` (dominated convergence and polarization).
Multiplicativity `(g h)(T) = g(T) h(T)` holds for continuous `g, h` (`cfcHom` is a homomorphism), then for continuous `g`
and bounded Borel `h` (monotone class in `h`), then for bounded Borel `g, h` (monotone class in `g`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusAlgebra

open UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E} (hT : IsStarNormal T)

omit [CompleteSpace E] in
/-- A bounded operator on a complex Hilbert space is determined by its quadratic form `x ↦ ⟪x, S x⟫`. -/
lemma ext_of_inner_self {S R : E →L[ℂ] E} (h : ∀ x, ⟪x, S x⟫_ℂ = ⟪x, R x⟫_ℂ) : S = R := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map (S : E →ₗ[ℂ] E) (R : E →ₗ[ℂ] E)).1 fun x => ?_)
  rw [← inner_conj_symm, ← inner_conj_symm ((R : E →ₗ[ℂ] E) x)]
  exact congrArg (starRingEnd ℂ) (h x)

omit [CompleteSpace E] in
/-- Convergence of the quadratic forms gives convergence of every matrix element (polarization). -/
lemma tendsto_inner_of_quadratic (S : ℕ → E →L[ℂ] E) (R : E →L[ℂ] E)
    (h : ∀ x, Tendsto (fun n => ⟪x, S n x⟫_ℂ) atTop (𝓝 ⟪x, R x⟫_ℂ)) (v w : E) :
    Tendsto (fun n => ⟪S n v, w⟫_ℂ) atTop (𝓝 ⟪R v, w⟫_ℂ) := by
  have hd : ∀ u, Tendsto (fun n => ⟪S n u, u⟫_ℂ) atTop (𝓝 ⟪R u, u⟫_ℂ) := fun u => by
    have := (Complex.continuous_conj.tendsto _).comp (h u)
    simp only [Function.comp_def, inner_conj_symm] at this
    exact this
  rw [inner_apply_polarization R v w]
  refine Tendsto.congr (fun n => (inner_apply_polarization (S n) v w).symm) ?_
  exact ((((hd _).sub (hd _)).sub ((hd _).const_mul _)).add ((hd _).const_mul _)).div_const _

open Classical in
/-- The operator `h(T)` of a bounded Borel function `h` on `σ(T)`. -/
noncomputable def circCalc (h : spectrum ℂ T → ℂ) : E →L[ℂ] E :=
  if H : ∃ S : E →L[ℂ] E, ∀ x, ⟪x, S x⟫_ℂ = ∫ w, h w ∂(specMeasure hT x) then H.choose else 0

lemma inner_circCalc (h : spectrum ℂ T → ℂ) (hm : Measurable h) (hb : ∃ C, ∀ w, ‖h w‖ ≤ C) (x : E) :
    ⟪x, circCalc hT h x⟫_ℂ = ∫ w, h w ∂(specMeasure hT x) := by
  have H := exists_op_integral_specMeasure hT h hm hb
  rw [circCalc, dite_eq_left_of_eq_true (eq_true H), H.choose_spec x]

lemma integrable_of_bounded {h : spectrum ℂ T → ℂ} (hm : Measurable h) (hb : ∃ C, ∀ w, ‖h w‖ ≤ C) (x : E) :
    Integrable h (specMeasure hT x) := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

lemma circCalc_add {f g : spectrum ℂ T → ℂ} (hf : Measurable f) (hfb : ∃ C, ∀ w, ‖f w‖ ≤ C) (hg : Measurable g)
    (hgb : ∃ C, ∀ w, ‖g w‖ ≤ C) : circCalc hT (f + g) = circCalc hT f + circCalc hT g := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  refine ext_of_inner_self fun x => ?_
  rw [inner_circCalc hT _ (hf.add hg) ⟨C + D, fun w => (norm_add_le _ _).trans (add_le_add (hC w) (hD w))⟩,
    add_apply, inner_add_right, inner_circCalc hT f hf ⟨C, hC⟩, inner_circCalc hT g hg ⟨D, hD⟩, Pi.add_def,
    integral_add (integrable_of_bounded hT hf ⟨C, hC⟩ x) (integrable_of_bounded hT hg ⟨D, hD⟩ x)]

lemma circCalc_smul (c : ℂ) {f : spectrum ℂ T → ℂ} (hf : Measurable f) (hfb : ∃ C, ∀ w, ‖f w‖ ≤ C) :
    circCalc hT (c • f) = c • circCalc hT f := by
  obtain ⟨C, hC⟩ := hfb
  refine ext_of_inner_self fun x => ?_
  rw [inner_circCalc hT _ (hf.const_smul c) ⟨‖c‖ * C, fun w => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg c)⟩,
    smul_apply, inner_smul_right, inner_circCalc hT f hf ⟨C, hC⟩, Pi.smul_def, integral_smul, smul_eq_mul]

/-- On continuous functions, `circCalc` is the continuous functional calculus. -/
lemma circCalc_continuous (g : C(spectrum ℂ T, ℂ)) : circCalc hT g = cfcHom hT g := by
  refine ext_of_inner_self fun x => ?_
  rw [inner_circCalc hT g g.continuous.measurable ⟨‖g‖, fun w => g.norm_coe_le_norm w⟩, integral_specMeasure]

/-- Bounded pointwise convergence `hₙ → h` gives weak convergence `hₙ(T) → h(T)`. -/
lemma tendsto_inner_circCalc (f : ℕ → spectrum ℂ T → ℂ) (g : spectrum ℂ T → ℂ) (C : ℝ)
    (hf : ∀ n, Measurable (f n)) (hC : ∀ n w, ‖f n w‖ ≤ C) (hlim : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w)))
    (v w : E) : Tendsto (fun n => ⟪circCalc hT (f n) v, w⟫_ℂ) atTop (𝓝 ⟪circCalc hT g v, w⟫_ℂ) := by
  have hgm : Measurable g := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)
  have hgC : ∀ w, ‖g w‖ ≤ C := fun w =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (hlim w)) (Eventually.of_forall fun n => hC n w)
  refine tendsto_inner_of_quadratic _ _ (fun x => ?_) v w
  rw [inner_circCalc hT g hgm ⟨C, hgC⟩]
  simp_rw [fun n => inner_circCalc hT (f n) (hf n) ⟨C, hC n⟩ x]
  exact tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hf n).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ (hC n)) (ae_of_all _ hlim)

omit [CompleteSpace E] in
/-- Two operators with the same limits of matrix elements are equal. -/
lemma eq_of_tendsto_inner {S R : ℕ → E →L[ℂ] E} {P Q : E →L[ℂ] E} (hSR : ∀ n, S n = R n)
    (hS : ∀ v w, Tendsto (fun n => ⟪S n v, w⟫_ℂ) atTop (𝓝 ⟪P v, w⟫_ℂ))
    (hR : ∀ v w, Tendsto (fun n => ⟪R n v, w⟫_ℂ) atTop (𝓝 ⟪Q v, w⟫_ℂ)) : P = Q := by
  ext v
  refine ext_inner_right ℂ fun w => tendsto_nhds_unique (hS v w) ?_
  simp_rw [hSR]
  exact hR v w

/-- The bounded Borel functions on `σ(T)` whose products with `g` are represented multiplicatively. -/
def IsMulLeft (g : spectrum ℂ T → ℂ) (h : spectrum ℂ T → ℂ) : Prop :=
  Measurable h ∧ (∃ C, ∀ w, ‖h w‖ ≤ C) ∧ circCalc hT (g * h) = circCalc hT g * circCalc hT h

omit [CompleteSpace E] in
lemma bounded_mul {g h : spectrum ℂ T → ℂ} (hg : ∃ C, ∀ w, ‖g w‖ ≤ C) (hh : ∃ C, ∀ w, ‖h w‖ ≤ C) :
    ∃ C, ∀ w, ‖(g * h) w‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  refine ⟨C * D, fun w => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC w) (hD w) (norm_nonneg _) ((norm_nonneg _).trans (hC w))

lemma isMulLeft_add {g : spectrum ℂ T → ℂ} (hg : Measurable g) (hgb : ∃ C, ∀ w, ‖g w‖ ≤ C)
    (f h : spectrum ℂ T → ℂ) (hf : IsMulLeft hT g f) (hh : IsMulLeft hT g h) : IsMulLeft hT g (f + h) := by
  obtain ⟨hfm, ⟨C, hC⟩, hfe⟩ := hf
  obtain ⟨hhm, ⟨D, hD⟩, hhe⟩ := hh
  refine ⟨hfm.add hhm, ⟨C + D, fun w => (norm_add_le _ _).trans (add_le_add (hC w) (hD w))⟩, ?_⟩
  rw [mul_add, circCalc_add hT (hg.mul hfm) (bounded_mul hgb ⟨C, hC⟩) (hg.mul hhm) (bounded_mul hgb ⟨D, hD⟩),
    circCalc_add hT hfm ⟨C, hC⟩ hhm ⟨D, hD⟩, hfe, hhe, mul_add]

lemma isMulLeft_smul {g : spectrum ℂ T → ℂ} (hg : Measurable g) (hgb : ∃ C, ∀ w, ‖g w‖ ≤ C)
    (c : ℂ) (f : spectrum ℂ T → ℂ) (hf : IsMulLeft hT g f) : IsMulLeft hT g (c • f) := by
  obtain ⟨hfm, ⟨C, hC⟩, hfe⟩ := hf
  refine ⟨hfm.const_smul c, ⟨‖c‖ * C, fun w => by
    rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg c)⟩, ?_⟩
  rw [mul_smul_comm, circCalc_smul hT c (hg.mul hfm) (bounded_mul hgb ⟨C, hC⟩), circCalc_smul hT c hfm ⟨C, hC⟩,
    hfe, mul_smul_comm]

lemma isMulLeft_lim {g : spectrum ℂ T → ℂ} (hg : Measurable g) (hgb : ∃ C, ∀ w, ‖g w‖ ≤ C)
    (f : ℕ → spectrum ℂ T → ℂ) (h : spectrum ℂ T → ℂ) (C : ℝ) (hf : ∀ n, IsMulLeft hT g (f n))
    (hC : ∀ n w, ‖f n w‖ ≤ C) (hlim : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (h w))) : IsMulLeft hT g h := by
  obtain ⟨D, hD⟩ := hgb
  have hfm : ∀ n, Measurable (f n) := fun n => (hf n).1
  have hhm : Measurable h := measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
  have hhC : ∀ w, ‖h w‖ ≤ C := fun w =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (hlim w)) (Eventually.of_forall fun n => hC n w)
  refine ⟨hhm, ⟨C, hhC⟩, eq_of_tendsto_inner (fun n => (hf n).2.2) ?_ ?_⟩
  · intro v w
    refine tendsto_inner_circCalc hT (fun n => g * f n) (g * h) (D * C) (fun n => hg.mul (hfm n))
      (fun n x => ?_) (fun x => (hlim x).const_mul (g x)) v w
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hD x) (hC n x) (norm_nonneg _) ((norm_nonneg _).trans (hD x))
  · intro v w
    simp_rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right (circCalc hT g)]
    exact tendsto_inner_circCalc hT f h C hfm hC hlim v _

/-- `(g h)(T) = g(T) h(T)` for continuous `g` and bounded Borel `h`. -/
lemma circCalc_mul_of_continuous (g : C(spectrum ℂ T, ℂ)) (h : spectrum ℂ T → ℂ) (hm : Measurable h)
    (hb : ∃ C, ∀ w, ‖h w‖ ≤ C) : IsMulLeft hT g h := by
  have hgb : ∃ C, ∀ w, ‖g w‖ ≤ C := ⟨‖g‖, fun w => g.norm_coe_le_norm w⟩
  refine monotoneClass_boundedBorel (P := IsMulLeft hT g) (fun k hk hkb => ⟨hk.measurable, hkb, ?_⟩)
    (isMulLeft_add hT g.continuous.measurable hgb) (isMulLeft_smul hT g.continuous.measurable hgb)
    (isMulLeft_lim hT g.continuous.measurable hgb) h hm hb
  have e : (⇑g * k : spectrum ℂ T → ℂ) = ⇑(g * ⟨k, hk⟩ : C(spectrum ℂ T, ℂ)) := rfl
  have ek : circCalc hT k = cfcHom hT ⟨k, hk⟩ := circCalc_continuous hT ⟨k, hk⟩
  rw [e, circCalc_continuous, map_mul, circCalc_continuous, ek]

/-- **Multiplicativity**: `(g h)(T) = g(T) h(T)` for bounded Borel `g, h` on `σ(T)`. -/
theorem circCalc_mul (g h : spectrum ℂ T → ℂ) (hgm : Measurable g) (hgb : ∃ C, ∀ w, ‖g w‖ ≤ C)
    (hhm : Measurable h) (hhb : ∃ C, ∀ w, ‖h w‖ ≤ C) :
    circCalc hT (g * h) = circCalc hT g * circCalc hT h := by
  let Q : (spectrum ℂ T → ℂ) → Prop := fun k =>
    Measurable k ∧ (∃ C, ∀ w, ‖k w‖ ≤ C) ∧ circCalc hT (k * h) = circCalc hT k * circCalc hT h
  have hQ : Q g := by
    refine monotoneClass_boundedBorel (P := Q)
      (fun k hk hkb => ⟨hk.measurable, hkb, (circCalc_mul_of_continuous hT ⟨k, hk⟩ h hhm hhb).2.2⟩)
      (fun f k hf hk => ?_) (fun c f hf => ?_) (fun f k C hf hC hlim => ?_) g hgm hgb
    · obtain ⟨hfm, ⟨C, hC⟩, hfe⟩ := hf
      obtain ⟨hkm, ⟨D, hD⟩, hke⟩ := hk
      refine ⟨hfm.add hkm, ⟨C + D, fun w => (norm_add_le _ _).trans (add_le_add (hC w) (hD w))⟩, ?_⟩
      rw [add_mul, circCalc_add hT (hfm.mul hhm) (bounded_mul ⟨C, hC⟩ hhb) (hkm.mul hhm) (bounded_mul ⟨D, hD⟩ hhb),
        circCalc_add hT hfm ⟨C, hC⟩ hkm ⟨D, hD⟩, hfe, hke, add_mul]
    · obtain ⟨hfm, ⟨C, hC⟩, hfe⟩ := hf
      have hcb : ∃ C', ∀ w, ‖(c • f) w‖ ≤ C' := ⟨‖c‖ * C, fun w => by
        rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg c)⟩
      refine ⟨hfm.const_smul c, hcb, ?_⟩
      rw [smul_mul_assoc, circCalc_smul hT c (hfm.mul hhm) (bounded_mul ⟨C, hC⟩ hhb), circCalc_smul hT c hfm ⟨C, hC⟩,
        hfe, smul_mul_assoc]
    · obtain ⟨D, hD⟩ := hhb
      have hfm : ∀ n, Measurable (f n) := fun n => (hf n).1
      have hkm : Measurable k := measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
      have hkC : ∀ w, ‖k w‖ ≤ C := fun w =>
        le_of_tendsto ((continuous_norm.tendsto _).comp (hlim w)) (Eventually.of_forall fun n => hC n w)
      refine ⟨hkm, ⟨C, hkC⟩, eq_of_tendsto_inner (fun n => (hf n).2.2) ?_ ?_⟩
      · intro v w
        refine tendsto_inner_circCalc hT (fun n => f n * h) (k * h) (C * D) (fun n => (hfm n).mul hhm)
          (fun n x => ?_) (fun x => (hlim x).mul_const (h x)) v w
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hC n x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC n x))
      · intro v w
        simp_rw [mul_apply_eq_comp]
        exact tendsto_inner_circCalc hT f k C hfm hC hlim _ w
  exact hQ.2.2

end UnboundedSpectral.BorelCalculusAlgebra
