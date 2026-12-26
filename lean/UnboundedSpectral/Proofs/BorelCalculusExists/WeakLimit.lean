module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Operators from limits of quadratic forms

If `⟪x, S_n x⟫ → q x` for every `x`, with `|⟪x, S_n x⟫| ≤ C ‖x‖²`, then `q x = ⟪x, S x⟫` for a bounded operator `S`:
by polarization `⟪S_n v, w⟫` converges for all `v, w`; the limit is a sesquilinear form bounded by `2 C ‖v‖ ‖w‖`
(the numerical-radius bound `‖S_n‖ ≤ 2 C`), hence of the form `⟪S v, w⟫` (Riesz).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- The polarization identity in the form used below. -/
lemma inner_apply_polarization {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : F →L[ℂ] F)
    (v w : F) :
    ⟪S v, w⟫_ℂ = (⟪S (v + w), v + w⟫_ℂ - ⟪S (v - w), v - w⟫_ℂ - Complex.I * ⟪S (v + Complex.I • w), v + Complex.I • w⟫_ℂ +
      Complex.I * ⟪S (v - Complex.I • w), v - Complex.I • w⟫_ℂ) / 4 :=
  inner_map_polarization' (S : F →ₗ[ℂ] F) v w

/-- `|⟪S v, w⟫| ≤ C (‖v‖² + ‖w‖²)` if `|⟪x, S x⟫| ≤ C ‖x‖²`. -/
lemma norm_inner_apply_le_of_quadratic {S : E →L[ℂ] E} {C : ℝ} (h : ∀ x, ‖⟪x, S x⟫_ℂ‖ ≤ C * ‖x‖ ^ 2)
    (v w : E) : ‖⟪S v, w⟫_ℂ‖ ≤ C * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h' : ∀ x, ‖⟪S x, x⟫_ℂ‖ ≤ C * ‖x‖ ^ 2 := fun x => by
    rw [← inner_conj_symm, RCLike.norm_conj]; exact h x
  rw [inner_apply_polarization]
  have p1 := parallelogram_law_with_norm ℂ v w
  have p2 := parallelogram_law_with_norm ℂ v (Complex.I • w)
  rw [norm_smul, Complex.norm_I, one_mul] at p2
  have e1 := h' (v + w)
  have e2 := h' (v - w)
  have e3 := h' (v + Complex.I • w)
  have e4 := h' (v - Complex.I • w)
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc ‖⟪S (v + w), v + w⟫_ℂ - ⟪S (v - w), v - w⟫_ℂ - Complex.I * ⟪S (v + Complex.I • w), v + Complex.I • w⟫_ℂ +
        Complex.I * ⟪S (v - Complex.I • w), v - Complex.I • w⟫_ℂ‖
      ≤ ‖⟪S (v + w), v + w⟫_ℂ‖ + ‖⟪S (v - w), v - w⟫_ℂ‖ + ‖⟪S (v + Complex.I • w), v + Complex.I • w⟫_ℂ‖ +
        ‖⟪S (v - Complex.I • w), v - Complex.I • w⟫_ℂ‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)) ?_
        · rw [norm_mul, Complex.norm_I, one_mul]
        · rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ C * ‖v + w‖ ^ 2 + C * ‖v - w‖ ^ 2 + C * ‖v + Complex.I • w‖ ^ 2 + C * ‖v - Complex.I • w‖ ^ 2 := by
        gcongr
    _ = C * (‖v‖ ^ 2 + ‖w‖ ^ 2) * 4 := by linear_combination C * p1 + C * p2

/-- **The numerical-radius bound**: `‖S‖ ≤ 2 C` if `|⟪x, S x⟫| ≤ C ‖x‖²`. -/
lemma opNorm_le_of_quadratic {S : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖⟪x, S x⟫_ℂ‖ ≤ C * ‖x‖ ^ 2) :
    ‖S‖ ≤ 2 * C := by
  refine S.opNorm_le_bound (by positivity) fun y => ?_
  by_cases hy : ‖y‖ = 0
  · have : y = 0 := norm_eq_zero.mp hy
    subst this
    simp
  have hy0 : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  set b := ‖S y‖
  set a := ‖y‖
  -- test with `x = (b / a) • y` against `S y`
  have key := norm_inner_apply_le_of_quadratic h (((b / a : ℝ) : ℂ) • y) (S y)
  rw [map_smul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_mul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at key
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at key
  have hb0 : 0 ≤ b := norm_nonneg _
  -- key : (b / a) * b ^ 2 ≤ C * ((b / a * a) ^ 2 + b ^ 2) = 2 C b²
  have e : b / a * a = b := div_mul_cancel₀ b (ne_of_gt hy0)
  rw [mul_pow, ← mul_pow, e] at key
  rcases eq_or_lt_of_le hb0 with hb' | hb'
  · rw [← hb']; positivity
  have : b / a ≤ 2 * C := by
    have h2 : b / a * b ^ 2 ≤ 2 * C * b ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  rwa [div_le_iff₀ hy0] at this

variable [CompleteSpace E]

/-- **An operator from a limit of quadratic forms.** -/
theorem exists_op_of_tendsto_quadratic (S : ℕ → E →L[ℂ] E) (q : E → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n x, ‖⟪x, S n x⟫_ℂ‖ ≤ C * ‖x‖ ^ 2) (hq : ∀ x, Tendsto (fun n => ⟪x, S n x⟫_ℂ) atTop (𝓝 (q x))) :
    ∃ T : E →L[ℂ] E, ∀ x, ⟪x, T x⟫_ℂ = q x := by
  -- the diagonal terms `⟪S n u, u⟫` converge to `conj (q u)`
  have hd : ∀ u, Tendsto (fun n => ⟪S n u, u⟫_ℂ) atTop (𝓝 (conj (q u))) := fun u => by
    have := (Complex.continuous_conj.tendsto _).comp (hq u)
    refine this.congr fun n => ?_
    simp [Function.comp_apply, inner_conj_symm]
  have hlim : ∀ v w, ∃ L, Tendsto (fun n => ⟪S n v, w⟫_ℂ) atTop (𝓝 L) := fun v w => by
    refine ⟨(conj (q (v + w)) - conj (q (v - w)) - Complex.I * conj (q (v + Complex.I • w)) +
      Complex.I * conj (q (v - Complex.I • w))) / 4, ?_⟩
    refine Tendsto.congr (fun n => (inner_apply_polarization (S n) v w).symm) ?_
    exact ((((hd _).sub (hd _)).sub ((hd _).const_mul _)).add ((hd _).const_mul _)).div_const _
  let B : E → E → ℂ := fun v w => limUnder atTop (fun n => ⟪S n v, w⟫_ℂ)
  have hB : ∀ v w, Tendsto (fun n => ⟪S n v, w⟫_ℂ) atTop (𝓝 (B v w)) := fun v w =>
    tendsto_nhds_limUnder (hlim v w)
  have H1 : ∀ v₁ v₂ w, B (v₁ + v₂) w = B v₁ w + B v₂ w := fun v₁ v₂ w =>
    tendsto_nhds_unique (hB _ _) (((hB v₁ w).add (hB v₂ w)).congr fun n => by
      rw [map_add, inner_add_left])
  have H2 : ∀ (c : ℂ) v w, B (c • v) w = starRingEnd ℂ c • B v w := fun c v w =>
    tendsto_nhds_unique (hB _ _) (((hB v w).const_mul (conj c)).congr fun n => by
      rw [map_smul, inner_smul_left])
  have H3 : ∀ v w₁ w₂, B v (w₁ + w₂) = B v w₁ + B v w₂ := fun v w₁ w₂ =>
    tendsto_nhds_unique (hB _ _) (((hB v w₁).add (hB v w₂)).congr fun n => by
      rw [inner_add_right])
  have H4 : ∀ (c : ℂ) v w, B v (c • w) = RingHom.id ℂ c • B v w := fun c v w =>
    tendsto_nhds_unique (hB _ _) (((hB v w).const_mul c).congr fun n => by
      rw [inner_smul_right])
  have hbound : ∀ v w, ‖B v w‖ ≤ 2 * C * ‖v‖ * ‖w‖ := fun v w => by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hB v w)) (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    calc ‖⟪S n v, w⟫_ℂ‖ ≤ ‖S n v‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖S n‖ * ‖v‖ * ‖w‖ := by gcongr; exact (S n).le_opNorm v
      _ ≤ 2 * C * ‖v‖ * ‖w‖ := by gcongr; exact opNorm_le_of_quadratic hC (hb n)
  let Bc : ContinuousLinearMap (starRingEnd ℂ) E (E →L[ℂ] ℂ) :=
    LinearMap.mkContinuous₂ (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B H1 H2 H3 H4) (2 * C) hbound
  refine ⟨InnerProductSpace.continuousLinearMapOfBilin Bc, fun x => ?_⟩
  rw [← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have e : Bc x x = B x x := rfl
  rw [e, tendsto_nhds_unique (hB x x) (hd x), Complex.conj_conj]

end UnboundedSpectral.BorelCalculusExists
