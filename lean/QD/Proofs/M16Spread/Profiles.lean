module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Polynomial.Roots
public import QD.Defs.M16.Spread

/-!
# Lemma 22.4: the profiles `θ^k χ(θ)`

The Gram matrix of `1, θ, …, θ^{n-1}` for the weight `χ²` is positive definite
((22.2), uniformly in the dimension of the coefficients), Parseval, and the rapid decay of the transforms of `θ^k χ`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace QD.M16Spread

/-- The transform `ŵ` of a Schwartz function is Mathlib's Fourier transform at `w / (2π)`. -/
lemma fourierR_eq_fourier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (g : SchwartzMap ℝ V) (w : ℝ) :
    fourierR (g : ℝ → V) w = 𝓕 g (w / (2 * Real.pi)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourierR]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  congr 2
  have h : inner ℝ θ (w / (2 * Real.pi)) = w / (2 * Real.pi) * θ := rfl
  rw [h]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **Parseval** in the normalization of `QD.fourierR`. -/
lemma integral_normSq_fourierR {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (g : SchwartzMap ℝ V) : ∫ w, ‖fourierR (g : ℝ → V) w‖ ^ 2 = 2 * Real.pi * ∫ θ, ‖g θ‖ ^ 2 := by
  simp only [fourierR_eq_fourier]
  rw [Measure.integral_comp_div (fun ξ => ‖𝓕 g ξ‖ ^ 2), SchwartzMap.integral_norm_sq_fourier,
    abs_of_pos Real.two_pi_pos, smul_eq_mul]

/-- Every weighted square of the transform of a Schwartz function is integrable. -/
lemma integrable_rpow_mul_normSq_fourierR {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (g : SchwartzMap ℝ V) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w : ℝ => |w| ^ q * ‖fourierR (g : ℝ → V) w‖ ^ 2) := by
  have h2 : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 _ h2)
  set h : SchwartzMap ℝ V := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 g) with hh
  have hev : ∀ w, fourierR (g : ℝ → V) w = h w := by
    intro w
    rw [fourierR_eq_fourier, div_eq_inv_mul]
    rfl
  simp only [hev]
  obtain ⟨n, hn⟩ := exists_nat_ge q
  set S : ℝ := SchwartzMap.seminorm ℝ 0 0 h with hS
  have hint : Integrable fun w : ℝ => S * (‖w‖ ^ 0 * ‖h w‖ + ‖w‖ ^ n * ‖h w‖) :=
    ((h.integrable_pow_mul volume 0).add (h.integrable_pow_mul volume n)).const_mul S
  refine hint.mono' ?_ (ae_of_all _ fun w => ?_)
  · exact ((continuous_abs.rpow_const fun _ => Or.inr hq).mul (h.continuous.norm.pow 2)).aestronglyMeasurable
  have hw : |w| ^ q ≤ 1 + |w| ^ n := by
    rcases le_total |w| 1 with h1 | h1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_one (abs_nonneg _) h1 hq) (pow_nonneg (abs_nonneg _) _)
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 hn
  have hS' : ‖h w‖ ≤ S := SchwartzMap.norm_le_seminorm ℝ h w
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)), pow_zero, one_mul,
    Real.norm_eq_abs]
  calc |w| ^ q * ‖h w‖ ^ 2 ≤ (1 + |w| ^ n) * (S * ‖h w‖) := by
        refine mul_le_mul hw ?_ (sq_nonneg _) (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hS' (norm_nonneg _)
    _ = S * (‖h w‖ + |w| ^ n * ‖h w‖) := by ring

/-- The `(χ_k)` of `QD.monomialProfile`, `k < n`, as complex Schwartz functions. -/
noncomputable def profile {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (k : ℕ) : SchwartzMap ℝ ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun θ => (monomialProfile k χ θ : ℂ))
    ((hc.mul_left (f := fun θ : ℝ => θ ^ k)).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow k).mul hχ))

lemma profile_apply {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (k : ℕ) (θ : ℝ) :
    profile hχ hc k θ = ((θ ^ k * χ θ : ℝ) : ℂ) :=
  rfl

/-- No nonzero combination of the profiles vanishes identically: `χ` is nonzero on an interval. -/
lemma exists_profile_ne {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ ≠ 0) {n : ℕ}
    {a : Fin n → ℂ} (ha : a ≠ 0) : ∃ θ, ∑ k : Fin n, profile hχ hc k θ * a k ≠ 0 := by
  by_contra H
  push Not at H
  apply ha
  obtain ⟨θ₀, hθ₀⟩ := Function.ne_iff.1 h0
  have hopen : IsOpen {θ | χ θ ≠ 0} := isOpen_ne.preimage hχ.continuous
  have hinf : Set.Infinite {θ | χ θ ≠ 0} := infinite_of_mem_nhds θ₀ (hopen.mem_nhds hθ₀)
  set P : Polynomial ℂ := ∑ k : Fin n, Polynomial.monomial (k : ℕ) (a k) with hP
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine (hinf.image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have h1 : ∑ k : Fin n, profile hχ hc k θ * a k = (χ θ : ℂ) * P.eval (θ : ℂ) := by
      rw [hP, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [profile_apply, Polynomial.eval_monomial]
      push_cast
      ring
    rw [H θ] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 hθ)
  funext k
  have h2 := congrArg (fun Q : Polynomial ℂ => Q.coeff (k : ℕ)) hP0
  simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h2

/-- **The Gram matrix of the profiles is positive definite** (scalar coefficients). -/
lemma exists_gram_scalar {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ ≠ 0) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin n → ℂ,
      c * ∑ k, ‖a k‖ ^ 2 ≤ ∫ θ, ‖∑ k : Fin n, profile hχ hc k θ * a k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun a => by simp⟩
  set F : (Fin n → ℂ) → ℝ := fun a => ∫ θ, ‖∑ k : Fin n, profile hχ hc k θ * a k‖ ^ 2 with hF
  have hcont : ∀ a : Fin n → ℂ, Continuous fun θ => ‖∑ k : Fin n, profile hχ hc k θ * a k‖ ^ 2 := by
    intro a
    fun_prop
  have hzero : ∀ (a : Fin n → ℂ) (θ : ℝ), θ ∉ tsupport χ →
      ‖∑ k : Fin n, profile hχ hc k θ * a k‖ ^ 2 = 0 := by
    intro a θ hθ
    simp [profile_apply, image_eq_zero_of_notMem_tsupport hθ]
  have hFc : Continuous F := by
    have h1 : F = fun a => ∫ θ in tsupport χ, ‖∑ k : Fin n, profile hχ hc k θ * a k‖ ^ 2 :=
      funext fun a => (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero a)).symm
    rw [h1]
    refine continuous_parametric_integral_of_continuous ?_ hc.isCompact
    fun_prop
  have hFpos : ∀ a : Fin n → ℂ, a ≠ 0 → 0 < F a := by
    intro a ha
    obtain ⟨θ, hθ⟩ := exists_profile_ne hχ hc h0 ha
    exact (hcont a).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.intro hc.isCompact (hzero a))
      (fun _ => sq_nonneg _) (x := θ) (pow_ne_zero 2 (norm_ne_zero_iff.2 hθ))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a₀, ha₀, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hFc.continuousOn
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    simp at ha₀
  refine ⟨F a₀ / n, div_pos (hFpos a₀ ha₀0) (Nat.cast_pos.2 hn), fun a => ?_⟩
  change _ ≤ F a
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hF]
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hhom : F a = ‖a‖ ^ 2 * F (‖a‖⁻¹ • a) := by
    simp only [hF, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, norm_smul, norm_inv, norm_norm, mul_pow]
    rw [integral_const_mul, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hna.ne'), one_mul]
  have hmem : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  have hsum : ∑ k, ‖a k‖ ^ 2 ≤ n * ‖a‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (‖a‖ ^ 2) fun k _ => ?_).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a k) 2
  calc F a₀ / n * ∑ k, ‖a k‖ ^ 2 ≤ F a₀ / n * (n * ‖a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (hFpos a₀ ha₀0).le (Nat.cast_nonneg _))
    _ = ‖a‖ ^ 2 * F a₀ := by
        have : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
        field_simp
    _ ≤ F a := by
        rw [hhom]
        exact mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin _ hmem) (sq_nonneg _)

/-- **(22.2)** with vector coefficients; the constant does not depend on the dimension. -/
lemma exists_gram {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ ≠ 0) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι] (u : Fin n → EuclideanSpace ℂ ι),
      c * ∑ k, ‖u k‖ ^ 2 ≤ ∫ θ, ‖∑ k : Fin n, profile hχ hc k θ • u k‖ ^ 2 := by
  obtain ⟨c, hc0, h⟩ := exists_gram_scalar hχ hc h0 n
  refine ⟨c, hc0, fun ι _ u => ?_⟩
  have hint : ∀ i : ι, Integrable fun θ => ‖∑ k : Fin n, profile hχ hc k θ * u k i‖ ^ 2 := by
    intro i
    have hcont : Continuous fun θ => ‖∑ k : Fin n, profile hχ hc k θ * u k i‖ ^ 2 := by fun_prop
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact fun θ hθ => ?_)
    simp [profile_apply, image_eq_zero_of_notMem_tsupport hθ]
  have hsplit : ∀ θ, ‖∑ k : Fin n, profile hχ hc k θ • u k‖ ^ 2 =
      ∑ i, ‖∑ k : Fin n, profile hχ hc k θ * u k i‖ ^ 2 := by
    intro θ
    rw [EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hsplit, EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h fun k => u k i

end QD.M16Spread
