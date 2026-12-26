module

public import QD.Proofs.M9MultiplierClaim.Compact
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Claim `M9MultiplierClaim`, profiles agreeing with `u^{-k}` at infinity: the dyadic decomposition

§14.13. With a bump `b` equal to `1` on `[-1,1]` and supported in `(-2,2)`, and `χ(v) = b(v) - b(2v)`,
`b(u) + ∑_{j<J} χ(u/2^{j+1}) = b(u/2^J)`. Where `χ(u/2^{j+1}) ≠ 0`, `|u| > 2^j ≥ 1`, so `ψ(u) χ(u/2^{j+1}) = 2^{-(j+1)k} g(u/2^{j+1})`
with the fixed smooth compactly supported `g(v) = χ(v) v^{-k}`. On a finite cube only finitely many scales occur, and the compactly
supported bound applies to `ψ b` and to each `g` at scale `2^{j+1} a`; the factors `2^{-(j+1)k} ≤ 2^{-j}` sum to at most `2`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator FourierTransform ContDiff

namespace QD.M9MultiplierClaim

/-- The bump equal to `1` on `[-1,1]` and supported in `(-2,2)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

lemma bump_eq_one {v : ℝ} (hv : |v| ≤ 1) : bump v = 1 :=
  bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hv)

lemma bump_eq_zero {v : ℝ} (hv : 2 ≤ |v|) : bump v = 0 :=
  bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hv)

/-- The dyadic annulus profile `χ(v) = b(v) - b(2v)`. -/
noncomputable def annulus (v : ℝ) : ℝ := bump v - bump (2 * v)

lemma annulus_eq_zero {v : ℝ} (hv : |v| ≤ 1 / 2) : annulus v = 0 := by
  have h2 : |2 * v| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  rw [annulus, bump_eq_one (by linarith), bump_eq_one h2, sub_self]

/-- The rescaled tail profile `g(v) = χ(v) v^{-k}`. -/
noncomputable def tail (k : ℕ) (v : ℝ) : ℝ := annulus v * (v⁻¹) ^ k

lemma contDiff_annulus : ContDiff ℝ ∞ annulus :=
  bump.contDiff.sub (bump.contDiff.comp (contDiff_const.mul contDiff_id))

lemma contDiff_tail (k : ℕ) : ContDiff ℝ ∞ (tail k) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hU : {u : ℝ | |u| < 1 / 2} ∈ nhds (0 : ℝ) := by
      have := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      simpa [Metric.ball, Real.dist_eq] using this
    filter_upwards [hU] with u hu
    rw [tail, annulus_eq_zero (le_of_lt hu), zero_mul]
  · exact contDiff_annulus.contDiffAt.mul ((contDiffAt_inv ℝ hv).pow k)

lemma hasCompactSupport_tail (k : ℕ) : HasCompactSupport (tail k) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun v hv => ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hv
  have h2 : 2 ≤ |2 * v| := by rw [abs_mul, abs_two]; linarith
  rw [tail, annulus, bump_eq_zero hv.le, bump_eq_zero h2, sub_self, zero_mul]

/-- Telescoping of the dyadic partition: `b(u) + ∑_{j<J} χ(u/2^{j+1}) = b(u/2^J)`. -/
lemma bump_add_sum_annulus (u : ℝ) (J : ℕ) :
    bump u + ∑ j ∈ Finset.range J, annulus (u / 2 ^ (j + 1)) = bump (u / 2 ^ J) := by
  have h : ∀ j : ℕ, annulus (u / 2 ^ (j + 1)) = bump (u / 2 ^ (j + 1)) - bump (u / 2 ^ j) := by
    intro j
    rw [annulus, pow_succ]
    congr 2
    field_simp
  simp_rw [h]
  rw [Finset.sum_range_sub (fun j => bump (u / 2 ^ j)), pow_zero, div_one]
  ring

/-- On the support of `χ(u/2^{j+1})`, `ψ(u) = u^{-k} = 2^{-(j+1)k} (u/2^{j+1})^{-k}`. -/
lemma mul_annulus_eq (k : ℕ) (ψ : ℝ → ℝ) (hψ1 : ∀ u : ℝ, 1 ≤ |u| → ψ u = u ^ (-(k : ℤ))) (u : ℝ) (j : ℕ) :
    ψ u * annulus (u / 2 ^ (j + 1)) = ((2 : ℝ) ^ (j + 1))⁻¹ ^ k * tail k (u / 2 ^ (j + 1)) := by
  have hc : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  by_cases h : |u / 2 ^ (j + 1)| ≤ 1 / 2
  · rw [tail, annulus_eq_zero h]
    ring
  · push Not at h
    have hu : 1 ≤ |u| := by
      rw [abs_div, abs_of_pos hc, lt_div_iff₀ hc, pow_succ] at h
      have := one_le_pow₀ (M₀ := ℝ) (n := j) one_le_two
      linarith
    have hpow : (u⁻¹) ^ k = ((2 : ℝ) ^ (j + 1))⁻¹ ^ k * ((u / 2 ^ (j + 1))⁻¹) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hψ1 u hu, tail, zpow_neg, zpow_natCast, ← inv_pow, hpow]
    ring

/-- The dyadic decomposition of `ψ` on `[-2^J, 2^J]`. -/
lemma eq_mul_bump_add_sum (k : ℕ) (ψ : ℝ → ℝ) (hψ1 : ∀ u : ℝ, 1 ≤ |u| → ψ u = u ^ (-(k : ℤ))) {u : ℝ} {J : ℕ}
    (hu : |u| ≤ 2 ^ J) :
    ψ u = ψ u * bump u + ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (j + 1))⁻¹ ^ k * tail k (u / 2 ^ (j + 1)) := by
  have hJ : |u / 2 ^ J| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ J), div_le_one (by positivity)]
    exact hu
  have h := bump_add_sum_annulus u J
  rw [bump_eq_one hJ] at h
  calc ψ u = ψ u * (bump u + ∑ j ∈ Finset.range J, annulus (u / 2 ^ (j + 1))) := by rw [h, mul_one]
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        simp_rw [mul_annulus_eq k ψ hψ1 u]

/-- On a finite cube the coordinate differences divided by `a` lie in some `[-2^J, 2^J]`. -/
lemma exists_scale (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) :
    ∃ J : ℕ, ∀ x y : Λ, |(((x.1 i - y.1 i : ℤ) : ℝ) / a)| ≤ 2 ^ J := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (∑ p : Λ × Λ, |(((p.1.1 i - p.2.1 i : ℤ) : ℝ) / a)|) one_lt_two
  refine ⟨J, fun x y => le_trans ?_ hJ.le⟩
  exact Finset.single_le_sum (f := fun p : Λ × Λ => |(((p.1.1 i - p.2.1 i : ℤ) : ℝ) / a)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (x, y))

/-- The multiplier as a finite dyadic sum of compactly supported multipliers. -/
lemma entryMultiplier_eq_sum (k : ℕ) (ψ : ℝ → ℝ) (hψ1 : ∀ u : ℝ, 1 ≤ |u| → ψ u = u ^ (-(k : ℤ)))
    (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) {J : ℕ}
    (hJ : ∀ x y : Λ, |(((x.1 i - y.1 i : ℤ) : ℝ) / a)| ≤ 2 ^ J) :
    entryMultiplier ψ a i Y = entryMultiplier (fun u => ψ u * bump u) a i Y +
      ∑ j ∈ Finset.range J, ((((2 : ℝ) ^ (j + 1))⁻¹ ^ k : ℝ) : ℂ) • entryMultiplier (tail k) (2 ^ (j + 1) * a) i Y := by
  ext x y
  simp only [entryMultiplier, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  conv_lhs => rw [eq_mul_bump_add_sum k ψ hψ1 (hJ x y)]
  rw [Complex.ofReal_add, add_mul, Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_div, mul_comm a, Complex.ofReal_mul]
  ring

lemma inv_two_pow_pow_le {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : ((2 : ℝ) ^ (j + 1))⁻¹ ^ k ≤ (1 / 2) ^ j := by
  have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (j + 1))⁻¹ := by positivity
  have h1 : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  refine (pow_le_of_le_one h0 h1 (by omega)).trans ?_
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two j.le_succ)

/-- **The tail case** of `M9MultiplierClaim`: profiles agreeing with `u^{-k}`, `k ≥ 1`, for `|u| ≥ 1`.
-/
theorem tail_bound (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ u : ℝ, 1 ≤ |u| → ψ u = u ^ (-(k : ℤ))) :
    ∃ Cψ : ℝ, ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
      matOpNorm (entryMultiplier ψ a i Y) ≤ Cψ * matOpNorm Y := by
  have hb : ContDiff ℝ ∞ (fun u => ψ u * bump u) := hψ.mul bump.contDiff
  have hbc : HasCompactSupport (fun u => ψ u * bump u) := bump.hasCompactSupport.mul_left
  set I₀ := ∫ ξ, ‖𝓕 (fun t : ℝ => ((ψ t * bump t : ℝ) : ℂ)) ξ‖
  set Ig := ∫ ξ, ‖𝓕 (fun t : ℝ => (tail k t : ℂ)) ξ‖
  have hIg : 0 ≤ Ig := integral_nonneg fun _ => norm_nonneg _
  refine ⟨I₀ + 2 * Ig, fun Λ a i Y _ => ?_⟩
  obtain ⟨J, hJ⟩ := exists_scale Λ a i
  have h0 := compact_bound _ hb hbc Λ a i Y
  have hg : ∀ j : ℕ, ‖entryMultiplier (tail k) (2 ^ (j + 1) * a) i Y‖ ≤ Ig * ‖Y‖ := fun j => by
    have := compact_bound _ (contDiff_tail k) (hasCompactSupport_tail k) Λ (2 ^ (j + 1) * a) i Y
    rwa [one_mul, matOpNorm_eq_l2, matOpNorm_eq_l2] at this
  rw [one_mul, matOpNorm_eq_l2, matOpNorm_eq_l2] at h0
  have hKY : 0 ≤ Ig * ‖Y‖ := mul_nonneg hIg (norm_nonneg _)
  have hs : ‖∑ j ∈ Finset.range J, ((((2 : ℝ) ^ (j + 1))⁻¹ ^ k : ℝ) : ℂ) •
      entryMultiplier (tail k) (2 ^ (j + 1) * a) i Y‖ ≤ 2 * (Ig * ‖Y‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, ‖((((2 : ℝ) ^ (j + 1))⁻¹ ^ k : ℝ) : ℂ) •
          entryMultiplier (tail k) (2 ^ (j + 1) * a) i Y‖
        ≤ ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j * (Ig * ‖Y‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (inv_two_pow_pow_le hk j) (hg j) (norm_nonneg _) (by positivity)
      _ ≤ 2 * (Ig * ‖Y‖) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_geometric_two_le J) hKY
  rw [matOpNorm_eq_l2, matOpNorm_eq_l2, entryMultiplier_eq_sum k ψ hψ1 Λ a i Y hJ]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ I₀ * ‖Y‖ + 2 * (Ig * ‖Y‖) := add_le_add h0 hs
    _ = (I₀ + 2 * Ig) * ‖Y‖ := by ring

end QD.M9MultiplierClaim
