module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proposition 22.2: elementary estimates

Source: (Step 3): from `|Z_H - 𝒵| ≤ ε Z_H` and `|Z_H ∫f dπ_t - 𝒵 ∫f dρ_t| ≤ ε Z_H` follow `𝒵 > 0`,
`|Z_H/𝒵 - 1| ≤ 2ε` and `|∫f dπ_t - ∫f dρ_t| ≤ 2ε` (`|∫ f dρ_t| ≤ 1`); a bound on the first derivative is a Lipschitz bound.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Critical

lemma ratio_bound {Z Z' ε : ℝ} (hZ : 0 < Z) (hε : ε ≤ 1 / 2) (h : |Z - Z'| ≤ ε * Z) : 0 < Z' ∧ |Z / Z' - 1| ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := by
    have := abs_nonneg (Z - Z')
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hZ' : Z / 2 ≤ Z' := by nlinarith
  have hpos : 0 < Z' := by linarith
  refine ⟨hpos, ?_⟩
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith

lemma test_bound {Z Z' ε a b : ℝ} (hZ : 0 < Z) (h1 : |Z - Z'| ≤ ε * Z) (h : |Z * a - Z' * b| ≤ ε * Z) (hb : |b| ≤ 1) :
    |a - b| ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := by
    have := abs_nonneg (Z - Z')
    nlinarith
  have hkey : Z * (a - b) = (Z * a - Z' * b) + (Z' - Z) * b := by ring
  have hbd : |Z * (a - b)| ≤ 2 * ε * Z := by
    rw [hkey]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm Z' Z]
    have := mul_le_mul h1 hb (abs_nonneg _) (by positivity)
    linarith
  rw [abs_mul, abs_of_pos hZ] at hbd
  nlinarith

/-- A bound on the first derivative is a Lipschitz bound. -/
lemma abs_sub_le_of_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {L : ℝ} (hL : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ L) (x y : E) : |f x - f y| ≤ L * ‖x - y‖ := by
  have hd : ∀ z ∈ Set.univ, DifferentiableAt ℝ f z := fun z _ =>
    (hf.differentiable (by simp)).differentiableAt
  have hb : ∀ z ∈ Set.univ, ‖fderiv ℝ f z‖ ≤ L := fun z _ => by
    rw [← norm_iteratedFDeriv_one]
    exact hL z
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hb (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

end QD.Critical
