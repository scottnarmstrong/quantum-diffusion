module

public import QD.Defs.Model.Lattice

/-!
# Library: the Euclidean norm of sites is at most the `ℓ¹` norm

§1, §1.2: `|x| ≤ |x|₁`; so for `x` in the `ℓ¹` ball of radius `l` about `x₀`,
`|x/r - x₀/r| ≤ l/r` and `|x| ≤ |x₀| + l`.
-/

@[expose] public section

namespace QD.Lib.SiteNorm

lemma toE_sub (x y : Site) : Site.toE x - Site.toE y = Site.toE (x - y) := by
  ext i
  simp [Site.toE]

/-- `|x| ≤ |x|₁`. -/
theorem norm_toE_le_norm1 (x : Site) : ‖Site.toE x‖ ≤ (Site.norm1 x : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖(Site.toE x) i‖ ^ 2 ≤ (Site.norm1 x : ℝ) ^ 2 := by
    simp only [Site.toE, Site.norm1, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    push_cast
    nlinarith [abs_nonneg (x 0 : ℝ), abs_nonneg (x 1 : ℝ), abs_nonneg (x 2 : ℝ), sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ),
      sq_abs (x 2 : ℝ), mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ)),
      mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 2 : ℝ)), mul_nonneg (abs_nonneg (x 1 : ℝ)) (abs_nonneg (x 2 : ℝ))]
  have h0 : (0 : ℝ) ≤ Site.norm1 x := by
    unfold Site.norm1
    exact_mod_cast Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  calc √(∑ i, ‖(Site.toE x) i‖ ^ 2) ≤ √((Site.norm1 x : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Site.norm1 x := Real.sqrt_sq h0

/-- `|x - y| ≤ |x - y|₁`. -/
theorem dist_toE_le (x y : Site) : ‖Site.toE x - Site.toE y‖ ≤ (Site.norm1 (x - y) : ℝ) := by
  rw [toE_sub]
  exact norm_toE_le_norm1 _

/-- `|x| ≤ |x₀| + |x - x₀|₁`. -/
theorem norm_le_add_norm1 (x x₀ : Site) : Site.norm x ≤ Site.norm x₀ + (Site.norm1 (x - x₀) : ℝ) := by
  unfold Site.norm
  calc ‖Site.toE x‖ = ‖Site.toE x₀ + (Site.toE x - Site.toE x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Site.toE x₀‖ + ‖Site.toE x - Site.toE x₀‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (dist_toE_le x x₀) _

end QD.Lib.SiteNorm
