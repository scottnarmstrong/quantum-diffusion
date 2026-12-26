module

public import QD.Lib.DiagonalResolvent
public import QD.Lib.DistanceMultiplier
public import QD.Defs.M11.Response

/-!
# Site blocks as forms of vectors at two sites

The block `T_{xy}` of an operator on `ℓ²(ℤ³; ℂ^M)` tested by `v, w ∈ ℂ^M` is `⟪v_x, T w_y⟫`, with `v_x = vecAt x v` the vector
`v` placed at the site `x`; `‖v_x‖ = ‖v‖`; a sampled real profile with `|f| ≤ 1` has entries of norm at most one.
-/

@[expose] public section

open QD.Lib.DiagonalResolvent
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Lib.SiteBlockForms

variable {M : ℕ}

/-- `v^* T_{xy} w = ⟪v_x, T w_y⟫`. -/
lemma form_siteBlock_two (T : Hil M →L[ℂ] Hil M) (x y : Site) (v w : Fin M → ℂ) :
    star v ⬝ᵥ (siteBlock M T x y *ᵥ w) = ⟪vecAt x v, T (vecAt y w)⟫_ℂ := by
  rw [inner_vecAt_left]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : (siteBlock M T x y *ᵥ w) o = ⟪basisVec x o, T (vecAt y w)⟫_ℂ := by
    change ∑ o', siteBlock M T x y o o' * w o' = _
    conv_rhs => rw [vecAt, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  rw [h]
  rfl

/-- The vector placed at one site has the norm of the vector. -/
lemma norm_vecAt (x : Site) (u : EuclideanSpace ℂ (Fin M)) : ‖vecAt x u.ofLp‖ = ‖u‖ := by
  have h := norm_sq_vecAt x u.ofLp
  rw [← EuclideanSpace.norm_sq_eq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The samples of a profile bounded by one are bounded by one. -/
lemma norm_sampleScaled_le {f : R3 → ℝ} (hf : ∀ y, |f y| ≤ 1) (r : ℝ) (z : Site) :
    ‖((sampleScaled r f z : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hf _

end QD.Lib.SiteBlockForms
