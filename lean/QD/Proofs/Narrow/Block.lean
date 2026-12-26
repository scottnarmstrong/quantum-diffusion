module

public import QD.Lib.DiagonalResolvent
public import QD.Lib.OpNormBilin
public import QD.Lib.DistanceMultiplier
public import QD.Defs.M11.Response
public import QD.Lib.SiteBlockForms

/-!
# Proposition 21.4: blocks as forms of vectors at two sites

The block `T_{xy}` tested by `v, w ∈ ℂ^M` is `⟪v_x, T w_y⟫`, with `v_x` the vector `v` at the
site `x`; the operator norm of a block is the supremum over unit `v, w`. The multiplier by `f(x/r)` has norm at most one when
`|f| ≤ 1`, and is the identity for `f ≡ 1`.
-/

@[expose] public section

open QD.Lib.DiagonalResolvent
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Narrow

open QD.Lib.SiteBlockForms (form_siteBlock_two norm_vecAt norm_sampleScaled_le)

variable {M : ℕ}

lemma norm_multiplier_apply_le {f : R3 → ℝ} (hf : ∀ y, |f y| ≤ 1) (r : ℝ) (v : Hil M) :
    ‖siteMultiplier M (fun z => ((sampleScaled r f z : ℝ) : ℂ)) v‖ ≤ ‖v‖ :=
  QD.Lib.DistanceMultiplier.norm_siteMultiplier_le (norm_sampleScaled_le hf r) v

/-- The multiplier by `f ≡ 1` is the identity. -/
lemma multiplier_one (r : ℝ) :
    siteMultiplier M (fun z => ((sampleScaled r (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) = ContinuousLinearMap.id ℂ (Hil M) := by
  have hb : ∀ y : R3, |(fun _ => (1 : ℝ)) y| ≤ 1 := fun _ => by simp
  ext v a
  rw [QD.Lib.DistanceMultiplier.siteMultiplier_apply (norm_sampleScaled_le hb r)]
  simp [sampleScaled]

/-- The operator norm of `T_{xy} - k Z` from the forms at unit vectors. -/
lemma matOpNorm_block_sub_le (T : Hil M →L[ℂ] Hil M) (x y : Site) (k : ℂ) (Z : Matrix (Fin M) (Fin M) ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ v w : Hil M, ‖v‖ = 1 → ‖w‖ = 1 → ∀ a b : Fin M → ℂ, v = vecAt x a → w = vecAt y b →
      ‖⟪v, T w⟫_ℂ - k * (star a ⬝ᵥ (Z *ᵥ b))‖ ≤ B) :
    matOpNorm (siteBlock M T x y - k • Z) ≤ B := by
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin _ hB fun u u' hu hu' => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, form_siteBlock_two]
  exact h _ _ ((norm_vecAt x u).trans hu) ((norm_vecAt y u').trans hu') _ _ rfl rfl

end QD.Narrow
