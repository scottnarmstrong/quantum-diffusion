module

public import QD.Defs.Observables.Position
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The site projections `P_x` in coordinates

Moved from the proof `QD.Proofs.ExistHamLaw` (its copies stay), declarations unchanged:
`P_x v` has the amplitudes of `v` at the site `x`, `‖P_x v‖² = ∑_o |v(x,o)|²`, and `∑_x ‖P_x v‖² = ‖v‖²`.
-/

@[expose] public section

namespace QD.Lib.SiteProjectionNorm

variable {M : ℕ}

/-- `P_x v` has the amplitudes of `v` at the site `x`. -/
lemma siteProjection_eq_sum (x : Site) (v : Hil M) :
    siteProjection M x v = ∑ o : Fin M, lp.single 2 (x, o) (v (x, o)) := by
  classical
  have hs : ∀ (o : Fin M) (z : ℂ), lp.single (E := fun _ : Site × Fin M => ℂ) 2 (x, o) z = z • basisVec x o := by
    intro o z
    rw [basisVec, ← lp.single_smul, smul_eq_mul, mul_one]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · refine Submodule.sum_mem _ fun o _ => ?_
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  · have h : siteSubspace M x ≤ (ℂ ∙ (v - ∑ o : Fin M, lp.single 2 (x, o) (v (x, o))))ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨o, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [← inner_conj_symm, basisVec, lp.inner_single_left, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum,
        Finset.sum_apply, Finset.sum_eq_single o]
      · simp
      · intro o' _ ho'
        exact lp.single_apply_ne (E := fun _ : Site × Fin M => ℂ) 2 (x, o') _
          fun e => ho' (Prod.ext_iff.1 e).2.symm
      · exact fun h => absurd (Finset.mem_univ _) h
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h hw)

lemma sq_norm_siteProjection (x : Site) (v : Hil M) :
    ‖siteProjection M x v‖ ^ 2 = ∑ o : Fin M, ‖v (x, o)‖ ^ 2 := by
  classical
  have h := lp.norm_sum_single (E := fun _ : Site × Fin M => ℂ) (p := 2) (by norm_num) v
    (Finset.univ.map ⟨fun o : Fin M => (x, o), Prod.mk_right_injective x⟩)
  rw [Finset.sum_map, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk, ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [siteProjection_eq_sum]
  exact h

lemma hasSum_sq_norm_siteProjection (v : Hil M) :
    HasSum (fun x : Site => ‖siteProjection M x v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  refine h.prod_fiberwise fun x => ?_
  rw [sq_norm_siteProjection]
  exact hasSum_fintype _

end QD.Lib.SiteProjectionNorm
