module

public import QD.Defs.Model.Conductance
public import QD.Defs.M1.Matrices

/-!
# Library: the walk matrix of a translated conductance field, and the Hilbert–Schmidt norm of an adjoint

* `walk_translate`: `S^{τ_y c}_{uv} = S^{c}_{u+y, v+y}` (§1.2, `(τ_z c)_xy := c_{x+z,y+z}`;
  used by the proof of Lemma 20.4, "translating the conditional Gaussian law in (H) translates its variance profile").
* `hsNorm_conjTranspose`: `‖Zᴴ‖_HS = ‖Z‖_HS`.

General forms of lemmas of proofs, for the proofs that need them.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.WalkTranslate

/-- The walk matrix of the translated field is the translate of the walk matrix. -/
lemma walk_translate (y : Site) (c : Cond) (u v : Site) : walk (translate y c) u v = walk c (u + y) (v + y) := by
  have hdeg : (translate y c).degree u = c.degree (u + y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [translate, sub_add_eq_add_sub]
  have hbond : (translate y c).bond u v = c.bond (u + y) (v + y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [translate, add_right_comm _ y (coordVec j), add_left_inj]
  unfold walk
  simp only [add_left_inj, hdeg, hbond]

/-- The Hilbert–Schmidt norm of the adjoint matrix. -/
lemma hsNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

end QD.Lib.WalkTranslate
