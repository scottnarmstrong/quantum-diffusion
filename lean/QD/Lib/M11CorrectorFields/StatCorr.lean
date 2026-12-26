module

public import QD.Lib.M11CorrectorFields.StatEst
public import QD.Lib.M11CorrectorFields.Construct

/-!
# Library: the stationary bounds of the corrector fields (proof of Lemma 16.9)

In the setting `L2Setting`: the class of the truncated iterate `p̃_k` is the iterate `e + 𝒫_R𝒦·` in `FieldL2` (`toH_iterF`); a
field `p = (e_i + u, w)` with `u` in the closure of the gradients, `(B_Jp)_s = 0` and `(B_Jp)_e ⟂` gradients is the fixed point
`p = e + 𝒫𝒦p` (`fixed_of_flux`).
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField QD.Lib.HomogStat
open scoped InnerProductSpace

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)}

lemma l2_constField [IsFiniteMeasure P] (ξ : Fin 3 → ℝ) (s : ℝ) : L2Field P (constField ξ s) := by
  rintro (_ | j) <;> exact memLp_const _

variable {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {cstar Rmin Cp : ℝ} (S : L2Setting P sol E J N cstar Rmin Cp)

namespace L2Setting

/-- `α = 4/(4 + c_*)`. -/
noncomputable def al (cstar : ℝ) : ℝ := 4 / (4 + cstar)

include S in
lemma l2_iterF (R : ℕ) {e : Input M → Option (Fin 3) → ℝ} (he : L2Field P e) (k : ℕ) :
    L2Field P (iterF sol E J (al cstar) R e k) := by
  induction k with
  | zero => exact he
  | succ k ih => exact he.add (l2_projR S.shift R (ih.sub ((S.form.memLp _ ih).smul _)))

/-- **The class of `p̃_k`** is the iterate `e + 𝒫_R𝒦·` from the class of `e`. -/
lemma toH_iterF {R : ℕ} (hR : 2 ≤ R) {e : Input M → Option (Fin 3) → ℝ} (he : L2Field P e) (k : ℕ) :
    toH (iterF sol E J (al cstar) R e k) (S.l2_iterF R he k) =
      affIter (toH e he) (fun x => S.PR R (S.K x)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [affIter_succ, ← ih, K, S.PR_eq hR, opK_toH, opPR_toH, ← toH_add]
    rfl

/-! ### The minimizer as a fixed point -/

variable {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} {w : Lp ℝ 2 P} (ξ : Fin 3 → ℝ)

include S in
lemma l2_edgeScalarOf : L2Field P (edgeScalarOf ξ (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ)) := by
  have := S.prob
  rintro (_ | j)
  · exact Lp.memLp w
  · change MemLp (fun ω => ξ j + WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) 2 P
    have h : MemLp ((fun _ => ξ j) + fun ω => WithLp.ofLp ((u : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) 2 P :=
      (memLp_const (ξ j)).add (memLp_coord u j)
    exact h

lemma gradProj_eq_zero_of_perp {v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P}
    (h : ∀ g ∈ stGradients P, ⟪g, v⟫_ℝ = 0) : gradProj P v = 0 := by
  have hv : v ∈ (stGradClosure P)ᗮ := by
    rw [stGradClosure, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul t a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [gradProj, Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hv]
  rfl

include S in
/-- The edge part of a field is orthogonal to the gradients when its pairing with every `∂f` vanishes. -/
lemma gradProj_edge_eq_zero {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F)
    (hperp : ∀ f : Input M → ℝ, MemLp f 2 P →
      ∫ ω, ∑ i' : Fin 3, F ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0) :
    gradProj P (edge (toH F hF)) = 0 := by
  refine gradProj_eq_zero_of_perp fun g ⟨f, hf, hg⟩ => ?_
  rw [inner_eq_sum]
  have hc : ∀ j, Integrable (fun ω => F ω (some j) * (f (inputShift (coordVec j) ω) - f ω)) P := fun j =>
    integrable_mul_two (hF (some j)) ((hf.comp_measurePreserving (S.shift _)).sub hf)
  have e : ∀ j, ⟪coord j g, coord j (edge (toH F hF))⟫_ℝ =
      ∫ ω, F ω (some j) * (f (inputShift (coordVec j) ω) - f ω) ∂P := fun j => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coord j g, hg, coeFn_comp_toH hF (some j)] with ω h1 h2 h3
    rw [coord_edge, h1, h2, h3, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  simp only [e]
  rw [← integral_finsetSum _ fun j _ => hc j]
  exact hperp f hf

variable {S} in
include S in
lemma l2_unitField (i : Fin 3) : L2Field P (unitField (M := M) i) := by
  have := S.prob
  exact l2_constField _ _

/-- The edge part of `(e_i + u, w)`. -/
lemma edge_toH_edgeScalarOf (i : Fin 3) :
    edge (toH (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ))
      (S.l2_edgeScalarOf _)) = edge (toH (unitField i) (S.l2_unitField i)) + u := by
  refine ext_coord fun j => ?_
  rw [map_add, coord_edge, coord_edge]
  refine Lp.ext ?_
  filter_upwards [coeFn_comp_toH (S.l2_edgeScalarOf (u := u) (w := w) (Pi.single i 1)) (some j),
    Lp.coeFn_add (comp (some j) (toH (unitField i) (S.l2_unitField i))) (coord j u),
    coeFn_comp_toH (S.l2_unitField i) (some j), coeFn_coord j u] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  rfl

/-- **The minimizer is the fixed point `p = e + 𝒫𝒦p`** (from (16.22) and `u ∈ ran 𝒫`). -/
lemma fixed_of_flux (i : Fin 3) (hu : u ∈ stGradClosure P)
    (hnone : (fun ω => statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) ω none) =ᵐ[P] 0)
    (hperp : ∀ f : Input M → ℝ, MemLp f 2 P →
      ∫ ω, ∑ i' : Fin 3, statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
        (w : Input M → ℝ)) ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0) :
    toH (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ))
      (S.l2_edgeScalarOf _) =
      toH (unitField i) (S.l2_unitField i) + opP P (S.K (toH (edgeScalarOf (Pi.single i 1)
        (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ)) (S.l2_edgeScalarOf _))) := by
  have := S.prob
  set pF := edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ) with hpF
  have hp : L2Field P pF := S.l2_edgeScalarOf _
  have hB : L2Field P (statApply sol E J pF) := S.form.memLp pF hp
  have hK : S.K (toH pF hp) = toH pF hp - al cstar • toH (statApply sol E J pF) hB := by
    rw [K, opK_toH, ← toH_smul, ← toH_sub]
    rfl
  have hm : gradProj P (edge (toH (unitField i) (S.l2_unitField i))) = 0 := by
    refine gradProj_const S.shift (c := Pi.single i 1) fun j => ?_
    rw [coord_edge]
    exact coeFn_comp_toH (S.l2_unitField i) (some j)
  have hBe : gradProj P (edge (toH (statApply sol E J pF) hB)) = 0 := S.gradProj_edge_eq_zero hB hperp
  have hPu : gradProj P u = u := Submodule.starProjection_eq_self_iff.2 hu
  refine ext_comp fun c => ?_
  rw [map_add, hK]
  rcases c with _ | j
  · rw [opP, comp_blockOp_none, map_sub, map_smul]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (comp none (toH (unitField i) (S.l2_unitField i)))
        (comp none (toH pF hp) - al cstar • comp none (toH (statApply sol E J pF) hB)),
      Lp.coeFn_sub (comp none (toH pF hp)) (al cstar • comp none (toH (statApply sol E J pF) hB)),
      Lp.coeFn_smul (al cstar) (comp none (toH (statApply sol E J pF) hB)),
      coeFn_comp_toH (S.l2_unitField i) none, coeFn_comp_toH hB none, hnone] with ω h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, Pi.zero_apply, smul_zero, sub_zero]
    change _ = (0 : ℝ) + _
    rw [zero_add]
  · rw [opP, comp_blockOp_some, map_sub, map_smul, map_sub, map_smul, hBe, smul_zero, sub_zero,
      S.edge_toH_edgeScalarOf i, map_add, hm, hPu, zero_add, ← coord_edge,
      S.edge_toH_edgeScalarOf i, map_add, coord_edge]

end L2Setting

end QD.Lib.M11CorrectorFields
