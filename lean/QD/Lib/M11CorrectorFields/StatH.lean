module

public import QD.Lib.M11CorrectorFields.L2Proj
public import QD.Lib.StatField

/-!
# Library: square integrable stationary fields as one Hilbert space (§16.1)

The classes of the square integrable fields with three edge components and a site component form
`L²(P; ℝ^{Option (Fin 3)})` (`FieldL2`), whose norm is `‖·‖_st` (`norm_toH`). A field `F` with square integrable components
gives the class `toH F`; the components (`comp`), the edge part (`edge`, in `L²(P; ℝ³)` where `𝒫` acts) and the operators acting
on the edge part and as the identity on the site component (`blockOp`), such as `𝒫` and `𝒫_R`, which are contractions when they
are contractions on the edge part.
-/

@[expose] public section

open MeasureTheory QD.Lib.StatField
open scoped InnerProductSpace

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)}

/-- The square integrable stationary fields with three edge components and a site component. -/
abbrev FieldL2 (P : Measure (Input M)) : Type :=
  Lp (EuclideanSpace ℝ (Option (Fin 3))) 2 P

/-- The component `c` of a field. -/
noncomputable def comp (c : Option (Fin 3)) : FieldL2 P →L[ℝ] Lp ℝ 2 P :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Option (Fin 3)) →L[ℝ] ℝ).compLpL 2 P

/-- The field with the single component `c`. -/
noncomputable def injc (c : Option (Fin 3)) : Lp ℝ 2 P →L[ℝ] FieldL2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single c (1 : ℝ))).compLpL 2 P

lemma coeFn_comp (c : Option (Fin 3)) (v : FieldL2 P) : comp c v =ᵐ[P] fun ω => WithLp.ofLp (v ω) c :=
  ContinuousLinearMap.coeFn_compLpL _ v

lemma comp_injc (c d : Option (Fin 3)) (g : Lp ℝ 2 P) : comp c (injc d g) = if c = d then g else 0 := by
  have h : comp c (injc d g) =ᵐ[P] fun ω => if c = d then g ω else 0 := by
    have h2 : injc d g =ᵐ[P] fun ω => g ω • EuclideanSpace.single d (1 : ℝ) := ContinuousLinearMap.coeFn_compLpL _ g
    filter_upwards [coeFn_comp c (injc d g), h2] with ω h1 h2
    rw [h1, h2]
    simp
  refine Lp.ext (h.trans ?_)
  split_ifs
  · exact Filter.EventuallyEq.rfl
  · exact (Lp.coeFn_zero ℝ 2 P).symm

lemma comp_sum_injc (c : Option (Fin 3)) (g : Option (Fin 3) → Lp ℝ 2 P) : comp c (∑ d, injc d (g d)) = g c := by
  simp only [map_sum, comp_injc, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma ext_comp {v w : FieldL2 P} (h : ∀ c, comp c v = comp c w) : v = w := by
  refine Lp.ext ?_
  have h' : ∀ᵐ ω ∂P, ∀ c, WithLp.ofLp (v ω) c = WithLp.ofLp (w ω) c := by
    refine ae_all_iff.2 fun c => ?_
    filter_upwards [coeFn_comp c v, coeFn_comp c w] with ω h1 h2
    rw [← h1, ← h2, h c]
  filter_upwards [h'] with ω hω
  exact PiLp.ext hω

lemma norm_sq_eq_sum_comp (v : FieldL2 P) : ‖v‖ ^ 2 = ∑ c, ‖comp c v‖ ^ 2 := by
  have hi : ∀ c, Integrable (fun ω => ⟪comp c v ω, comp c v ω⟫_ℝ) P := fun c => L2.integrable_inner _ _
  simp only [← real_inner_self_eq_norm_sq]
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ fun c _ => hi c]
  refine integral_congr_ae ?_
  have h : ∀ᵐ ω ∂P, ∀ c, comp c v ω = WithLp.ofLp (v ω) c := ae_all_iff.2 fun c => coeFn_comp c v
  filter_upwards [h] with ω hω
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [hω c]

lemma norm_sq_eq_integral' {u : Lp ℝ 2 P} {f : Input M → ℝ} (h : u =ᵐ[P] f) : ‖u‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [real_inner_self_eq_norm_sq, hω, Real.norm_eq_abs, sq_abs]

/-! ### The class of a field -/

/-- The class of a field with square integrable components. -/
noncomputable def toH (F : Input M → Option (Fin 3) → ℝ) (hF : L2Field P F) : FieldL2 P :=
  ∑ c, injc c ((hF c).toLp fun ω => F ω c)

variable {F G : Input M → Option (Fin 3) → ℝ}

lemma comp_toH (hF : L2Field P F) (c : Option (Fin 3)) : comp c (toH F hF) = (hF c).toLp fun ω => F ω c :=
  comp_sum_injc c _

lemma coeFn_comp_toH (hF : L2Field P F) (c : Option (Fin 3)) : comp c (toH F hF) =ᵐ[P] fun ω => F ω c := by
  rw [comp_toH]
  exact (hF c).coeFn_toLp

lemma toH_congr (hF : L2Field P F) (hG : L2Field P G) (h : F =ᵐ[P] G) : toH F hF = toH G hG :=
  ext_comp fun c => by
    rw [comp_toH, comp_toH]
    exact MemLp.toLp_congr _ _ (by filter_upwards [h] with ω hω; rw [hω])

lemma toH_add (hF : L2Field P F) (hG : L2Field P G) : toH (F + G) (hF.add hG) = toH F hF + toH G hG :=
  ext_comp fun c => by
    rw [map_add, comp_toH, comp_toH, comp_toH, ← MemLp.toLp_add]
    rfl

lemma toH_sub (hF : L2Field P F) (hG : L2Field P G) : toH (F - G) (hF.sub hG) = toH F hF - toH G hG :=
  ext_comp fun c => by
    rw [map_sub, comp_toH, comp_toH, comp_toH, ← MemLp.toLp_sub]
    rfl

lemma toH_smul (t : ℝ) (hF : L2Field P F) : toH (t • F) (hF.smul t) = t • toH F hF :=
  ext_comp fun c => by
    rw [map_smul, comp_toH, comp_toH, ← MemLp.toLp_const_smul]
    rfl

lemma stInner_self_eq_sum (hF : L2Field P F) : stInner P F F = ∑ c, ∫ ω, F ω c ^ 2 ∂P := by
  unfold stInner
  have e : (fun ω => ∑ k, F ω k * F ω k) = fun ω => ∑ k, F ω k ^ 2 := funext fun ω => by simp only [sq]
  rw [e, integral_finsetSum _ fun c _ => (hF c).integrable_sq]

/-- **`‖toH F‖ = ‖F‖_st`.** -/
lemma norm_toH (hF : L2Field P F) : ‖toH F hF‖ = stNorm P F := by
  have h : ‖toH F hF‖ ^ 2 = stInner P F F := by
    rw [norm_sq_eq_sum_comp, stInner_self_eq_sum hF]
    exact Finset.sum_congr rfl fun c _ => norm_sq_eq_integral' (coeFn_comp_toH hF c)
  rw [stNorm, ← h, Real.sqrt_sq (norm_nonneg _)]

/-- A representative of a class. -/
noncomputable def rep (v : FieldL2 P) : Input M → Option (Fin 3) → ℝ :=
  fun ω c => comp c v ω

lemma l2_rep (v : FieldL2 P) : L2Field P (rep v) :=
  fun c => Lp.memLp (comp c v)

lemma toH_rep (v : FieldL2 P) : toH (rep v) (l2_rep v) = v :=
  ext_comp fun c => by
    rw [comp_toH]
    exact Lp.toLp_coeFn _ _

lemma rep_toH (hF : L2Field P F) : rep (toH F hF) =ᵐ[P] F := by
  have h : ∀ᵐ ω ∂P, ∀ c, comp c (toH F hF) ω = F ω c := ae_all_iff.2 fun c => coeFn_comp_toH hF c
  filter_upwards [h] with ω hω
  funext c
  exact hω c

lemma rep_add (v w : FieldL2 P) : rep (v + w) =ᵐ[P] rep v + rep w := by
  have h : ∀ᵐ ω ∂P, ∀ c, comp c (v + w) ω = comp c v ω + comp c w ω := ae_all_iff.2 fun c => by
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [h] with ω hω
  funext c
  exact hω c

lemma rep_smul (t : ℝ) (v : FieldL2 P) : rep (t • v) =ᵐ[P] t • rep v := by
  have h : ∀ᵐ ω ∂P, ∀ c, comp c (t • v) ω = t * comp c v ω := ae_all_iff.2 fun c => by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [h] with ω hω
  funext c
  exact hω c

lemma stNorm_rep (v : FieldL2 P) : stNorm P (rep v) = ‖v‖ := by
  rw [← norm_toH (l2_rep v), toH_rep]

/-! ### Operators given on fields -/

/-- An operator on fields which maps square integrable fields to square integrable fields, is linear up to null sets, respects
null sets and is bounded by `k` in `‖·‖_st`, as an operator on `FieldL2`. -/
noncomputable def liftOp (T : (Input M → Option (Fin 3) → ℝ) → Input M → Option (Fin 3) → ℝ)
    (hT : ∀ F, L2Field P F → L2Field P (T F)) (hcongr : ∀ F G, F =ᵐ[P] G → T F =ᵐ[P] T G)
    (hadd : ∀ F G, L2Field P F → L2Field P G → T (F + G) =ᵐ[P] T F + T G)
    (hsmul : ∀ (t : ℝ) F, L2Field P F → T (t • F) =ᵐ[P] t • T F) (k : ℝ)
    (hk : ∀ F, L2Field P F → stNorm P (T F) ≤ k * stNorm P F) : FieldL2 P →L[ℝ] FieldL2 P :=
  LinearMap.mkContinuous
    { toFun := fun v => toH (T (rep v)) (hT _ (l2_rep v))
      map_add' := fun v w => by
        rw [← toH_add]
        exact toH_congr _ _ ((hcongr _ _ (rep_add v w)).trans (hadd _ _ (l2_rep v) (l2_rep w)))
      map_smul' := fun t v => by
        rw [RingHom.id_apply, ← toH_smul]
        exact toH_congr _ _ ((hcongr _ _ (rep_smul t v)).trans (hsmul t _ (l2_rep v))) }
    k fun v => by
      change ‖toH (T (rep v)) _‖ ≤ k * ‖v‖
      rw [norm_toH, ← stNorm_rep v]
      exact hk _ (l2_rep v)

lemma liftOp_toH {T : (Input M → Option (Fin 3) → ℝ) → Input M → Option (Fin 3) → ℝ}
    (hT : ∀ F, L2Field P F → L2Field P (T F)) (hcongr : ∀ F G, F =ᵐ[P] G → T F =ᵐ[P] T G)
    (hadd : ∀ F G, L2Field P F → L2Field P G → T (F + G) =ᵐ[P] T F + T G)
    (hsmul : ∀ (t : ℝ) F, L2Field P F → T (t • F) =ᵐ[P] t • T F) (k : ℝ)
    (hk : ∀ F, L2Field P F → stNorm P (T F) ≤ k * stNorm P F) (hF : L2Field P F) :
    liftOp T hT hcongr hadd hsmul k hk (toH F hF) = toH (T F) (hT F hF) :=
  toH_congr _ _ (hcongr _ _ (rep_toH hF))

/-! ### Edge parts and block operators -/

/-- The edge part of a field, in `L²(P; ℝ³)`. -/
noncomputable def edge : FieldL2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  ∑ i, inj i ∘L comp (some i)

/-- The field with the given edge part and site component zero. -/
noncomputable def edgeIn : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] FieldL2 P :=
  ∑ i, injc (some i) ∘L coord i

lemma coord_edge (i : Fin 3) (v : FieldL2 P) : coord i (edge v) = comp (some i) v := by
  rw [edge, sum_apply]
  exact coord_sum_inj i fun j => comp (some j) v

lemma comp_edgeIn (c : Option (Fin 3)) (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    comp c (edgeIn u) = match c with
      | some i => coord i u
      | none => 0 := by
  rw [edgeIn, sum_apply, map_sum]
  simp only [ContinuousLinearMap.comp_apply, comp_injc]
  rcases c with _ | i
  · simp
  · simp

/-- The operator acting by `U` on the edge part and as the identity on the site component. -/
noncomputable def blockOp (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    FieldL2 P →L[ℝ] FieldL2 P :=
  edgeIn ∘L U ∘L edge + injc none ∘L comp none

lemma comp_blockOp_some (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (i : Fin 3)
    (v : FieldL2 P) : comp (some i) (blockOp U v) = coord i (U (edge v)) := by
  simp [blockOp, comp_edgeIn, comp_injc]

lemma comp_blockOp_none (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P)
    (v : FieldL2 P) : comp none (blockOp U v) = comp none v := by
  simp [blockOp, comp_edgeIn, comp_injc]

lemma norm_sq_blockOp (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P) (v : FieldL2 P) :
    ‖blockOp U v‖ ^ 2 = ‖U (edge v)‖ ^ 2 + ‖comp none v‖ ^ 2 := by
  rw [norm_sq_eq_sum_comp, Fintype.sum_option, comp_blockOp_none, norm_sq_eq_sum (U (edge v))]
  simp only [comp_blockOp_some]
  ring

lemma norm_sq_split (v : FieldL2 P) : ‖v‖ ^ 2 = ‖edge v‖ ^ 2 + ‖comp none v‖ ^ 2 := by
  rw [norm_sq_eq_sum_comp, Fintype.sum_option, norm_sq_eq_sum (edge v)]
  simp only [coord_edge]
  ring

/-- **A block operator of a contraction is a contraction.** -/
lemma norm_blockOp_le {U : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P}
    (hU : ∀ u, ‖U u‖ ≤ ‖u‖) (v : FieldL2 P) : ‖blockOp U v‖ ≤ ‖v‖ := by
  have h1 := norm_sq_blockOp U v
  have h2 := norm_sq_split v
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hU (edge v)) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

end QD.Lib.M11CorrectorFields
