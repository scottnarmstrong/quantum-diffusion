module

public import QD.Lib.M11CorrectorFields.StatCorr

/-!
# Library: (16.27) for the corrector fields (proof of Lemma 16.9)

With `p̃ = p̃_{k+1}` and the residual `Y_i = (Φ_R(𝓛)y + (𝒫_Ry)_e, (B_Jp̃)_s)` (`corrRes_eq`), the exact field `p` with
`(B_Jp)_s = 0`, `(B_Jp)_e ⟂` gradients and mean `a`: `Y_i = Φ_R(𝓛)(B_Jp - a)_e - ((𝒫 - 𝒫_R)B_Jp)_e + O(‖p̃ - p‖)`, where
`(𝒫 - 𝒫_R)a = 0` and `Φ_R(𝓛)` of the centred constant vanishes. Hence (`norm_corr_le`)
`‖p̃ - p‖_st + ‖Y_i‖_st ≤ 20((n + 1)C_pR_minW_n/R + q^n q/(1 - q))`, `n = k + 1`.
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField QD.Lib.HomogStat
open scoped InnerProductSpace

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)}

/-- The edge part of a field with site component `0`. -/
def edgeOnlyF (F : Input M → Option (Fin 3) → ℝ) : Input M → Option (Fin 3) → ℝ := fun ω c =>
  match c with
  | some j => F ω (some j)
  | none => 0

lemma l2_edgeOnlyF {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (edgeOnlyF F) := by
  rintro (_ | j)
  · exact MemLp.zero
  · exact hF (some j)

/-- `edgeIn ∘ edge`. -/
noncomputable def edgeOnly : FieldL2 P →L[ℝ] FieldL2 P := edgeIn ∘L edge

lemma toH_edgeOnlyF {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    toH (edgeOnlyF F) (l2_edgeOnlyF hF) = edgeOnly (toH F hF) := by
  refine ext_comp fun c => ?_
  rw [edgeOnly, ContinuousLinearMap.comp_apply, comp_edgeIn]
  rcases c with _ | j
  · rw [comp_toH]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans (Lp.coeFn_zero ℝ 2 P).symm)
  · change comp (some j) _ = coord j (edge (toH F hF))
    rw [coord_edge, comp_toH, comp_toH]
    rfl

lemma norm_edgeOnly_le (v : FieldL2 P) : ‖edgeOnly v‖ ≤ ‖v‖ := by
  have h1 : ‖edgeOnly v‖ ^ 2 = ‖edge v‖ ^ 2 := by
    rw [norm_sq_eq_sum_comp, Fintype.sum_option, norm_sq_eq_sum]
    simp only [edgeOnly, ContinuousLinearMap.comp_apply, comp_edgeIn, norm_zero]
    ring
  have h2 := norm_sq_split v
  have h3 : ‖edgeOnly v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖comp none v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

variable {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {cstar Rmin Cp : ℝ} (S : L2Setting P sol E J N cstar Rmin Cp)

/-- `B_JF - (a, 0)`. -/
noncomputable def zF (sol : UpperSolMap M) (E J : ℝ) (a : Fin 3 → ℝ) (F : Input M → Option (Fin 3) → ℝ) :
    Input M → Option (Fin 3) → ℝ :=
  statApply sol E J F - constField a 0

namespace L2Setting

include S in
lemma l2_zF (a : Fin 3 → ℝ) (F : Input M → Option (Fin 3) → ℝ) (hF : L2Field P F) :
    L2Field P (zF sol E J a F) := by
  have := S.prob
  exact (S.form.memLp F hF).sub (l2_constField _ _)

include S in
lemma l2_unitField' (ξ : Fin 3 → ℝ) (t : ℝ) : L2Field P (constField (M := M) ξ t) := by
  have := S.prob
  exact l2_constField _ _

variable {R : ℕ} (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ)

/-- **The residual**: `Y_i = (Φ_R(𝓛)(B_Jp̃ - a)_e, 0) + 𝒫_R(B_Jp̃ - (a, 0))`. -/
lemma corrRes_eq (h0R : (phiRPoly R).eval 0 = 1) :
    corrRes sol E J (al cstar) R a i k = edgeOnlyF (phiF R (zF sol E J a (corrPt sol E J (al cstar) R i k))) +
      projR inputShift R (zF sol E J a (corrPt sol E J (al cstar) R i k)) := by
  funext ω c
  rcases c with _ | j
  · change statApply sol E J (corrPt sol E J (al cstar) R i k) ω none - 0 = 0 + (statApply sol E J _ ω none - 0)
    ring
  · rw [Pi.add_apply, corrRes_some (h0R := h0R)]
    rfl

end L2Setting

lemma comp_toH_eq_zero {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) {c : Option (Fin 3)}
    (h : (fun ω => F ω c) =ᵐ[P] 0) : comp c (toH F hF) = 0 := by
  rw [comp_toH]
  exact Lp.ext (((hF c).coeFn_toLp).trans (h.trans (Lp.coeFn_zero ℝ 2 P).symm))

lemma toH_eq_zero {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (h : ∀ c, (fun ω => F ω c) =ᵐ[P] 0) :
    toH F hF = 0 :=
  ext_comp fun c => by rw [comp_toH_eq_zero hF (h c), map_zero]

namespace L2Setting

include S in
lemma opCen_const (ξ : Fin 3 → ℝ) (t : ℝ) :
    @opCen M P S.prob (toH (constField ξ t) (S.l2_unitField' ξ t)) = 0 := by
  have := S.prob
  rw [opCen_toH]
  refine toH_eq_zero _ fun c => Filter.Eventually.of_forall fun ω => ?_
  have e : (fun ω' : Input M => constField ξ t ω' c) = fun _ => constField (M := M) ξ t ω c := rfl
  change constField ξ t ω c - ∫ ω', constField ξ t ω' c ∂P = 0
  rw [e, integral_const, probReal_univ, one_smul, sub_self]


lemma actI_dB_const (j : Fin 3) (t : ℝ) : actI M (dB j) (fun _ => t) = 0 := by
  funext ω
  rw [actHom_dB]
  simp

lemma PR_const {R : ℕ} (ξ : Fin 3 → ℝ) : S.PR R (toH (constField ξ 0) (S.l2_unitField' ξ 0)) = 0 := by
  by_cases hR : 2 ≤ R
  · rw [S.PR_eq hR, opPR_toH]
    refine toH_eq_zero _ fun c => Filter.Eventually.of_forall fun ω => ?_
    rcases c with _ | j
    · rfl
    · change projR inputShift R (constField ξ 0) ω (some j) = 0
      rw [projR_some']
      have e : ∀ l, (fun y => constField (M := M) ξ 0 y (some l)) = fun _ => ξ l := fun l => rfl
      simp only [e, actI_dB_const, Finset.sum_const_zero, map_zero]
      rfl
  · simp only [PR, hR, ↓reduceDIte, zero_apply]

lemma opP_const (ξ : Fin 3 → ℝ) : opP P (toH (constField ξ 0) (S.l2_unitField' ξ 0)) = 0 := by
  have := S.prob
  refine ext_comp fun c => ?_
  rw [map_zero]
  rcases c with _ | j
  · rw [opP, comp_blockOp_none]
    exact comp_toH_eq_zero _ (Filter.Eventually.of_forall fun ω => rfl)
  · rw [opP, comp_blockOp_some, gradProj_const S.shift (c := ξ) fun l => ?_, map_zero]
    rw [coord_edge]
    exact coeFn_comp_toH _ (some l)


lemma norm_unitField_le (i : Fin 3) : ‖toH (unitField i) (S.l2_unitField i)‖ ≤ 1 := by
  have := S.prob
  rw [norm_toH, stNorm_eq_sqrt (S.l2_unitField i), Real.sqrt_le_one]
  have e : ∀ c, ∫ ω, unitField (M := M) i ω c ^ 2 ∂P = unitField (M := M) i (Classical.arbitrary _) c ^ 2 := fun c => by
    have e : (fun ω : Input M => unitField i ω c ^ 2) = fun _ => unitField (M := M) i (Classical.arbitrary _) c ^ 2 := rfl
    rw [e, integral_const, probReal_univ, one_smul]
  simp only [e, Fintype.sum_option]
  change (0 : ℝ) ^ 2 + ∑ j : Fin 3, (Pi.single i 1 : Fin 3 → ℝ) j ^ 2 ≤ 1
  simp [Pi.single_apply]

lemma unitField_mem_loc (i : Fin 3) (r : ℝ) : toH (unitField i) (S.l2_unitField i) ∈ Loc P r :=
  toH_mem_loc _ (rad_constField _ _ r)

variable {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} {w : Lp ℝ 2 P}

include S in
lemma l2_corrPt (R : ℕ) (i : Fin 3) (k : ℕ) : L2Field P (corrPt sol E J (al cstar) R i k) :=
  S.l2_iterF R (S.l2_unitField i) (k + 1)

/-- **(16.27)** for `p̃ = p̃_{k+1}` and `Y_i`: with `n = k + 1`, `X = C_pR_min(1 + 2K)^n/R` and
`T = q^n q/(1 - q)`, `‖p̃ - p‖_st + ‖Y_i‖_st ≤ 20((n + 1)X + T)`. -/
theorem norm_corr_le {R : ℕ} (hR : 2 ≤ R) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) (hu : u ∈ stGradClosure P)
    (hnone : (fun ω => statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) ω none) =ᵐ[P] 0)
    (hperp : ∀ f : Input M → ℝ, MemLp f 2 P →
      ∫ ω, ∑ i' : Fin 3, statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
        (w : Input M → ℝ)) ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0)
    (hmean : ∀ j, a j = ∫ ω, statApply sol E J (edgeScalarOf (Pi.single i 1)
      (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ)) ω (some j) ∂P) :
    ‖toH (corrPt sol E J (al cstar) R i k) (S.l2_corrPt R i k) -
        toH (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ))
          (S.l2_edgeScalarOf _)‖ +
      ‖edgeOnly (@opPhi M P S.shift R hR (S.phi R hR).1
          (toH (zF sol E J a (corrPt sol E J (al cstar) R i k)) (S.l2_zF a _ (S.l2_corrPt R i k)))) +
        S.PR R (toH (zF sol E J a (corrPt sol E J (al cstar) R i k)) (S.l2_zF a _ (S.l2_corrPt R i k)))‖
      ≤ 20 * ((((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * growth Cp ^ (k + 1))) +
        q cstar ^ (k + 1) * (q cstar / (1 - q cstar))) := by
  have := S.prob
  set pF := edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ) with hpF
  set e := toH (unitField i) (S.l2_unitField i) with he_def
  set p := toH pF (S.l2_edgeScalarOf _) with hp_def
  set pt := toH (corrPt sol E J (al cstar) R i k) (S.l2_corrPt R i k) with hpt_def
  set aH := toH (constField a 0) (S.l2_unitField' a 0) with haH
  set Z := toH (zF sol E J a (corrPt sol E J (al cstar) R i k)) (S.l2_zF a _ (S.l2_corrPt R i k))
    with hZ_def
  set Zs := toH (zF sol E J a pF) (S.l2_zF a _ (S.l2_edgeScalarOf _)) with hZs_def
  have hZ : Z = opB S.form pt - aH := by
    simp only [hpt_def, haH]
    rw [opB_toH, ← toH_sub]
    rfl
  have hZs : Zs = opB S.form p - aH := by
    rw [hZs_def, hp_def, haH, opB_toH, ← toH_sub]
    rfl
  have hfix : p = e + opP P (S.K p) := S.fixed_of_flux i hu hnone hperp
  have hpt : pt = affIter e (fun x => S.PR R (S.K x)) (k + 1) := S.toH_iterF hR (S.l2_unitField i) (k + 1)
  -- the means of `B_Jp - (a, 0)` vanish
  have hint : ∀ c, ∫ ω, zF sol E J a pF ω c ∂P = 0 := by
    have hB := S.form.memLp pF (S.l2_edgeScalarOf _)
    rintro (_ | j)
    · have e0 : (fun ω => zF sol E J a pF ω none) = fun ω => statApply sol E J pF ω none := by
        funext ω
        change statApply sol E J pF ω none - 0 = _
        ring
      rw [e0]
      exact integral_eq_zero_of_ae hnone
    · have e0 : (fun ω => zF sol E J a pF ω (some j)) = fun ω => statApply sol E J pF ω (some j) - a j := rfl
      rw [e0, integral_sub ((hB (some j)).integrable (by norm_num)) (integrable_const _), integral_const,
        probReal_univ, one_smul, ← hmean j, sub_self]
  have hcen : opCen P Zs = Zs := by
    rw [hZs_def, opCen_toH]
    refine toH_congr _ _ (Filter.EventuallyEq.of_eq ?_)
    funext ω c
    simp only [cenF, hint c, sub_zero]
  have hPZs : opP P Zs = 0 := by
    rw [hZs, map_sub, S.opP_const, sub_zero]
    refine ext_comp fun c => ?_
    rw [map_zero]
    rcases c with _ | j
    · rw [opP, comp_blockOp_none, opB_toH]
      exact comp_toH_eq_zero _ hnone
    · rw [opP, comp_blockOp_some, opB_toH, S.gradProj_edge_eq_zero _ hperp, map_zero]
  -- the residual
  set Δ := Z - Zs with hΔ
  have hΔn : ‖Δ‖ ≤ 2 * ‖pt - p‖ := by
    rw [hΔ, hZ, hZs, sub_sub_sub_cancel_right, ← map_sub]
    exact norm_opB_le S.form _
  have e1 : @opPhi M P S.shift R hR (S.phi R hR).1 Zs = S.PhiC hR (opB S.form p) := by
    change _ = @opPhi M P S.shift R hR (S.phi R hR).1 (opCen P (opB S.form p))
    rw [show opB S.form p = Zs + aH by rw [hZs]; abel, map_add, hcen, S.opCen_const, add_zero]
  have e2 : S.PR R Zs = -((opP P - S.PR R) (opB S.form p)) := by
    rw [show opB S.form p = Zs + aH by rw [hZs]; abel, map_add, sub_apply, sub_apply, hPZs, S.opP_const, S.PR_const]
    abel
  have hY : edgeOnly (@opPhi M P S.shift R hR (S.phi R hR).1 Z) + S.PR R Z =
      edgeOnly (S.PhiC hR (opB S.form p)) - (opP P - S.PR R) (opB S.form p) +
        (edgeOnly (@opPhi M P S.shift R hR (S.phi R hR).1 Δ) + S.PR R Δ) := by
    rw [show Z = Zs + Δ by rw [hΔ]; abel, map_add, map_add, map_add, e1, e2]
    abel
  rw [hY]
  -- the norms
  set n := k + 1 with hn
  have hD1 := S.norm_D_opB_fixed_le hR (S.PhiC hR) (fun r z hr hz => S.norm_PhiC_le hR r z hr hz)
    (fun z => (S.norm_PhiC_le' hR z).trans (by linarith [norm_nonneg z])) (S.unitField_mem_loc i Rmin) hfix n
  have hD2 := S.norm_D_opB_fixed_le hR (opP P - S.PR R) (fun r z hr hz => S.norm_D_le hR r z hr hz)
    (S.norm_D_le' R) (S.unitField_mem_loc i Rmin) hfix n
  have hE1 := S.norm_approx_sub_le hR (S.unitField_mem_loc i Rmin) n
  have hE2 := S.norm_fixed_sub_le hfix n
  have hE3 := S.norm_fixed_sub_e_le hfix (S.norm_unitField_le i)
  rw [← hpt] at hE1
  have hdist : ‖pt - p‖ ≤ ‖pt - affIter e (fun x => opP P (S.K x)) n‖ + ‖p - affIter e (fun x => opP P (S.K x)) n‖ := by
    have := norm_sub_le (pt - affIter e (fun x => opP P (S.K x)) n) (p - affIter e (fun x => opP P (S.K x)) n)
    rwa [sub_sub_sub_cancel_right] at this
  have hY1 : ‖edgeOnly (S.PhiC hR (opB S.form p)) - (opP P - S.PR R) (opB S.form p) +
      (edgeOnly (@opPhi M P S.shift R hR (S.phi R hR).1 Δ) + S.PR R Δ)‖ ≤
      ‖S.PhiC hR (opB S.form p)‖ + ‖(opP P - S.PR R) (opB S.form p)‖ + (‖Δ‖ + ‖Δ‖) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_edgeOnly_le _) le_rfl))
      ((norm_add_le _ _).trans (add_le_add ((norm_edgeOnly_le _).trans (norm_opPhi_le _ _ _ _)) (S.norm_PR_le R Δ))))
  -- the constants
  have hG : 0 ≤ growth Cp ^ n := pow_nonneg (zero_le_one.trans S.one_le_growth) n
  have hRm : 0 ≤ Rmin := by linarith [S.Rmin2]
  have hCR : 0 ≤ Cp / R := by have := S.Cp0; positivity
  have he1 := S.norm_unitField_le i
  have hX : Cp / R * (Rmin * ‖e‖ * growth Cp ^ n) ≤ Cp / R * (Rmin * growth Cp ^ n) := by
    refine mul_le_mul_of_nonneg_left ?_ hCR
    have := mul_le_mul_of_nonneg_left he1 hRm
    nlinarith
  have hq := pow_nonneg S.q_nonneg n
  have hT : q cstar ^ n * ‖p - e‖ ≤ q cstar ^ n * (q cstar / (1 - q cstar)) := mul_le_mul_of_nonneg_left hE3 hq
  set X := Cp / R * (Rmin * growth Cp ^ n) with hXdef
  set T := q cstar ^ n * (q cstar / (1 - q cstar)) with hTdef
  have hX0 : 0 ≤ X := by positivity
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hE1' : ‖pt - affIter e (fun x => opP P (S.K x)) n‖ ≤ 2 * (n * X) := by
    refine hE1.trans ?_
    have h4 : (n : ℝ) * (Cp / R * (2 * (Rmin * ‖e‖ * growth Cp ^ n))) = 2 * (n * (Cp / R * (Rmin * ‖e‖ * growth Cp ^ n))) := by
      ring
    rw [h4]
    have := mul_le_mul_of_nonneg_left hX hnn
    linarith
  have h41 : Cp / R * (4 * (Rmin * ‖e‖ * growth Cp ^ n)) = 4 * (Cp / R * (Rmin * ‖e‖ * growth Cp ^ n)) := by ring
  have hgoal : (20 : ℝ) * ((((k + 1 : ℕ) : ℝ) + 1) * X + T) = 20 * (n * X) + 20 * X + 20 * T := by
    rw [hn]
    push_cast
    ring
  have hnX : 0 ≤ (n : ℝ) * X := mul_nonneg hnn hX0
  have hT0 : 0 ≤ T := mul_nonneg hq (div_nonneg S.q_nonneg (by linarith [S.q_lt_one]))
  rw [hgoal]
  linarith

include S in
lemma l2_corrRes {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    L2Field P (corrRes sol E J (al cstar) R a i k) := by
  rw [corrRes_eq a i k h0R]
  exact (l2_edgeOnlyF (l2_phiF S.shift R (S.l2_zF a _ (S.l2_corrPt R i k)))).add
    (l2_projR S.shift R (S.l2_zF a _ (S.l2_corrPt R i k)))

lemma norm_toH_corrRes {R : ℕ} (hR : 2 ≤ R) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    stNorm P (corrRes sol E J (al cstar) R a i k) =
      ‖edgeOnly (@opPhi M P S.shift R hR (S.phi R hR).1
          (toH (zF sol E J a (corrPt sol E J (al cstar) R i k)) (S.l2_zF a _ (S.l2_corrPt R i k)))) +
        S.PR R (toH (zF sol E J a (corrPt sol E J (al cstar) R i k)) (S.l2_zF a _ (S.l2_corrPt R i k)))‖ := by
  have h0R := (S.phi R hR).2.2
  have hl := S.l2_corrRes h0R a i k
  rw [← norm_toH hl, opPhi_toH, ← toH_edgeOnlyF, S.PR_eq hR, opPR_toH, ← toH_add]
  congr 1
  exact toH_congr _ _ (Filter.EventuallyEq.of_eq (corrRes_eq a i k h0R))

include S in
/-- **(16.27)** in terms of the fields: `‖p̃ - p‖_st + ‖Y_i‖_st ≤ 20((n + 1)X + T)`. -/
theorem stNorm_corr_le {R : ℕ} (hR : 2 ≤ R) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) (hu : u ∈ stGradClosure P)
    (hnone : (fun ω => statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
      (w : Input M → ℝ)) ω none) =ᵐ[P] 0)
    (hperp : ∀ f : Input M → ℝ, MemLp f 2 P →
      ∫ ω, ∑ i' : Fin 3, statApply sol E J (edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
        (w : Input M → ℝ)) ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0)
    (hmean : ∀ j, a j = ∫ ω, statApply sol E J (edgeScalarOf (Pi.single i 1)
      (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ)) ω (some j) ∂P) :
    stNorm P (fun ω c => corrPt sol E J (al cstar) R i k ω c -
        edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ) ω c) +
      stNorm P (corrRes sol E J (al cstar) R a i k)
      ≤ 20 * ((((k + 1 : ℕ) : ℝ) + 1) * (Cp / R * (Rmin * growth Cp ^ (k + 1))) +
        q cstar ^ (k + 1) * (q cstar / (1 - q cstar))) := by
  have h := S.norm_corr_le hR a i k hu hnone hperp hmean
  have e : (fun ω c => corrPt sol E J (al cstar) R i k ω c -
      edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3)) (w : Input M → ℝ) ω c) =
      corrPt sol E J (al cstar) R i k - edgeScalarOf (Pi.single i 1) (u : Input M → EuclideanSpace ℝ (Fin 3))
        (w : Input M → ℝ) := rfl
  rw [e, S.norm_toH_corrRes hR a i k, ← norm_toH ((S.l2_corrPt R i k).sub (S.l2_edgeScalarOf _))]
  rw [toH_sub]
  exact h

end L2Setting
