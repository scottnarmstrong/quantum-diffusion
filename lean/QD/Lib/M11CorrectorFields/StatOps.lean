module

public import QD.Lib.M11CorrectorFields.StatH
public import QD.Lib.M11CorrectorFields.Contract
public import QD.Lib.HomogStat

/-!
# Library: the operators of the series on square integrable stationary fields (proof of Proposition 16.1, §16.6)

On `FieldL2 P`: `B_J` (`opB`, norm at most `2`), `𝒦 = Id - 4B_J/(4 + c_*)` (`opK`, norm at most `q`), `𝒫_R` (`opPR`, a
contraction), `𝒫` (`opP`, `gradProj` on the edge part, a contraction), `Φ_R(𝓛)` after centering (`opPhiC`, a contraction), each
given on representatives by the pointwise operator of `QD.Defs` (`opB_toH`, …).
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField QD.Lib.HomogStat

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)}

lemma stNorm_eq_sqrt {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    stNorm P F = √(∑ c, ∫ ω, F ω c ^ 2 ∂P) := by
  rw [stNorm, stInner_self_eq_sum hF]

lemma stNorm_le_of_sum {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) {k : ℝ} (hk : 0 ≤ k)
    (h : ∑ c, ∫ ω, G ω c ^ 2 ∂P ≤ k ^ 2 * ∑ c, ∫ ω, F ω c ^ 2 ∂P) : stNorm P G ≤ k * stNorm P F := by
  rw [stNorm_eq_sqrt hF, stNorm_eq_sqrt hG, ← Real.sqrt_sq hk, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- The action of `ℝ[ℤ³]` by the translations of the inputs. -/
noncomputable abbrev actI (M : ℕ) : AlgHom ℝ Grp (Module.End ℝ (Input M → ℝ)) :=
  actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift

variable (hsh : ∀ z, MeasurePreserving (inputShift z) P P)

include hsh in
lemma actI_congr (a : Grp) {f g : Input M → ℝ} (h : f =ᵐ[P] g) : actI M a f =ᵐ[P] actI M a g := by
  have hall : ∀ᵐ ω ∂P, ∀ z, f (inputShift z ω) = g (inputShift z ω) :=
    ae_all_iff.2 fun z => (hsh z).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hall] with ω hω
  rw [actHom_apply, actHom_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [hω z]

/-! ### `B_J` and `𝒦` -/

section B

variable {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c : ℝ} (hF : FormSetting P sol E J N c)
include hF

lemma statApply_add_ae (F G : Input M → Option (Fin 3) → ℝ) :
    statApply sol E J (F + G) =ᵐ[P] statApply sol E J F + statApply sol E J G := by
  have h := statApply_lin hF F G 1
  simp only [one_smul] at h
  exact h

lemma statApply_smul_ae (t : ℝ) (F : Input M → Option (Fin 3) → ℝ) :
    statApply sol E J (t • F) =ᵐ[P] t • statApply sol E J F := by
  filter_upwards [hF.range] with ω hω
  funext a
  rw [statApply_smul sol E J hω]
  rfl

/-- `B_J` on `FieldL2 P`. -/
noncomputable def opB : FieldL2 P →L[ℝ] FieldL2 P :=
  liftOp (statApply sol E J) hF.memLp (fun _ _ h => statApply_congr hF.toRowSetting h)
    (fun F G _ _ => statApply_add_ae hF F G) (fun t F _ => statApply_smul_ae hF t F) 2
    (fun _ h => stNorm_statApply_le hF h)

lemma opB_toH {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) :
    opB hF (toH F h) = toH (statApply sol E J F) (hF.memLp F h) :=
  liftOp_toH _ _ _ _ _ _ h

lemma norm_opB_le (v : FieldL2 P) : ‖opB hF v‖ ≤ 2 * ‖v‖ := by
  have h := opB_toH hF (l2_rep v)
  rw [toH_rep] at h
  rw [h, norm_toH, ← stNorm_rep v]
  exact stNorm_statApply_le hF (l2_rep v)

/-- `𝒦 = Id - αB_J`. -/
noncomputable def opK (α : ℝ) : FieldL2 P →L[ℝ] FieldL2 P :=
  1 - α • opB hF

lemma opK_toH (α : ℝ) {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) :
    opK hF α (toH F h) = toH (F - α • statApply sol E J F) (h.sub ((hF.memLp F h).smul α)) := by
  rw [opK, sub_apply, one_apply_eq_self, smul_apply, opB_toH, ← toH_smul, ← toH_sub]

/-- **`‖𝒦v‖ ≤ q‖v‖`.** -/
lemma norm_opK_le {cstar : ℝ} (hc : c = cstar / 2) (hcs : 0 < cstar) (hc4 : cstar ≤ 4) (v : FieldL2 P) :
    ‖opK hF (4 / (4 + cstar)) v‖ ≤ (4 - cstar) / (4 + cstar) * ‖v‖ := by
  have h := opK_toH hF (4 / (4 + cstar)) (l2_rep v)
  rw [toH_rep] at h
  rw [h, norm_toH, ← stNorm_rep v]
  exact stNorm_contract_le hF hc hcs hc4 (l2_rep v)

end B

/-! ### `𝒫_R` -/

section PR

variable (R : ℕ)

lemma projR_some' (F : Input M → Option (Fin 3) → ℝ) (ω : Input M) (i : Fin 3) :
    projR inputShift R F ω (some i) = actI M (dF i * kUps R) (∑ j, actI M (dB j) fun y => F y (some j)) ω :=
  projR_some _ _ R F ω i

include hsh in
lemma l2_projR {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (projR inputShift R F) := by
  rintro (_ | i)
  · exact hF none
  · have e : (fun ω => projR inputShift R F ω (some i)) =
        actI M (dF i * kUps R) (∑ j, actI M (dB j) fun y => F y (some j)) := funext fun ω => projR_some' R F ω i
    rw [e]
    exact memLp_act _ _ hsh _ (memLp_finsetSum' _ fun j _ => memLp_act _ _ hsh _ (hF (some j)))

include hsh in
lemma projR_congr {F G : Input M → Option (Fin 3) → ℝ} (h : F =ᵐ[P] G) :
    projR inputShift R F =ᵐ[P] projR inputShift R G := by
  have hc : ∀ j, (fun y => F y (some j)) =ᵐ[P] fun y => G y (some j) := fun j => by
    filter_upwards [h] with ω hω
    rw [hω]
  have hs : (∑ j, actI M (dB j) fun y => F y (some j)) =ᵐ[P] ∑ j, actI M (dB j) fun y => G y (some j) := by
    have hall : ∀ᵐ ω ∂P, ∀ j, actI M (dB j) (fun y => F y (some j)) ω = actI M (dB j) (fun y => G y (some j)) ω :=
      ae_all_iff.2 fun j => actI_congr hsh _ (hc j)
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply, hω]
  have hall : ∀ᵐ ω ∂P, ∀ i, actI M (dF i * kUps R) (∑ j, actI M (dB j) fun y => F y (some j)) ω =
      actI M (dF i * kUps R) (∑ j, actI M (dB j) fun y => G y (some j)) ω :=
    ae_all_iff.2 fun i => actI_congr hsh _ hs
  filter_upwards [hall, h] with ω hω hω'
  funext a
  rcases a with _ | i
  · change F ω none = G ω none
    rw [hω']
  · rw [projR_some', projR_some', hω i]

lemma projR_add (F G : Input M → Option (Fin 3) → ℝ) :
    projR inputShift R (F + G) = projR inputShift R F + projR inputShift R G := by
  funext ω a
  rcases a with _ | i
  · rfl
  · change projR inputShift R (F + G) ω (some i) = projR inputShift R F ω (some i) + projR inputShift R G ω (some i)
    have e : (∑ j, actI M (dB j) fun y => (F + G) y (some j)) =
        (∑ j, actI M (dB j) fun y => F y (some j)) + ∑ j, actI M (dB j) fun y => G y (some j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_add]
      rfl
    rw [projR_some', projR_some', projR_some', e, map_add]
    rfl

lemma projR_smul (t : ℝ) (F : Input M → Option (Fin 3) → ℝ) :
    projR inputShift R (t • F) = t • projR inputShift R F := by
  funext ω a
  rcases a with _ | i
  · rfl
  · change projR inputShift R (t • F) ω (some i) = t * projR inputShift R F ω (some i)
    have e : (∑ j, actI M (dB j) fun y => (t • F) y (some j)) = t • ∑ j, actI M (dB j) fun y => F y (some j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul]
      rfl
    rw [projR_some', projR_some', e, map_smul]
    rfl

variable {R}

include hsh in
/-- **`‖𝒫_R F‖_st ≤ ‖F‖_st`.** -/
lemma stNorm_projR_le (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {F : Input M → Option (Fin 3) → ℝ}
    (hF : L2Field P F) : stNorm P (projR inputShift R F) ≤ stNorm P F := by
  have h := stNorm_le_of_sum hF (l2_projR hsh R hF) zero_le_one (G := projR inputShift R F) ?_
  · rwa [one_mul] at h
  rw [one_pow, one_mul, Fintype.sum_option, Fintype.sum_option]
  refine add_le_add le_rfl ?_
  simp only [projR_some']
  exact sum_integral_sq_projR_le _ _ hsh hR h0R hpoly (v := fun ω j => F ω (some j)) fun j => hF (some j)

/-- `𝒫_R` on `FieldL2 P`. -/
noncomputable def opPR (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) : FieldL2 P →L[ℝ] FieldL2 P :=
  liftOp (projR inputShift R) (fun _ h => l2_projR hsh R h) (fun _ _ h => projR_congr hsh R h)
    (fun F G _ _ => Filter.EventuallyEq.of_eq (projR_add R F G))
    (fun t F _ => Filter.EventuallyEq.of_eq (projR_smul R t F)) 1
    (fun _ h => by rw [one_mul]; exact stNorm_projR_le hsh hR h0R hpoly h)

lemma opPR_toH (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {F : Input M → Option (Fin 3) → ℝ}
    (h : L2Field P F) : opPR hsh hR h0R hpoly (toH F h) = toH (projR inputShift R F) (l2_projR hsh R h) :=
  liftOp_toH _ _ _ _ _ _ h

lemma norm_opPR_le (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) (v : FieldL2 P) :
    ‖opPR hsh hR h0R hpoly v‖ ≤ ‖v‖ := by
  have h := opPR_toH hsh hR h0R hpoly (l2_rep v)
  rw [toH_rep] at h
  rw [h, norm_toH, ← stNorm_rep v]
  exact stNorm_projR_le hsh hR h0R hpoly (l2_rep v)

end PR

end QD.Lib.M11CorrectorFields
