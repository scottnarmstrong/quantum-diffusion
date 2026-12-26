module

public import QD.Lib.M11CorrectorFields.Local
public import QD.Lib.M11CorrectorFields.Kernel

/-!
# Library: the operators on local fields (proof of Lemma 16.9)

`B_J` and `𝒦` map `Loc r` into `Loc 2r` once `r ≥ 2⌈J^{101}⌉` (`opB_loc`, `opK_loc`), `𝒫_R` maps `Loc r` into `Loc (r + 4R + 2)`
(`opPR_loc`), and the bound of Lemma 16.8, in its pointwise form `ProjBound`, gives
`‖Φ_R(𝓛)(z - 𝔼z)‖ + ‖(𝒫 - 𝒫_R)z‖ ≤ C min{1, (r/R)^{3/2}}‖z‖` on `Loc r` (`norm_proj_le`).
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField QD.Lib.HomogStat

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)} (hsh : ∀ z, MeasurePreserving (inputShift z) P P)

/-! ### `B_J` and `𝒦` -/

section B

variable {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c : ℝ} (hF : FormSetting P sol E J N c)

lemma opB_loc (hJ : 18 ≤ J) (hsol : SolLocal sol) {r : ℝ} (hr : 2 * (rowRange J : ℝ) ≤ r) {z : FieldL2 P}
    (hz : z ∈ Loc P r) : opB hF z ∈ Loc P (2 * r) := by
  obtain ⟨F, hF', hrad, rfl⟩ := hz
  rw [opB_toH]
  have h0 : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
  exact toH_mem_loc _ (rad_mono (hasInputRadius_statApply hJ hsol (by linarith) hrad) (by linarith))

lemma opK_loc (hJ : 18 ≤ J) (hsol : SolLocal sol) (α : ℝ) {r : ℝ} (hr : 2 * (rowRange J : ℝ) ≤ r) {z : FieldL2 P}
    (hz : z ∈ Loc P r) : opK hF α z ∈ Loc P (2 * r) := by
  obtain ⟨F, hF', hrad, rfl⟩ := hz
  rw [opK_toH]
  have h0 : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
  refine toH_mem_loc _ (rad_sub (rad_mono hrad (by linarith)) (rad_smul α ?_))
  exact rad_mono (hasInputRadius_statApply hJ hsol (by linarith) hrad) (by linarith)

end B

/-! ### `𝒫_R` -/

lemma opPR_loc {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) (hdeg : (phiRPoly R).natDegree ≤ 2 * R) {r : ℝ}
    {z : FieldL2 P} (hz : z ∈ Loc P r) : opPR hsh hR h0R hpoly z ∈ Loc P (r + 4 * R + 2) := by
  obtain ⟨F, hF', hrad, rfl⟩ := hz
  rw [opPR_toH]
  exact toH_mem_loc _ (hasInputRadius_projR hdeg hrad)

/-! ### The projection bound -/

/-- The field `(𝒫 - 𝒫_R)F`: edge part `𝒫F_e - (𝒫_RF)_e`, site component `0`. -/
noncomputable def diffField (R : ℕ) {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    Input M → Option (Fin 3) → ℝ := fun ω c =>
  match c with
  | some i => WithLp.ofLp (((gradProj P ((memLp_edge hF).toLp _) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
      Input M → EuclideanSpace ℝ (Fin 3)) ω) i - projR inputShift R F ω (some i)
  | none => 0

/-- The bound of Lemma 16.8 for the fields of input radius at least `R_min`. -/
def ProjBound (P : Measure (Input M)) (Rmin Cp : ℝ) : Prop :=
  ∀ r : ℝ, Rmin ≤ r → ∀ R : ℕ, 2 ≤ R → ∀ F : Input M → Option (Fin 3) → ℝ, HasInputRadius r F →
    ∀ hF : L2Field P F, stNorm P (phiC (P := P) R F) + stNorm P (diffField R hF) ≤
      Cp * min 1 ((r / R) ^ (3 / 2 : ℝ)) * stNorm P F

include hsh in
lemma l2_diffField (R : ℕ) {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (diffField R hF) := by
  rintro (_ | i)
  · exact MemLp.zero
  · exact (memLp_coord _ i).sub (l2_projR hsh R hF (some i))

lemma toH_diffField {R : ℕ} (hR : 2 ≤ R) (h0R : (phiRPoly R).eval 0 = 1)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {F : Input M → Option (Fin 3) → ℝ}
    (hF : L2Field P F) :
    toH (diffField R hF) (l2_diffField hsh R hF) = opP P (toH F hF) - opPR hsh hR h0R hpoly (toH F hF) := by
  refine ext_comp fun c => ?_
  rw [map_sub, opPR_toH]
  rcases c with _ | i
  · rw [opP, comp_blockOp_none, comp_toH, comp_toH, comp_toH]
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [Lp.coeFn_sub ((hF none).toLp fun ω => F ω none)
      ((l2_projR hsh R hF none).toLp fun ω => projR inputShift R F ω none),
      (hF none).coeFn_toLp, (l2_projR hsh R hF none).coeFn_toLp] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    change (0 : ℝ) = F ω none - F ω none
    ring
  · rw [opP, comp_blockOp_some, edge_toH, comp_toH, comp_toH]
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    filter_upwards [Lp.coeFn_sub (coord i (gradProj P ((memLp_edge hF).toLp _)))
      ((l2_projR hsh R hF (some i)).toLp fun ω => projR inputShift R F ω (some i)),
      coeFn_coord i (gradProj P ((memLp_edge hF).toLp _)), (l2_projR hsh R hF (some i)).coeFn_toLp] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl

variable [IsProbabilityMeasure P]

/-- **The projection bound on `Loc r`.** -/
lemma norm_proj_le {Rmin Cp : ℝ} (hP : ProjBound P Rmin Cp) {r : ℝ} (hr : Rmin ≤ r) {R : ℕ} (hR : 2 ≤ R)
    (h0R : (phiRPoly R).eval 0 = 1) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) {z : FieldL2 P}
    (hz : z ∈ Loc P r) :
    ‖opPhiC hsh hR hpoly z‖ + ‖opP P z - opPR hsh hR h0R hpoly z‖ ≤ Cp * min 1 ((r / R) ^ (3 / 2 : ℝ)) * ‖z‖ := by
  obtain ⟨F, hF, hrad, rfl⟩ := hz
  rw [opPhiC_toH, ← toH_diffField hsh hR h0R hpoly hF, norm_toH, norm_toH, norm_toH]
  exact hP r hr R hR F hrad hF

end QD.Lib.M11CorrectorFields
