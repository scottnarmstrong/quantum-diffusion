module

public import QD.Lib.M11CorrectorFields.StatOps
public import QD.Lib.M11CorrectorFields.L2Proj
public import QD.Lib.M11CorrectorFields.Radius

/-!
# Library: `𝒫`, the centred `Φ_R(𝓛)` and the local fields in `FieldL2` (Lemma 16.8, proof of Lemma 16.9)

`𝒫` (`opP`: `gradProj` on the edge part, the identity on the site component), `Φ_R(𝓛)(F - 𝔼F)` (`opPhiC`), the classes `Loc r` of
the square integrable fields of input radius `r`, and the form (`projBound`) in which Lemma 16.8 is used: for
`z ∈ Loc r`, `‖Φ_R(𝓛)(z - 𝔼z)‖ + ‖(𝒫 - 𝒫_R)z‖ ≤ C min{1, (r/R)^{3/2}} ‖z‖` (`projBound_of`, from the pointwise statement).
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)}

/-! ### `𝒫` -/

/-- `𝒫` on `FieldL2 P`. -/
noncomputable def opP (P : Measure (Input M)) : FieldL2 P →L[ℝ] FieldL2 P :=
  blockOp (gradProj P)

lemma norm_opP_le (v : FieldL2 P) : ‖opP P v‖ ≤ ‖v‖ :=
  norm_blockOp_le (fun u => Submodule.norm_starProjection_apply_le _ u) v

/-- The edge part of a field with square integrable components. -/
lemma memLp_edge {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    MemLp (fun ω => WithLp.toLp 2 fun i : Fin 3 => F ω (some i)) 2 P := by
  have e : (fun ω => WithLp.toLp 2 fun i : Fin 3 => F ω (some i)) =
      ∑ i : Fin 3, fun ω => ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)) (F ω (some i)) := by
    funext ω
    rw [Finset.sum_apply]
    ext j
    simp [Pi.single_apply]
  rw [e]
  exact memLp_finsetSum' _ fun i _ =>
    (hF (some i)).continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)))

lemma edge_toH {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    edge (toH F hF) = (memLp_edge hF).toLp _ := by
  refine ext_coord fun i => ?_
  rw [coord_edge, comp_toH]
  refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
  filter_upwards [coeFn_coord i ((memLp_edge hF).toLp _), (memLp_edge hF).coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-! ### `Φ_R(𝓛)` and the centring -/

variable (hsh : ∀ z, MeasurePreserving (inputShift z) P P)

/-- `Φ_R(𝓛)F`, componentwise. -/
noncomputable def phiF (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) : Input M → Option (Fin 3) → ℝ :=
  fun ω c => phiROp inputShift R (fun ω' => F ω' c) ω

/-- `F - 𝔼F`, componentwise. -/
noncomputable def cenF (P : Measure (Input M)) (F : Input M → Option (Fin 3) → ℝ) : Input M → Option (Fin 3) → ℝ :=
  fun ω c => F ω c - ∫ ω', F ω' c ∂P

/-- `Φ_R(𝓛)(F - 𝔼F)`, componentwise. -/
noncomputable def phiC (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) : Input M → Option (Fin 3) → ℝ :=
  phiF R (cenF P F)

lemma phiF_eq (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) (ω : Input M) (c : Option (Fin 3)) :
    phiF R F ω c = actI M (kPhi R) (fun ω' => F ω' c) ω := by
  rw [phiF, phiROp_eq]

include hsh in
lemma l2_phiF (R : ℕ) {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (phiF R F) := fun c => by
  have e : (fun ω => phiF R F ω c) = actI M (kPhi R) (fun ω' => F ω' c) := funext fun ω => phiF_eq R F ω c
  rw [e]
  exact memLp_act _ _ hsh _ (hF c)

include hsh in
lemma stNorm_phiF_le {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
    {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : stNorm P (phiF R F) ≤ stNorm P F := by
  have h := stNorm_le_of_sum hF (l2_phiF hsh R hF) zero_le_one (G := phiF R F) ?_
  · rwa [one_mul] at h
  rw [one_pow, one_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [phiF_eq]
  refine integral_sq_act_le _ _ hsh (fun t ht0 ht => ?_) (hF c)
  have := phi_mem hR hpoly ht0 ht
  rw [abs_le]
  constructor <;> linarith

lemma phiF_add (R : ℕ) (F G : Input M → Option (Fin 3) → ℝ) : phiF R (F + G) = phiF R F + phiF R G := by
  funext ω c
  simp only [phiF_eq, Pi.add_apply]
  rw [← Pi.add_apply (actI M (kPhi R) _), ← map_add]
  rfl

lemma phiF_smul (R : ℕ) (t : ℝ) (F : Input M → Option (Fin 3) → ℝ) : phiF R (t • F) = t • phiF R F := by
  funext ω c
  simp only [phiF_eq, Pi.smul_apply]
  have e : (fun ω' => t • F ω' c) = t • fun ω' => F ω' c := rfl
  rw [e, map_smul]
  rfl

include hsh in
lemma phiF_congr (R : ℕ) {F G : Input M → Option (Fin 3) → ℝ} (h : F =ᵐ[P] G) : phiF R F =ᵐ[P] phiF R G := by
  have hc : ∀ c, (fun ω' => F ω' c) =ᵐ[P] fun ω' => G ω' c := fun c => by
    filter_upwards [h] with ω hω
    rw [hω]
  have hall : ∀ᵐ ω ∂P, ∀ c, actI M (kPhi R) (fun ω' => F ω' c) ω = actI M (kPhi R) (fun ω' => G ω' c) ω :=
    ae_all_iff.2 fun c => actI_congr hsh _ (hc c)
  filter_upwards [hall] with ω hω
  funext c
  rw [phiF_eq, phiF_eq, hω c]

/-- `Φ_R(𝓛)` on `FieldL2 P`. -/
noncomputable def opPhi {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    FieldL2 P →L[ℝ] FieldL2 P :=
  liftOp (phiF R) (fun _ h => l2_phiF hsh R h) (fun _ _ h => phiF_congr hsh R h)
    (fun F G _ _ => Filter.EventuallyEq.of_eq (phiF_add R F G))
    (fun t F _ => Filter.EventuallyEq.of_eq (phiF_smul R t F)) 1
    (fun _ h => by rw [one_mul]; exact stNorm_phiF_le hsh hR hpoly h)

lemma opPhi_toH {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
    {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) : opPhi hsh hR hpoly (toH F h) = toH (phiF R F) (l2_phiF hsh R h) :=
  liftOp_toH _ _ _ _ _ _ h

lemma norm_opPhi_le {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
    (v : FieldL2 P) : ‖opPhi hsh hR hpoly v‖ ≤ ‖v‖ := by
  have h := opPhi_toH hsh hR hpoly (l2_rep v)
  rw [toH_rep] at h
  rw [h, norm_toH, ← stNorm_rep v]
  exact stNorm_phiF_le hsh hR hpoly (l2_rep v)

variable [IsProbabilityMeasure P]

lemma l2_cenF {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (cenF P F) := fun c =>
  (hF c).sub (memLp_const _)

lemma integral_sq_sub_mean_le {f : Input M → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m := ∫ ω', f ω' ∂P
  have hi := hf.integrable (by norm_num)
  have e : (fun ω => (f ω - m) ^ 2) = fun ω => f ω ^ 2 - 2 * m * f ω + m ^ 2 := funext fun ω => by ring
  have i1 : Integrable (fun ω => f ω ^ 2 - 2 * m * f ω) P := hf.integrable_sq.sub (hi.const_mul _)
  rw [e, integral_add i1 (integrable_const _), integral_sub hf.integrable_sq (hi.const_mul _), integral_const_mul,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg m]

lemma stNorm_cenF_le {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : stNorm P (cenF P F) ≤ stNorm P F := by
  have h := stNorm_le_of_sum hF (l2_cenF hF) zero_le_one (G := cenF P F) ?_
  · rwa [one_mul] at h
  rw [one_pow, one_mul]
  exact Finset.sum_le_sum fun c _ => integral_sq_sub_mean_le (hF c)

lemma cenF_add {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) :
    cenF P (F + G) = cenF P F + cenF P G := by
  funext ω c
  simp only [cenF, Pi.add_apply]
  rw [integral_add ((hF c).integrable (by norm_num)) ((hG c).integrable (by norm_num))]
  ring

omit [IsProbabilityMeasure P] in
lemma cenF_smul (t : ℝ) (F : Input M → Option (Fin 3) → ℝ) : cenF P (t • F) = t • cenF P F := by
  funext ω c
  simp only [cenF, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

omit [IsProbabilityMeasure P] in
lemma cenF_congr {F G : Input M → Option (Fin 3) → ℝ} (h : F =ᵐ[P] G) : cenF P F =ᵐ[P] cenF P G := by
  have hi : ∀ c, ∫ ω'', F ω'' c ∂P = ∫ ω'', G ω'' c ∂P := fun c =>
    integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])
  filter_upwards [h] with ω hω
  funext c
  simp only [cenF, hω, hi c]

/-- The centring `F ↦ F - 𝔼F` on `FieldL2 P`. -/
noncomputable def opCen (P : Measure (Input M)) [IsProbabilityMeasure P] : FieldL2 P →L[ℝ] FieldL2 P :=
  liftOp (cenF P) (fun _ h => l2_cenF h) (fun _ _ h => cenF_congr h)
    (fun _ _ hF hG => Filter.EventuallyEq.of_eq (cenF_add hF hG))
    (fun t F _ => Filter.EventuallyEq.of_eq (cenF_smul t F)) 1
    (fun _ h => by rw [one_mul]; exact stNorm_cenF_le h)

lemma opCen_toH {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) : opCen P (toH F h) = toH (cenF P F) (l2_cenF h) :=
  liftOp_toH _ _ _ _ _ _ h

lemma norm_opCen_le (v : FieldL2 P) : ‖opCen P v‖ ≤ ‖v‖ := by
  have h := opCen_toH (l2_rep v)
  rw [toH_rep] at h
  rw [h, norm_toH, ← stNorm_rep v]
  exact stNorm_cenF_le (l2_rep v)

/-- `Φ_R(𝓛)(F - 𝔼F)` on `FieldL2 P`. -/
noncomputable def opPhiC {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) :
    FieldL2 P →L[ℝ] FieldL2 P :=
  opPhi hsh hR hpoly ∘L opCen P

include hsh in
lemma l2_phiC (R : ℕ) {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : L2Field P (phiC (P := P) R F) :=
  l2_phiF hsh R (l2_cenF hF)

lemma opPhiC_toH {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
    {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) :
    opPhiC hsh hR hpoly (toH F h) = toH (phiC (P := P) R F) (l2_phiC hsh R h) := by
  rw [opPhiC, ContinuousLinearMap.comp_apply, opCen_toH, opPhi_toH]
  rfl

lemma norm_opPhiC_le {R : ℕ} (hR : 2 ≤ R) (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t)
    (v : FieldL2 P) : ‖opPhiC hsh hR hpoly v‖ ≤ ‖v‖ :=
  (norm_opPhi_le hsh hR hpoly _).trans (norm_opCen_le v)

/-! ### Local fields -/

/-- The classes of the square integrable fields of input radius `r`. -/
def Loc (P : Measure (Input M)) (r : ℝ) : Set (FieldL2 P) :=
  {v | ∃ (F : Input M → Option (Fin 3) → ℝ) (h : L2Field P F), HasInputRadius r F ∧ toH F h = v}

omit [IsProbabilityMeasure P] in
lemma toH_mem_loc {r : ℝ} {F : Input M → Option (Fin 3) → ℝ} (h : L2Field P F) (hr : HasInputRadius r F) :
    toH F h ∈ Loc P r :=
  ⟨F, h, hr, rfl⟩

omit [IsProbabilityMeasure P] in
lemma zero_mem_loc (r : ℝ) : (0 : FieldL2 P) ∈ Loc P r := by
  have h : L2Field P (0 : Input M → Option (Fin 3) → ℝ) := fun c => MemLp.zero
  refine ⟨0, h, hasInputRadius_const 0, ?_⟩
  have h1 := toH_smul 0 h
  rw [zero_smul ℝ (toH 0 h)] at h1
  exact (toH_congr h _ (Filter.EventuallyEq.of_eq (zero_smul ℝ _).symm)).trans h1

omit [IsProbabilityMeasure P] in
lemma loc_mono {r r' : ℝ} (h : r ≤ r') : Loc P r ⊆ Loc P r' := by
  rintro v ⟨F, hF, hr, rfl⟩
  exact ⟨F, hF, rad_mono hr h, rfl⟩

omit [IsProbabilityMeasure P] in
lemma loc_sub {r : ℝ} {a b : FieldL2 P} (ha : a ∈ Loc P r) (hb : b ∈ Loc P r) : a - b ∈ Loc P r := by
  obtain ⟨F, hF, hr, rfl⟩ := ha
  obtain ⟨G, hG, hr', rfl⟩ := hb
  exact ⟨F - G, hF.sub hG, rad_sub hr hr', toH_sub hF hG⟩

end QD.Lib.M11CorrectorFields
