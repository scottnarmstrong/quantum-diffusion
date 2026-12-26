module

public import QD.Lib.M11CorrectorFields.L2Cov
public import QD.Lib.InputShift
public import QD.Defs.M11.Coefficients

/-!
# Library: the difference `𝒫 - 𝒫_R` on edge fields is `𝒫 Φ_R(𝓛)` (§16.6, proof of Lemma 16.8)

"On edges it equals `(Id - Φ_R(𝓛))𝒫`, as is seen on gradients and their orthogonal complement by commuting the shifts":
on the
gradients `∂f` the identity is `Υ_R 𝓛 = 1 - Φ_R`; a field orthogonal to the gradients has `∂* v = 0`, because `∂*` is
the adjoint
of `∂` under a translation invariant law. `𝒫` commutes with the translations and kills constant edge fields.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {P : Measure (Input M)} (hsh : ∀ z, MeasurePreserving (inputShift z) P P)

/-- The representation of `ℝ[ℤ³]` on `L²(P; ℝ)`. -/
noncomputable def opR : AlgHom ℝ Grp (Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) :=
  AddMonoidAlgebra.lift ℝ (Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) Site
    (shiftRep (sh := inputShift) QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift hsh ℝ ℝ)

lemma opR_single (z : Site) (c : ℝ) : opR hsh (AddMonoidAlgebra.single z c) = c • shiftL hsh ℝ ℝ z := by
  rw [opR, AddMonoidAlgebra.lift_single]
  rfl

lemma opR_coeFn (a : Grp) {f : Input M → ℝ} {g : Lp ℝ 2 P} (hg : g =ᵐ[P] f) :
    opR hsh a g =ᵐ[P] actHom QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift a f := by
  have e : opR hsh a g = ∑ z ∈ a.coeff.support, a.coeff z • shiftL hsh ℝ ℝ z g := by
    rw [opR, AddMonoidAlgebra.lift_apply, Finsupp.sum, sum_apply]
    rfl
  have h : ∀ᵐ ω ∂P, ∀ z ∈ a.coeff.support,
      (a.coeff z • shiftL hsh ℝ ℝ z g : Lp ℝ 2 P) ω = a.coeff z * f (inputShift z ω) := by
    refine (ae_ball_iff a.coeff.support.countable_toSet).2 fun z _ => ?_
    filter_upwards [Lp.coeFn_smul (a.coeff z) (shiftL hsh ℝ ℝ z g), coeFn_shiftL hsh ℝ ℝ z g,
      (hsh z).quasiMeasurePreserving.ae_eq_comp hg] with ω h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
  rw [e]
  filter_upwards [Lp.coeFn_finsetSum a.coeff.support (fun z => a.coeff z • shiftL hsh ℝ ℝ z g), h] with ω h1 h2
  rw [h1, Finset.sum_apply, actHom_apply]
  exact Finset.sum_congr rfl h2

/-! ### Edge fields in `L²` -/

/-- The `i`-th component of an edge field. -/
noncomputable def coord (i : Fin 3) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp ℝ 2 P :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).compLpL 2 P

/-- The edge field with the single component `i`. -/
noncomputable def inj (i : Fin 3) : Lp ℝ 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 P

lemma coeFn_coord (i : Fin 3) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    coord i v =ᵐ[P] fun ω => WithLp.ofLp (v ω) i :=
  ContinuousLinearMap.coeFn_compLpL _ v

lemma coord_inj (i j : Fin 3) (g : Lp ℝ 2 P) : coord i (inj j g) = if i = j then g else 0 := by
  have h : coord i (inj j g) =ᵐ[P] fun ω => if i = j then g ω else 0 := by
    have h2 : inj j g =ᵐ[P] fun ω => g ω • EuclideanSpace.single j (1 : ℝ) := ContinuousLinearMap.coeFn_compLpL _ g
    filter_upwards [coeFn_coord i (inj j g), h2] with ω h1 h2
    rw [h1, h2]
    simp
  refine Lp.ext (h.trans ?_)
  split_ifs
  · exact Filter.EventuallyEq.rfl
  · exact (Lp.coeFn_zero ℝ 2 P).symm

lemma coord_sum_inj (i : Fin 3) (g : Fin 3 → Lp ℝ 2 P) : coord i (∑ j, inj j (g j)) = g i := by
  simp only [map_sum, coord_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma ext_coord {v w : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (h : ∀ i, coord i v = coord i w) : v = w := by
  refine Lp.ext ?_
  have h' : ∀ᵐ ω ∂P, ∀ i, WithLp.ofLp (v ω) i = WithLp.ofLp (w ω) i := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [coeFn_coord i v, coeFn_coord i w] with ω h1 h2
    rw [← h1, ← h2, h i]
  filter_upwards [h'] with ω hω
  exact PiLp.ext hω

lemma inner_eq_sum (v w : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : ⟪v, w⟫_ℝ = ∑ i, ⟪coord i v, coord i w⟫_ℝ := by
  have hi : ∀ i, Integrable (fun ω => ⟪coord i v ω, coord i w ω⟫_ℝ) P := fun i => L2.integrable_inner _ _
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae ?_
  have h : ∀ᵐ ω ∂P, ∀ i, coord i v ω = WithLp.ofLp (v ω) i ∧ coord i w ω = WithLp.ofLp (w ω) i :=
    ae_all_iff.2 fun i => (coeFn_coord i v).and (coeFn_coord i w)
  filter_upwards [h] with ω hω
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [(hω i).1, (hω i).2]

lemma norm_sq_eq_sum (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : ‖v‖ ^ 2 = ∑ i, ‖coord i v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum v v

/-- `a(𝓛)`-type operators on edge fields, acting componentwise. -/
noncomputable def opH (a : Grp) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  ∑ i, inj i ∘L opR hsh a ∘L coord i

lemma coord_opH (i : Fin 3) (a : Grp) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    coord i (opH hsh a v) = opR hsh a (coord i v) := by
  rw [opH, sum_apply]
  exact coord_sum_inj i fun j => opR hsh a (coord j v)

/-- The stationary gradient of `f`. -/
noncomputable def grad (f : Lp ℝ 2 P) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  ∑ i, inj i (opR hsh (dF i) f)

lemma coord_grad (i : Fin 3) (f : Lp ℝ 2 P) : coord i (grad hsh f) = opR hsh (dF i) f :=
  coord_sum_inj i fun j => opR hsh (dF j) f

lemma coeFn_grad (f : Lp ℝ 2 P) :
    grad hsh f =ᵐ[P] fun ω => WithLp.toLp 2 fun i => f (inputShift (coordVec i) ω) - f ω := by
  have h : ∀ᵐ ω ∂P, ∀ i, WithLp.ofLp (grad hsh f ω) i = f (inputShift (coordVec i) ω) - f ω := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := opR_coeFn hsh (dF i) (Filter.EventuallyEq.refl (ae P) f)
    rw [← coord_grad] at h1
    filter_upwards [h1, coeFn_coord i (grad hsh f)] with ω h1 h2
    rw [← h2, h1, actHom_dF]
  filter_upwards [h] with ω hω
  exact PiLp.ext hω

lemma grad_mem (f : Lp ℝ 2 P) : grad hsh f ∈ stGradients P :=
  ⟨f, Lp.memLp f, coeFn_grad hsh f⟩

lemma exists_grad {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (hu : u ∈ stGradients P) : ∃ f, u = grad hsh f := by
  obtain ⟨f, hf, h⟩ := hu
  refine ⟨hf.toLp f, Lp.ext (h.trans (Filter.EventuallyEq.symm ((coeFn_grad hsh _).trans ?_)))⟩
  have h2 : ∀ᵐ ω ∂P, ∀ i, hf.toLp f (inputShift (coordVec i) ω) = f (inputShift (coordVec i) ω) :=
    ae_all_iff.2 fun i => (hsh (coordVec i)).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  filter_upwards [h2, hf.coeFn_toLp] with ω h1 h3
  simp only [h1, h3]

lemma grad_mem_closure (f : Lp ℝ 2 P) : grad hsh f ∈ stGradClosure P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (grad_mem hsh f))

/-- Two continuous linear maps which agree on the gradients agree on their closure. -/
lemma eqOn_gradClosure
    {S T : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P}
    (h : ∀ f, S (grad hsh f) = T (grad hsh f)) {v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (hv : v ∈ stGradClosure P) :
    S v = T v := by
  have h' : Set.EqOn S T (stGradients P) := fun u hu => by
    obtain ⟨f, rfl⟩ := exists_grad hsh hu
    exact h f
  exact ContinuousLinearMap.eqOn_closure_span h' (by rwa [← Submodule.topologicalClosure_coe])

/-! ### Adjoints and commutation -/

lemma inner_opR_dF (j : Fin 3) (f g : Lp ℝ 2 P) : ⟪opR hsh (dF j) f, g⟫_ℝ = ⟪f, opR hsh (dB j) g⟫_ℝ := by
  rw [dF, dB, map_sub, map_sub, map_one, opR_single, opR_single, one_smul, one_smul, sub_apply, sub_apply,
      inner_sub_left,
    inner_sub_right, one_apply_eq_self, one_apply_eq_self,
    inner_shiftL hsh QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift]

lemma inner_opH_single (z : Site) (v w : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    ⟪opH hsh (AddMonoidAlgebra.single z 1) v, w⟫_ℝ = ⟪v, opH hsh (AddMonoidAlgebra.single (-z) 1) w⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_opH, coord_opH, opR_single, opR_single, one_smul, one_smul,
    inner_shiftL hsh QD.Lib.InputShift.inputShift_zero QD.Lib.InputShift.inputShift_inputShift]

lemma opH_grad (a : Grp) (f : Lp ℝ 2 P) : opH hsh a (grad hsh f) = grad hsh (opR hsh a f) := by
  refine ext_coord fun i => ?_
  rw [coord_opH, coord_grad, coord_grad, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

lemma opH_mem (a : Grp) {v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (hv : v ∈ stGradClosure P) :
    opH hsh a v ∈ stGradClosure P := by
  have h : Set.MapsTo (opH hsh a) (Submodule.span ℝ (stGradients P)) (Submodule.span ℝ (stGradients P)) := by
    intro u hu
    have hle : Submodule.span ℝ (stGradients P) ≤
        (Submodule.span ℝ (stGradients P)).comap (opH hsh a : _ →ₗ[ℝ] _) := by
      refine Submodule.span_le.2 fun u hu => ?_
      obtain ⟨f, rfl⟩ := exists_grad hsh hu
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, opH_grad]
      exact Submodule.subset_span (grad_mem hsh _)
    have h' := hle hu
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at h'
    exact h'
  exact map_mem_closure (opH hsh a).continuous hv h

/-- `𝒫` commutes with the translations, hence with `ℝ[ℤ³]`. -/
lemma gradProj_opH (a : Grp) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    gradProj P (opH hsh a v) = opH hsh a (gradProj P v) := by
  have hz : ∀ z : Site, gradProj P (opH hsh (AddMonoidAlgebra.single z 1) v) =
      opH hsh (AddMonoidAlgebra.single z 1) (gradProj P v) := by
    intro z
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (opH_mem hsh _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
    rw [← map_sub, inner_opH_single]
    exact Submodule.starProjection_inner_eq_zero _ _ (opH_mem hsh _ hw)
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h : opH hsh (0 : Grp) = 0 := by
      refine ContinuousLinearMap.ext fun u => ext_coord fun i => ?_
      rw [coord_opH, map_zero, zero_apply, zero_apply, map_zero]
    rw [h, zero_apply, zero_apply, map_zero]
  | add a b ha hb =>
    have h : opH hsh (a + b) = opH hsh a + opH hsh b := by
      refine ContinuousLinearMap.ext fun u => ext_coord fun i => ?_
      rw [coord_opH, map_add, add_apply, add_apply, map_add, coord_opH, coord_opH]
    rw [h, add_apply, add_apply, map_add, ha, hb]
  | single z c =>
    have h : opH hsh (AddMonoidAlgebra.single z c) = c • opH hsh (AddMonoidAlgebra.single z 1) := by
      refine ContinuousLinearMap.ext fun u => ext_coord fun i => ?_
      rw [smul_apply, map_smul, coord_opH, coord_opH, opR_single, opR_single, one_smul, smul_apply]
    rw [h, smul_apply, smul_apply, map_smul, hz]

/-! ### Constant edge fields -/

lemma opR_const (a : Grp) {g : Lp ℝ 2 P} {c : ℝ} (hg : g =ᵐ[P] fun _ => c) :
    opR hsh a g = (∑ z ∈ a.coeff.support, a.coeff z) • g := by
  refine Lp.ext ?_
  filter_upwards [opR_coeFn hsh a hg, Lp.coeFn_smul (∑ z ∈ a.coeff.support, a.coeff z) g, hg] with ω h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, actHom_apply, smul_eq_mul, Finset.sum_mul]

include hsh in
lemma gradProj_const {m : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} {c : Fin 3 → ℝ} (hm : ∀ i, coord i m =ᵐ[P] fun _ => c i) :
    gradProj P m = 0 := by
  have hz : ∀ f, ⟪grad hsh f, m⟫_ℝ = 0 := by
    intro f
    rw [inner_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : opR hsh (dB i) (coord i m) = 0 := by
      rw [dB, map_sub, map_one, sub_apply, one_apply_eq_self, opR_const hsh _ (hm i)]
      have h1 : ∑ z ∈ (AddMonoidAlgebra.single (-coordVec i) (1 : ℝ) : Grp).coeff.support,
          (AddMonoidAlgebra.single (-coordVec i) (1 : ℝ) : Grp).coeff z = 1 := by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
          Finsupp.single_eq_same]
      rw [h1, one_smul, sub_self]
    rw [coord_grad, inner_opR_dF, h, inner_zero_right]
  refine (Submodule.starProjection_apply_eq_zero_iff _).2 fun w hw => ?_
  have h : (innerSL ℝ m) w = (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] ℝ) w := by
    have h' : Set.EqOn (innerSL ℝ m) (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] ℝ) (stGradients P) := by
      intro u hu
      obtain ⟨f, rfl⟩ := exists_grad hsh hu
      rw [innerSL_apply_apply, real_inner_comm, hz, zero_apply]
    exact ContinuousLinearMap.eqOn_closure_span h' (by rwa [← Submodule.topologicalClosure_coe])
  rw [innerSL_apply_apply, zero_apply] at h
  rw [real_inner_comm]
  exact h

/-! ### The approximate projection -/

/-- `𝒫_R` on edge fields in `L²`: `∂ Υ_R(𝓛) ∂*`. -/
noncomputable def approx (R : ℕ) : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 P :=
  ∑ i, inj i ∘L opR hsh (dF i * kUps R) ∘L ∑ j, opR hsh (dB j) ∘L coord j

lemma coord_approx (i : Fin 3) (R : ℕ) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    coord i (approx hsh R v) = opR hsh (dF i * kUps R) (∑ j, opR hsh (dB j) (coord j v)) := by
  have h : approx hsh R v = ∑ i, inj i (opR hsh (dF i * kUps R) (∑ j, opR hsh (dB j) (coord j v))) := by
    simp only [approx, sum_apply, ContinuousLinearMap.comp_apply]
  rw [h]
  exact coord_sum_inj i fun k => opR hsh (dF k * kUps R) (∑ j, opR hsh (dB j) (coord j v))

/-- `𝒫_R ∂f = (1 - Φ_R(𝓛)) ∂f`. -/
lemma approx_grad {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1) (f : Lp ℝ 2 P) :
    approx hsh R (grad hsh f) = opH hsh (1 - kPhi R) (grad hsh f) := by
  refine ext_coord fun i => ?_
  have hlap : ∑ j, opR hsh (dB j) (coord j (grad hsh f)) = opR hsh lap f := by
    rw [lap, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coord_grad, map_mul, mul_apply_eq_comp]
  have e : dF i * kUps R * lap = (1 - kPhi R) * dF i := by
    rw [mul_assoc, kUps_mul_lap h0, mul_comm]
  rw [coord_approx, hlap, coord_opH, coord_grad, ← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp]

/-- `∂* v = 0` for `v` orthogonal to the gradients. -/
lemma sum_opR_dB_eq_zero {v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} (hv : v ∈ (stGradClosure P)ᗮ) :
    ∑ j, opR hsh (dB j) (coord j v) = 0 := by
  set w := ∑ j, opR hsh (dB j) (coord j v) with hw
  have h : ⟪w, w⟫_ℝ = ⟪grad hsh w, v⟫_ℝ := by
    rw [inner_eq_sum]
    conv_lhs => arg 2; rw [hw]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [coord_grad, inner_opR_dF]
  rw [(Submodule.mem_orthogonal _ _).1 hv _ (grad_mem_closure hsh w)] at h
  exact inner_self_eq_zero.1 h

/-- `𝒫 - 𝒫_R = 𝒫 Φ_R(𝓛)` on edge fields. -/
lemma gradProj_sub_approx {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) :
    gradProj P v - approx hsh R v = gradProj P (opH hsh (kPhi R) v) := by
  have hmem : gradProj P v ∈ stGradClosure P := Submodule.starProjection_apply_mem _ _
  have h1 : approx hsh R (v - gradProj P v) = 0 := by
    refine ext_coord fun i => ?_
    have hperp : v - gradProj P v ∈ (stGradClosure P)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    rw [coord_approx, sum_opR_dB_eq_zero hsh hperp, map_zero, map_zero]
  have h2 : approx hsh R (gradProj P v) = opH hsh (1 - kPhi R) (gradProj P v) :=
    eqOn_gradClosure hsh (approx_grad hsh h0) hmem
  have h3 : opH hsh (1 - kPhi R) (gradProj P v) = gradProj P v - opH hsh (kPhi R) (gradProj P v) := by
    refine ext_coord fun i => ?_
    rw [map_sub (coord i), coord_opH, coord_opH, map_sub, map_one, sub_apply, one_apply_eq_self]
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, h2, h3, sub_sub_cancel, gradProj_opH]

/-- `‖(𝒫 - 𝒫_R) v‖ ≤ ‖Φ_R(𝓛)(v - m)‖` for every constant edge field `m`. -/
lemma norm_gradProj_sub_approx_le {R : ℕ} (h0 : (phiRPoly R).eval 0 = 1) (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 P)
    {m : Lp (EuclideanSpace ℝ (Fin 3)) 2 P} {c : Fin 3 → ℝ} (hm : ∀ i, coord i m =ᵐ[P] fun _ => c i) :
    ‖gradProj P v - approx hsh R v‖ ≤ ‖opH hsh (kPhi R) (v - m)‖ := by
  have hk : opH hsh (kPhi R) m = m := by
    refine ext_coord fun i => ?_
    rw [coord_opH, opR_const hsh _ (hm i), sum_coeff_kPhi h0, one_smul]
  have h : gradProj P (opH hsh (kPhi R) v) = gradProj P (opH hsh (kPhi R) (v - m)) := by
    rw [map_sub (opH hsh (kPhi R)), hk, map_sub, gradProj_const hsh hm, sub_zero]
  rw [gradProj_sub_approx hsh h0, h]
  exact Submodule.norm_starProjection_apply_le _ _

end QD.Lib.M11CorrectorFields
