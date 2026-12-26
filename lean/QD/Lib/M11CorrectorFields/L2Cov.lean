module

public import QD.Lib.M11CorrectorFields.L2Group
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Library: the contraction bound for polynomials in `𝓛` on `L²` of a measure preserving action of `ℤ³` (§16.6)

For a measure preserving action of `ℤ³`:

the contraction bound ("The quotient has modulus at most one"): `𝓛` is a self-adjoint operator on `L²(ℂ)` with
spectrum in `[0, 12]`, so `‖p(𝓛)‖ ≤ 1` for a polynomial with `|p| ≤ 1` there.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace QD.Lib.M11CorrectorFields

/-- `‖p(A)‖ ≤ 1` for `0 ≤ A`, `‖A‖ ≤ 12` on a complex Hilbert space and a real polynomial with `|p| ≤ 1` on `[0, 12]`.
-/
lemma norm_aeval_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hpos : 0 ≤ A) (hA : ‖A‖ ≤ 12) {p : ℝ[X]} (hp : ∀ t, 0 ≤ t → t ≤ 12 → |p.eval t| ≤ 1) :
    ‖aeval A (p.map Complex.ofRealHom)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hpos
  change ‖aeval A (p.map (algebraMap ℝ ℂ))‖ ≤ 1
  rw [aeval_map_algebraMap, ← cfc_polynomial p A hsa]
  refine norm_cfc_le zero_le_one fun t ht => ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hpos ht
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ht12 : ‖t‖ ≤ 12 := by
    refine (spectrum.norm_le_norm_mul_of_mem ht).trans ?_
    have h := mul_le_mul hA h1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 12)
    rwa [mul_one] at h
  exact hp t ht0 ((Real.le_norm_self t).trans ht12)

variable {α : Type*} [MeasurableSpace α] {P : Measure α}

lemma norm_toLp_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : α → E} (hu : MemLp u 2 P) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

variable {sh : Site → α → α} (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x)
  (hsh : ∀ z, MeasurePreserving (sh z) P P)

include hsh in
lemma memLp_act (a : Grp) {f : α → ℝ} (hf : MemLp f 2 P) : MemLp (actHom h0 hadd a f) 2 P := by
  have e : actHom h0 hadd a f = fun x => ∑ z ∈ a.coeff.support, a.coeff z * f (sh z x) :=
    funext fun x => actHom_apply h0 hadd a f x
  rw [e]
  exact memLp_finsetSum _ fun z _ => (hf.comp_measurePreserving (hsh z)).const_mul _

/-! ### The translations as operators on `L²` -/

section Operators

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The translation by `z` on `L²(P; E)`. -/
noncomputable def shiftL (z : Site) : Lp E 2 P →L[𝕜] Lp E 2 P :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 (sh z) (hsh z)).toContinuousLinearMap

lemma coeFn_shiftL (z : Site) (g : Lp E 2 P) : shiftL hsh 𝕜 E z g =ᵐ[P] fun x => g (sh z x) :=
  Lp.coeFn_compMeasurePreserving g (hsh z)

include h0 in
lemma shiftL_zero : shiftL hsh 𝕜 E 0 = 1 := by
  refine ContinuousLinearMap.ext fun g => Lp.ext ?_
  filter_upwards [coeFn_shiftL hsh 𝕜 E 0 g] with x hx
  rw [hx, h0, one_apply_eq_self]

include hadd in
lemma shiftL_add (z z' : Site) : shiftL hsh 𝕜 E (z + z') = shiftL hsh 𝕜 E z * shiftL hsh 𝕜 E z' := by
  refine ContinuousLinearMap.ext fun g => Lp.ext ?_
  rw [mul_apply_eq_comp]
  filter_upwards [coeFn_shiftL hsh 𝕜 E (z + z') g, coeFn_shiftL hsh 𝕜 E z (shiftL hsh 𝕜 E z' g),
    (hsh z).quasiMeasurePreserving.ae_eq_comp (coeFn_shiftL hsh 𝕜 E z' g)] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, hadd, add_comm]

/-- The translations as a monoid homomorphism into the operators on `L²(P; E)`. -/
noncomputable def shiftRep : Multiplicative Site →* (Lp E 2 P →L[𝕜] Lp E 2 P) where
  toFun z := shiftL hsh 𝕜 E z.toAdd
  map_one' := shiftL_zero h0 hsh 𝕜 E
  map_mul' z z' := shiftL_add hadd hsh 𝕜 E z.toAdd z'.toAdd

end Operators

lemma inner_shiftL (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x) (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (z : Site) (u v : Lp E 2 P) :
    ⟪shiftL hsh 𝕜 E z u, v⟫_𝕜 = ⟪u, shiftL hsh 𝕜 E (-z) v⟫_𝕜 := by
  have h : shiftL hsh 𝕜 E z (shiftL hsh 𝕜 E (-z) v) = v := by
    rw [← mul_apply_eq_comp, ← shiftL_add hadd, add_neg_cancel, shiftL_zero h0, one_apply_eq_self]
  conv_lhs => rw [← h]
  let U : Lp E 2 P →ₗᵢ[𝕜] Lp E 2 P := Lp.compMeasurePreservingₗᵢ 𝕜 (sh z) (hsh z)
  exact U.inner_map_map _ _

/-- The representation of `ℂ[ℤ³]` on `L²(P; ℂ)`. -/
noncomputable def opC : AlgHom ℂ (AddMonoidAlgebra ℂ Site) (Lp ℂ 2 P →L[ℂ] Lp ℂ 2 P) :=
  AddMonoidAlgebra.lift ℂ (Lp ℂ 2 P →L[ℂ] Lp ℂ 2 P) Site
    (shiftRep h0 hadd hsh ℂ ℂ)

lemma opC_single (z : Site) (c : ℂ) : opC h0 hadd hsh (AddMonoidAlgebra.single z c) = c • shiftL hsh ℂ ℂ z := by
  rw [opC, AddMonoidAlgebra.lift_single]
  rfl

/-- The inclusion `ℝ[ℤ³] → ℂ[ℤ³]`. -/
noncomputable def grpCplx : Grp →+* AddMonoidAlgebra ℂ Site :=
  AddMonoidAlgebra.mapRingHom Site Complex.ofRealHom

lemma grpCplx_single (z : Site) (c : ℝ) : grpCplx (AddMonoidAlgebra.single z c) = AddMonoidAlgebra.single z (c : ℂ) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

lemma opC_coeFn (a : Grp) {f : α → ℝ} {g : Lp ℂ 2 P} (hg : g =ᵐ[P] fun x => (f x : ℂ)) :
    opC h0 hadd hsh (grpCplx a) g =ᵐ[P] fun x => (actHom h0 hadd a f x : ℂ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero, zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 P] with x hx
    rw [hx, Pi.zero_apply, LinearMap.zero_apply, Pi.zero_apply, Complex.ofReal_zero]
  | add a b ha hb =>
    rw [map_add, map_add, add_apply]
    filter_upwards [Lp.coeFn_add (opC h0 hadd hsh (grpCplx a) g) (opC h0 hadd hsh (grpCplx b) g), ha, hb] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, map_add, LinearMap.add_apply, Pi.add_apply, Complex.ofReal_add]
  | single z c =>
    rw [grpCplx_single, opC_single, smul_apply]
    filter_upwards [Lp.coeFn_smul (c : ℂ) (shiftL hsh ℂ ℂ z g), coeFn_shiftL hsh ℂ ℂ z g,
      (hsh z).quasiMeasurePreserving.ae_eq_comp hg] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, Pi.smul_apply, h2, h3, actHom_single, smul_eq_mul, Complex.ofReal_mul]

lemma star_shiftL (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x) (z : Site) :
    star (shiftL hsh ℂ ℂ z) = shiftL hsh ℂ ℂ (-z) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  rw [inner_shiftL hsh h0 hadd, neg_neg]

lemma opC_grpCplx_dF (j : Fin 3) : opC h0 hadd hsh (grpCplx (dF j)) = shiftL hsh ℂ ℂ (coordVec j) - 1 := by
  rw [dF, map_sub, map_one, map_sub, map_one, grpCplx_single, opC_single, Complex.ofReal_one, one_smul]

lemma opC_grpCplx_dB (j : Fin 3) : opC h0 hadd hsh (grpCplx (dB j)) = shiftL hsh ℂ ℂ (-coordVec j) - 1 := by
  rw [dB, map_sub, map_one, map_sub, map_one, grpCplx_single, opC_single, Complex.ofReal_one, one_smul]

lemma star_opC_dF (j : Fin 3) : star (opC h0 hadd hsh (grpCplx (dF j))) = opC h0 hadd hsh (grpCplx (dB j)) := by
  rw [opC_grpCplx_dF, opC_grpCplx_dB, ← star_shiftL hsh h0 hadd, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

lemma opC_lap_nonneg : 0 ≤ opC h0 hadd hsh (grpCplx lap) := by
  rw [lap, map_sum, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_mul, map_mul, ← star_opC_dF h0 hadd hsh]
  exact star_mul_self_nonneg _

lemma norm_shiftL_sub_one_le (z : Site) : ‖shiftL hsh ℂ ℂ z - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖shiftL hsh ℂ ℂ z‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have h2 : ‖(1 : Lp ℂ 2 P →L[ℂ] Lp ℂ 2 P)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

lemma norm_opC_lap_le : ‖opC h0 hadd hsh (grpCplx lap)‖ ≤ 12 := by
  rw [lap, map_sum, map_sum]
  have h : ∀ j : Fin 3, ‖opC h0 hadd hsh (grpCplx (dB j * dF j))‖ ≤ 4 := by
    intro j
    rw [map_mul, map_mul, opC_grpCplx_dF, opC_grpCplx_dB]
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (norm_shiftL_sub_one_le hsh _) (norm_shiftL_sub_one_le hsh _) (norm_nonneg _)
      zero_le_two).trans (by norm_num)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans (by norm_num))

include h0 hadd hsh in
/-- **Contraction**: `‖p(𝓛) f‖ ≤ ‖f‖` for a polynomial with `|p| ≤ 1` on `[0, 12]`. -/
lemma integral_sq_act_le {p : ℝ[X]} (hp : ∀ t, 0 ≤ t → t ≤ 12 → |p.eval t| ≤ 1) {f : α → ℝ} (hf : MemLp f 2 P) :
    ∫ x, actHom h0 hadd (aeval lap p) f x ^ 2 ∂P ≤ ∫ x, f x ^ 2 ∂P := by
  have hfc : MemLp (fun x => (f x : ℂ)) 2 P := hf.ofReal
  have hac : MemLp (fun x => (actHom h0 hadd (aeval lap p) f x : ℂ)) 2 P := (memLp_act h0 hadd hsh _ hf).ofReal
  have e : opC h0 hadd hsh (grpCplx (aeval lap p)) (hfc.toLp _) = hac.toLp _ :=
    Lp.ext ((opC_coeFn h0 hadd hsh _ hfc.coeFn_toLp).trans hac.coeFn_toLp.symm)
  have hn : ‖opC h0 hadd hsh (grpCplx (aeval lap p))‖ ≤ 1 := by
    have h1 : grpCplx (aeval lap p) = aeval (grpCplx lap) (p.map Complex.ofRealHom) :=
      map_aeval_eq_aeval_map (by
        ext r : 1
        exact (AddMonoidAlgebra.mapRingHom_single Complex.ofRealHom (0 : Site) r).symm) _ _
    rw [h1, ← aeval_algHom_apply]
    exact norm_aeval_le_one (opC_lap_nonneg h0 hadd hsh) (norm_opC_lap_le h0 hadd hsh) hp
  have h : ‖hac.toLp _‖ ≤ ‖hfc.toLp _‖ := by
    rw [← e]
    exact (ContinuousLinearMap.le_of_opNorm_le _ hn _).trans_eq (one_mul _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_toLp_sq, norm_toLp_sq] at h2
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2

end QD.Lib.M11CorrectorFields
