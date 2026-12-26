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
# Lemma 16.8: the two `L²` bounds for `Φ_R(𝓛)` on stationary fields

For a measure preserving action of `ℤ³`:

* the contraction bound (§16.6, "The quotient has modulus at most one"): `𝓛` is a self-adjoint operator on `L²(ℂ)`
  with
  spectrum in `[0, 12]`, so `‖p(𝓛)‖ ≤ 1` for a polynomial with `|p| ≤ 1` there;
* the decay bound: if the covariance of `f` vanishes outside a finite set `S` of translations, then
  `‖a f‖² ≤ |S| (∑_z a_z²) ‖f‖²` for every `a ∈ ℝ[ℤ³]`.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace QD.M11Projection

open QD.Lib.M11CorrectorFields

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
noncomputable def cplx : Grp →+* AddMonoidAlgebra ℂ Site :=
  AddMonoidAlgebra.mapRingHom Site Complex.ofRealHom

lemma cplx_single (z : Site) (c : ℝ) : cplx (AddMonoidAlgebra.single z c) = AddMonoidAlgebra.single z (c : ℂ) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

lemma opC_coeFn (a : Grp) {f : α → ℝ} {g : Lp ℂ 2 P} (hg : g =ᵐ[P] fun x => (f x : ℂ)) :
    opC h0 hadd hsh (cplx a) g =ᵐ[P] fun x => (actHom h0 hadd a f x : ℂ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero, zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 P] with x hx
    rw [hx, Pi.zero_apply, LinearMap.zero_apply, Pi.zero_apply, Complex.ofReal_zero]
  | add a b ha hb =>
    rw [map_add, map_add, add_apply]
    filter_upwards [Lp.coeFn_add (opC h0 hadd hsh (cplx a) g) (opC h0 hadd hsh (cplx b) g), ha, hb] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, map_add, LinearMap.add_apply, Pi.add_apply, Complex.ofReal_add]
  | single z c =>
    rw [cplx_single, opC_single, smul_apply]
    filter_upwards [Lp.coeFn_smul (c : ℂ) (shiftL hsh ℂ ℂ z g), coeFn_shiftL hsh ℂ ℂ z g,
      (hsh z).quasiMeasurePreserving.ae_eq_comp hg] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, Pi.smul_apply, h2, h3, actHom_single, smul_eq_mul, Complex.ofReal_mul]

lemma star_shiftL (h0 : ∀ x, sh 0 x = x) (hadd : ∀ z z' x, sh z (sh z' x) = sh (z + z') x) (z : Site) :
    star (shiftL hsh ℂ ℂ z) = shiftL hsh ℂ ℂ (-z) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  rw [inner_shiftL hsh h0 hadd, neg_neg]

lemma opC_cplx_dF (j : Fin 3) : opC h0 hadd hsh (cplx (dF j)) = shiftL hsh ℂ ℂ (coordVec j) - 1 := by
  rw [dF, map_sub, map_one, map_sub, map_one, cplx_single, opC_single, Complex.ofReal_one, one_smul]

lemma opC_cplx_dB (j : Fin 3) : opC h0 hadd hsh (cplx (dB j)) = shiftL hsh ℂ ℂ (-coordVec j) - 1 := by
  rw [dB, map_sub, map_one, map_sub, map_one, cplx_single, opC_single, Complex.ofReal_one, one_smul]

lemma star_opC_dF (j : Fin 3) : star (opC h0 hadd hsh (cplx (dF j))) = opC h0 hadd hsh (cplx (dB j)) := by
  rw [opC_cplx_dF, opC_cplx_dB, ← star_shiftL hsh h0 hadd, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

lemma opC_lap_nonneg : 0 ≤ opC h0 hadd hsh (cplx lap) := by
  rw [lap, map_sum, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_mul, map_mul, ← star_opC_dF h0 hadd hsh]
  exact star_mul_self_nonneg _

lemma norm_shiftL_sub_one_le (z : Site) : ‖shiftL hsh ℂ ℂ z - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖shiftL hsh ℂ ℂ z‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have h2 : ‖(1 : Lp ℂ 2 P →L[ℂ] Lp ℂ 2 P)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

lemma norm_opC_lap_le : ‖opC h0 hadd hsh (cplx lap)‖ ≤ 12 := by
  rw [lap, map_sum, map_sum]
  have h : ∀ j : Fin 3, ‖opC h0 hadd hsh (cplx (dB j * dF j))‖ ≤ 4 := by
    intro j
    rw [map_mul, map_mul, opC_cplx_dF, opC_cplx_dB]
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
  have e : opC h0 hadd hsh (cplx (aeval lap p)) (hfc.toLp _) = hac.toLp _ :=
    Lp.ext ((opC_coeFn h0 hadd hsh _ hfc.coeFn_toLp).trans hac.coeFn_toLp.symm)
  have hn : ‖opC h0 hadd hsh (cplx (aeval lap p))‖ ≤ 1 := by
    have h1 : cplx (aeval lap p) = aeval (cplx lap) (p.map Complex.ofRealHom) :=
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

/-! ### Fields with a covariance of finite range -/

include h0 hadd hsh in
/-- **Decay**: if `𝔼 f(ω) f(τ_x ω) = 0` for `x ∉ S`, then `‖a f‖² ≤ |S| (∑_z a_z²) ‖f‖²`. -/
lemma integral_sq_act_le_card {f : α → ℝ} (hf : MemLp f 2 P) (S : Finset Site)
    (hS : ∀ x ∉ S, ∫ ω, f ω * f (sh x ω) ∂P = 0) (a : Grp) :
    ∫ ω, actHom h0 hadd a f ω ^ 2 ∂P ≤ S.card * (∑ z ∈ a.coeff.support, a.coeff z ^ 2) * ∫ ω, f ω ^ 2 ∂P := by
  set T := a.coeff.support with hT
  set V := ∫ ω, f ω ^ 2 ∂P with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hfz : ∀ z, MemLp (fun ω => f (sh z ω)) 2 P := fun z => hf.comp_measurePreserving (hsh z)
  have hsq : ∀ z, ∫ ω, f (sh z ω) ^ 2 ∂P = V := by
    intro z
    have hm : AEStronglyMeasurable (fun ω => f ω ^ 2) (P.map (sh z)) := by
      rw [(hsh z).map_eq]
      exact hf.integrable_sq.aestronglyMeasurable
    rw [hV]
    conv_rhs => rw [← (hsh z).map_eq]
    exact (integral_map (hsh z).aemeasurable hm).symm
  have hI : ∀ z w, Integrable (fun ω => f (sh z ω) * f (sh w ω)) P := fun z w => (hfz z).integrable_mul (hfz w)
  have hshift : ∀ z w, ∫ ω, f (sh z ω) * f (sh w ω) ∂P = ∫ ω, f ω * f (sh (w - z) ω) ∂P := by
    intro z w
    have hm : AEStronglyMeasurable (fun ω => f ω * f (sh (w - z) ω)) (P.map (sh z)) := by
      rw [(hsh z).map_eq]
      exact (hf.integrable_mul (hfz (w - z))).aestronglyMeasurable
    conv_rhs => rw [← (hsh z).map_eq]
    rw [integral_map (hsh z).aemeasurable hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hadd, sub_add_cancel]
  have habs : ∀ z w, |∫ ω, f (sh z ω) * f (sh w ω) ∂P| ≤ V := by
    intro z w
    have h : ∫ ω, |f (sh z ω) * f (sh w ω)| ∂P ≤ ∫ ω, (f (sh z ω) ^ 2 + f (sh w ω) ^ 2) / 2 ∂P := by
      refine integral_mono (hI z w).abs (((hfz z).integrable_sq.add (hfz w).integrable_sq).div_const 2) fun ω => ?_
      have h1 := two_mul_le_add_sq |f (sh z ω)| |f (sh w ω)|
      rw [sq_abs, sq_abs] at h1
      change |f (sh z ω) * f (sh w ω)| ≤ (f (sh z ω) ^ 2 + f (sh w ω) ^ 2) / 2
      rw [abs_mul]
      linarith
    rw [integral_div, integral_add (hfz z).integrable_sq (hfz w).integrable_sq, hsq, hsq] at h
    exact abs_integral_le_integral_abs.trans (h.trans_eq (by ring))
  have hterm : ∀ z w, a.coeff z * a.coeff w * ∫ ω, f (sh z ω) * f (sh w ω) ∂P ≤
      (if w - z ∈ S then a.coeff z ^ 2 * (V / 2) else 0) + if w - z ∈ S then a.coeff w ^ 2 * (V / 2) else 0 := by
    intro z w
    split_ifs with h
    · have h1 : |a.coeff z * a.coeff w| ≤ (a.coeff z ^ 2 + a.coeff w ^ 2) / 2 := by
        have h2 := two_mul_le_add_sq |a.coeff z| |a.coeff w|
        rw [sq_abs, sq_abs] at h2
        rw [abs_mul]
        linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul h1 (habs z w) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [hshift, hS _ h, mul_zero, add_zero]
  have hexp : ∫ ω, actHom h0 hadd a f ω ^ 2 ∂P =
      ∑ z ∈ T, ∑ w ∈ T, a.coeff z * a.coeff w * ∫ ω, f (sh z ω) * f (sh w ω) ∂P := by
    have e : ∀ ω, actHom h0 hadd a f ω ^ 2 =
        ∑ z ∈ T, ∑ w ∈ T, a.coeff z * a.coeff w * (f (sh z ω) * f (sh w ω)) := by
      intro ω
      rw [actHom_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => mul_mul_mul_comm _ _ _ _
    simp_rw [e]
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => (hI z w).const_mul _]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ fun w _ => (hI z w).const_mul _]
    exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
  have hcount : ∀ (e : Site → Site), Function.Injective e → ∀ c : ℝ, 0 ≤ c →
      (∑ w ∈ T, if e w ∈ S then c else 0) ≤ S.card * c := by
    intro e he c hc
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hc
    exact Finset.card_le_card_of_injOn e (fun w hw => (Finset.mem_filter.1 hw).2) he.injOn
  have h1 : (∑ z ∈ T, ∑ w ∈ T, if w - z ∈ S then a.coeff z ^ 2 * (V / 2) else 0) ≤
      ∑ z ∈ T, S.card * (a.coeff z ^ 2 * (V / 2)) :=
    Finset.sum_le_sum fun z _ => hcount (fun w => w - z) sub_left_injective _ (by positivity)
  have h2 : (∑ z ∈ T, ∑ w ∈ T, if w - z ∈ S then a.coeff w ^ 2 * (V / 2) else 0) ≤
      ∑ w ∈ T, S.card * (a.coeff w ^ 2 * (V / 2)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hcount (fun z => w - z) sub_right_injective _ (by positivity)
  rw [hexp]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hterm z w).trans ?_
  simp only [Finset.sum_add_distrib]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

end QD.M11Projection
