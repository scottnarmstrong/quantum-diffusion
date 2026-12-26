module

public import QD.Lib.AhomEnergy
public import QD.Proofs.PHomog.QuadMin
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Proposition 16.1: the minimizer of (1.3) and its divergence-free flux (proof of Proposition 16.1)

"The infimum over `L²(P)` equals the infimum over `L²(μ)` …": the energy `𝔼[∑_j c_{0,e_j}(ξ_j + u_j)²]` is a coercive quadratic form
on the closure of the stationary gradients of `μ`, so it has a minimizer `u`, with vanishing first variation. The flux
`σ_j = c_{0,e_j}(ξ_j + u_j)` is then orthogonal to the stationary gradients of all bounded measurable functions; moving the
translation onto `σ` by stationarity, its stationary divergence `∑_j (σ_j(τ_{-e_j} ·) - σ_j)` vanishes almost surely. This is what
lets the infimum over the larger probability space of the inputs (which also carries the Gaussian directions) be compared with
the infimum over `L²(μ)`.
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.AhomEnergy

namespace QD.PHomog

/-! ### Square norms -/

lemma lp_norm_sq {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] (u : Lp E 2 ν) :
    ‖u‖ ^ 2 = ∫ a, ‖u a‖ ^ 2 ∂ν := by
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h0 : 0 ≤ ∫ a, ‖u a‖ ^ 2 ∂ν := integral_nonneg fun _ => by positivity
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

lemma norm_sq_le_sum (v : Fin 3 → ℝ) : ‖v‖ ^ 2 ≤ ∑ j, v j ^ 2 := by
  have hs : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖v‖ ≤ √(∑ j, v j ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  calc ‖v‖ ^ 2 ≤ √(∑ j, v j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ j, v j ^ 2 := Real.sq_sqrt hs

lemma sum_sq_le (v : Fin 3 → ℝ) : ∑ j, v j ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
  calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v j) 2
    _ = 3 * ‖v‖ ^ 2 := by simp

variable {μ : Measure Cond} {cstar : ℝ}

lemma norm_sq_le_integral (u : Lp (Fin 3 → ℝ) 2 μ) :
    ‖u‖ ^ 2 ≤ ∫ c, ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ := by
  rw [lp_norm_sq]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    (integrable_finsetSum _ fun j _ => (memLp_comp j u).integrable_sq) (ae_of_all _ fun c => norm_sq_le_sum _)

lemma integral_le_norm_sq (u : Lp (Fin 3 → ℝ) 2 μ) :
    ∫ c, ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ ≤ 3 * ‖u‖ ^ 2 := by
  rw [lp_norm_sq, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Lp.memLp u).norm.integrable_sq.const_mul 3) (ae_of_all _ fun c => sum_sq_le _)

/-! ### The energy as a bilinear form -/

/-- The field `ξ + u`. -/
noncomputable def ef (x : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) (c : Cond) (j : Fin 3) : ℝ :=
  x.1 j + (x.2 : Cond → Fin 3 → ℝ) c j

lemma ef_add (x y : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) : ef (x + y) =ᵐ[μ] ef x + ef y := by
  filter_upwards [Lp.coeFn_add x.2 y.2] with c hc
  funext j
  simp only [ef, Prod.fst_add, Prod.snd_add, hc, Pi.add_apply]
  ring

lemma ef_smul (t : ℝ) (x : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) : ef (t • x) =ᵐ[μ] t • ef x := by
  filter_upwards [Lp.coeFn_smul t x.2] with c hc
  funext j
  simp only [ef, Prod.smul_fst, Prod.smul_snd, hc, Pi.smul_apply, smul_eq_mul]
  ring

lemma memLp_ef [IsFiniteMeasure μ] (x : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) (j : Fin 3) :
    MemLp (fun c => ef x c j) 2 μ := by
  have h1 : MemLp (fun _ : Cond => x.1 j) 2 μ := memLp_const _
  exact h1.add (memLp_comp j x.2)

/-- The bounds `c_* ≤ c_{0,e_j} ≤ 1/2`, almost surely. -/
def CondBetween (μ : Measure Cond) (cstar : ℝ) : Prop :=
  ∀ᵐ c ∂μ, ∀ j : Fin 3, cstar ≤ c 0 j ∧ c 0 j ≤ 1 / 2

lemma measurable_coef (j : Fin 3) : Measurable fun c : Cond => c 0 j := by
  fun_prop

variable [IsProbabilityMeasure μ] (hcb : CondBetween μ cstar) (hcs : 0 < cstar)

omit [IsProbabilityMeasure μ] in
include hcb hcs in
lemma integrable_coef_mul {f : Cond → ℝ} (hf : Integrable f μ) (j : Fin 3) : Integrable (fun c => c 0 j * f c) μ :=
  hf.bdd_mul (c := 1 / 2) (measurable_coef j).aestronglyMeasurable (by
    filter_upwards [hcb] with c hc
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hc j).1, (hc j).2])

include hcb hcs in
lemma integrable_term (x y : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) :
    Integrable (fun c => ∑ j, c 0 j * ef x c j * ef y c j) μ :=
  integrable_finsetSum _ fun j _ =>
    (integrable_coef_mul hcb hcs ((memLp_ef x j).integrable_mul (memLp_ef y j)) j).congr
      (ae_of_all _ fun c => by simp only [mul_assoc, Pi.mul_apply])

/-- The bilinear form of the energy, `((ξ, u), (η, v)) ↦ 𝔼[∑_j c_{0,e_j}(ξ_j + u_j)(η_j + v_j)]`. -/
noncomputable def ebil (hcb : CondBetween μ cstar) (hcs : 0 < cstar) :
    LinearMap.BilinForm ℝ ((Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) :=
  LinearMap.mk₂ ℝ (fun x y => ∫ c, ∑ j, c 0 j * ef x c j * ef y c j ∂μ)
    (fun x x' y => by
      rw [← integral_add (integrable_term hcb hcs x y) (integrable_term hcb hcs x' y)]
      refine integral_congr_ae ?_
      filter_upwards [ef_add x x'] with c h
      simp only [h, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun t x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ef_smul t x] with c h
      simp only [h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun x y y' => by
      rw [← integral_add (integrable_term hcb hcs x y) (integrable_term hcb hcs x y')]
      refine integral_congr_ae ?_
      filter_upwards [ef_add y y'] with c h
      simp only [h, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun t x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ef_smul t y] with c h
      simp only [h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

lemma ebil_apply (x y : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) :
    ebil hcb hcs x y = ∫ c, ∑ j, c 0 j * ef x c j * ef y c j ∂μ :=
  rfl

lemma ebil_self (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) :
    ebil hcb hcs (ξ, u) (ξ, u) = ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) := by
  rw [ebil_apply, ahomEnergy]
  refine integral_congr_ae (ae_of_all _ fun c => Finset.sum_congr rfl fun j _ => ?_)
  simp only [ef]
  ring

lemma ebil_zero_self (u : Lp (Fin 3 → ℝ) 2 μ) :
    ebil hcb hcs (0, u) (0, u) = ∫ c, ∑ j, c 0 j * (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ := by
  rw [ebil_apply]
  refine integral_congr_ae (ae_of_all _ fun c => Finset.sum_congr rfl fun j _ => ?_)
  simp only [ef, Pi.zero_apply, zero_add]
  ring

lemma ebil_coer (u : Lp (Fin 3 → ℝ) 2 μ) : cstar * ‖u‖ ^ 2 ≤ ebil hcb hcs (0, u) (0, u) := by
  rw [ebil_zero_self]
  have hi : Integrable (fun c => ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2) μ :=
    integrable_finsetSum _ fun j _ => (memLp_comp j u).integrable_sq
  calc cstar * ‖u‖ ^ 2 ≤ cstar * ∫ c, ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (norm_sq_le_integral u) hcs.le
    _ = ∫ c, cstar * ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ := (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono_ae (hi.const_mul _)
        (integrable_finsetSum _ fun j _ => integrable_coef_mul hcb hcs (memLp_comp j u).integrable_sq j) (by
          filter_upwards [hcb] with c hc
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j).1 (sq_nonneg _))

lemma ebil_bdd (u : Lp (Fin 3 → ℝ) 2 μ) : ebil hcb hcs (0, u) (0, u) ≤ 3 / 2 * ‖u‖ ^ 2 := by
  rw [ebil_zero_self]
  have hi : Integrable (fun c => ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2) μ :=
    integrable_finsetSum _ fun j _ => (memLp_comp j u).integrable_sq
  calc ∫ c, ∑ j, c 0 j * (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ ≤ ∫ c, 1 / 2 * ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ :=
        integral_mono_ae
          (integrable_finsetSum _ fun j _ => integrable_coef_mul hcb hcs (memLp_comp j u).integrable_sq j)
          (hi.const_mul _) (by
            filter_upwards [hcb] with c hc
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j).2 (sq_nonneg _))
    _ = 1 / 2 * ∫ c, ∑ j, (u : Cond → Fin 3 → ℝ) c j ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ 1 / 2 * (3 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (integral_le_norm_sq u) (by norm_num)
    _ = 3 / 2 * ‖u‖ ^ 2 := by ring

/-! ### The minimizer -/

/-- The closure of the stationary gradients of `μ`, as a submodule. -/
noncomputable abbrev gradClosure (μ : Measure Cond) : Submodule ℝ (Lp (Fin 3 → ℝ) 2 μ) :=
  (gradSubmodule μ).topologicalClosure

instance gradClosure.instCompleteSpace (μ : Measure Cond) : CompleteSpace (gradClosure μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [IsProbabilityMeasure μ] in
lemma mem_gradClosure_iff (u : Lp (Fin 3 → ℝ) 2 μ) : u ∈ gradClosure μ ↔ u ∈ closure (gradientFields μ) := by
  rw [closure_gradientFields_eq]
  rfl

/-- The energy on `ℝ³ × gradClosure μ`. -/
noncomputable def ebilK : LinearMap.BilinForm ℝ ((Fin 3 → ℝ) × gradClosure μ) :=
  (ebil hcb hcs).compl₁₂ (LinearMap.prodMap LinearMap.id (gradClosure μ).subtype)
    (LinearMap.prodMap LinearMap.id (gradClosure μ).subtype)

lemma ebilK_apply (x y : (Fin 3 → ℝ) × gradClosure μ) :
    ebilK hcb hcs x y = ebil hcb hcs (x.1, (x.2 : Lp (Fin 3 → ℝ) 2 μ)) (y.1, (y.2 : Lp (Fin 3 → ℝ) 2 μ)) :=
  rfl

lemma quadSetting_ebilK : QuadSetting (ebilK hcb hcs) cstar (3 / 2) where
  symm x y := by
    rw [ebilK_apply, ebilK_apply, ebil_apply, ebil_apply]
    exact integral_congr_ae (ae_of_all _ fun c => Finset.sum_congr rfl fun j _ => by ring)
  nonneg x := by
    rw [ebilK_apply, ebil_apply]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hcb] with c hc
    exact Finset.sum_nonneg fun j _ => by
      rw [mul_assoc]
      exact mul_nonneg (hcs.le.trans (hc j).1) (mul_self_nonneg _)
  pos := hcs
  coer h := ebil_coer hcb hcs (h : Lp (Fin 3 → ℝ) 2 μ)
  bdd h := ebil_bdd hcb hcs (h : Lp (Fin 3 → ℝ) 2 μ)

/-- The minimizer of (1.3) in direction `ξ`, its energy `ā(ξ)` and its vanishing first variation. -/
theorem exists_ahom_min (ξ : Fin 3 → ℝ) : ∃ u ∈ gradClosure μ,
    ahomQuad μ ξ = ebil hcb hcs (ξ, u) (ξ, u) ∧ ∀ v ∈ gradClosure μ, ebil hcb hcs (ξ, u) (0, v) = 0 := by
  have hq := quadSetting_ebilK hcb hcs
  obtain ⟨u, hu⟩ := hq.exists_min ξ
  have hcB : CondBounds μ := by
    filter_upwards [hcb] with c hc j
    exact ⟨hcs.le.trans (hc j).1, (hc j).2⟩
  refine ⟨u, u.2, le_antisymm ?_ ?_, fun v hv => hq.crit hu ⟨v, hv⟩⟩
  · rw [ebil_self]
    exact ahomQuad_le hcB ξ ((mem_gradClosure_iff _).1 u.2)
  · refine le_ahomQuad ξ fun v hv => ?_
    rw [← ebil_self hcb hcs]
    exact hu ⟨v, (mem_gradClosure_iff _).2 hv⟩

/-! ### The flux is divergence free -/

/-- The flux `σ_j = c_{0,e_j}(ξ_j + u_j)`. -/
noncomputable def flux (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) (j : Fin 3) (c : Cond) : ℝ :=
  c 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) c j

include hcb hcs in
lemma memLp_flux (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) (j : Fin 3) : MemLp (flux ξ u j) 2 μ :=
  (memLp_ef (ξ, u) j).of_le_mul (c := 1 / 2)
    ((measurable_coef j).aestronglyMeasurable.mul (memLp_ef (ξ, u) j).aestronglyMeasurable) (by
      filter_upwards [hcb] with c hc
      rw [flux, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [(hc j).1], (hc j).2⟩) (norm_nonneg _))

lemma translate_translate (z z' : Site) (c : Cond) : translate z (translate z' c) = translate (z + z') c := by
  funext x j
  simp only [translate, add_assoc]

lemma translate_zero (c : Cond) : translate 0 c = c := by
  funext x j
  simp only [translate, add_zero]

/-- The translation as a measurable equivalence. -/
noncomputable def translateEquiv (z : Site) : Cond ≃ᵐ Cond where
  toFun := translate z
  invFun := translate (-z)
  left_inv c := by rw [translate_translate, neg_add_cancel, translate_zero]
  right_inv c := by rw [translate_translate, add_neg_cancel, translate_zero]
  measurable_toFun := measurable_translate z
  measurable_invFun := measurable_translate (-z)

/-- The stationary gradient of a bounded measurable function, in `L²(μ; ℝ³)`. -/
lemma memLp_statGrad {g : Cond → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ c, |g c| ≤ C) : MemLp (statGrad g) 2 μ := by
  refine MemLp.of_bound (C := 2 * C) ?_ (ae_of_all _ fun c => ?_)
  · have : Measurable (statGrad g) := by
      unfold statGrad
      exact measurable_pi_iff.2 fun j => (hg.comp (measurable_translate _)).sub hg
    exact this.aestronglyMeasurable
  · refine (pi_norm_le_iff_of_nonneg (by linarith [(abs_nonneg (g c)).trans (hC c)])).2 fun j => ?_
    rw [Real.norm_eq_abs, statGrad]
    calc |g (translate (coordVec j) c) - g c| ≤ |g (translate (coordVec j) c)| + |g c| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hC (translate (coordVec j) c), hC c]

include hcb hcs in
/-- The flux of a critical point is orthogonal to the stationary gradients of bounded measurable functions. -/
lemma flux_orth {ξ : Fin 3 → ℝ} {u : Lp (Fin 3 → ℝ) 2 μ} (hu : ∀ v ∈ gradClosure μ, ebil hcb hcs (ξ, u) (0, v) = 0)
    {g : Cond → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ c, |g c| ≤ C) :
    ∫ c, ∑ j, flux ξ u j c * (g (translate (coordVec j) c) - g c) ∂μ = 0 := by
  set v := (memLp_statGrad (μ := μ) hg hC).toLp with hv
  have hmem : v ∈ gradClosure μ := (mem_gradClosure_iff v).2 (subset_closure ⟨g, hg, ⟨C, hC⟩, MemLp.coeFn_toLp _⟩)
  rw [← hu v hmem, ebil_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_statGrad (μ := μ) hg hC)] with c hc
  rw [← hv] at hc
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flux, ef, Pi.zero_apply, zero_add, hc, statGrad]

variable (hstat : IsStationary μ)
include hstat

omit [IsProbabilityMeasure μ] in
lemma mp_translate (z : Site) : MeasurePreserving (translate z) μ μ :=
  ⟨measurable_translate z, hstat z⟩

omit [IsProbabilityMeasure μ] in
/-- Moving a translation from one factor to the other. -/
lemma integral_translate_mul (f g : Cond → ℝ) (z : Site) :
    ∫ c, f c * g (translate z c) ∂μ = ∫ c, f (translate (-z) c) * g c ∂μ := by
  have hm : MeasurePreserving (translateEquiv (-z)) μ μ := mp_translate hstat (-z)
  rw [← hm.integral_comp' (fun c => f c * g (translate z c))]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  change f (translate (-z) c) * g (translate z (translate (-z) c)) = _
  rw [translate_translate, add_neg_cancel, translate_zero]

include hcb hcs in
/-- **The stationary divergence of the flux of a critical point vanishes.** -/
theorem flux_div_free {ξ : Fin 3 → ℝ} {u : Lp (Fin 3 → ℝ) 2 μ}
    (hu : ∀ v ∈ gradClosure μ, ebil hcb hcs (ξ, u) (0, v) = 0) :
    (fun c => ∑ j, (flux ξ u j (translate (-coordVec j) c) - flux ξ u j c)) =ᵐ[μ] 0 := by
  have hint : ∀ j, Integrable (flux ξ u j) μ := fun j => (memLp_flux hcb hcs ξ u j).integrable one_le_two
  have hintT : ∀ j, Integrable (fun c => flux ξ u j (translate (-coordVec j) c)) μ := fun j =>
    (mp_translate hstat _).integrable_comp_of_integrable (hint j)
  have hh : Integrable (fun c => ∑ j, (flux ξ u j (translate (-coordVec j) c) - flux ξ u j c)) μ :=
    integrable_finsetSum _ fun j _ => (hintT j).sub (hint j)
  refine hh.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  set g : Cond → ℝ := s.indicator fun _ => 1 with hgdef
  have hg : Measurable g := measurable_const.indicator hs
  have hC : ∀ c, |g c| ≤ 1 := fun c => by
    by_cases h : c ∈ s <;> simp [hgdef, h]
  have hgb : ∀ {f : Cond → ℝ}, Integrable f μ → Integrable (fun c => f c * g c) μ := fun hf =>
    (hf.bdd_mul hg.aestronglyMeasurable (c := 1) (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hC c)).congr
      (ae_of_all _ fun c => mul_comm _ _)
  have hgT : ∀ j, Integrable (fun c => flux ξ u j c * g (translate (coordVec j) c)) μ := fun j =>
    ((hint j).bdd_mul (hg.comp (measurable_translate _)).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hC _)).congr (ae_of_all _ fun c => mul_comm _ _)
  have h1 := flux_orth hcb hcs hu hg hC
  have e1 : ∫ x in s, ∑ j, (flux ξ u j (translate (-coordVec j) x) - flux ξ u j x) ∂μ =
      ∫ c, (∑ j, (flux ξ u j (translate (-coordVec j) c) - flux ξ u j c)) * g c ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    by_cases h : c ∈ s <;> simp [hgdef, h]
  rw [e1]
  have e2 : ∫ c, (∑ j, (flux ξ u j (translate (-coordVec j) c) - flux ξ u j c)) * g c ∂μ =
      ∑ j, (∫ c, flux ξ u j (translate (-coordVec j) c) * g c ∂μ - ∫ c, flux ξ u j c * g c ∂μ) := by
    simp only [Finset.sum_mul, sub_mul]
    have hi2 : ∀ j ∈ Finset.univ,
        Integrable (fun c => flux ξ u j (translate (-coordVec j) c) * g c - flux ξ u j c * g c) μ :=
      fun j _ => (hgb (hintT j)).sub (hgb (hint j))
    rw [integral_finsetSum _ hi2]
    exact Finset.sum_congr rfl fun j _ => integral_sub (hgb (hintT j)) (hgb (hint j))
  have e3 : ∫ c, ∑ j, flux ξ u j c * (g (translate (coordVec j) c) - g c) ∂μ =
      ∑ j, (∫ c, flux ξ u j c * g (translate (coordVec j) c) ∂μ - ∫ c, flux ξ u j c * g c ∂μ) := by
    simp only [mul_sub]
    have hi3 : ∀ j ∈ Finset.univ,
        Integrable (fun c => flux ξ u j c * g (translate (coordVec j) c) - flux ξ u j c * g c) μ :=
      fun j _ => (hgT j).sub (hgb (hint j))
    rw [integral_finsetSum _ hi3]
    exact Finset.sum_congr rfl fun j _ => integral_sub (hgT j) (hgb (hint j))
  rw [e2, ← h1, e3]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_translate_mul hstat]

end QD.PHomog
