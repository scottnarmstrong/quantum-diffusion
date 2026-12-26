module

public import QD.Proofs.ItoFormula.Coord
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Ito

/-!
# Assembling the real Itô formula

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.jointIto_of`: the coordinates of `N = ∫ σ dW` and a linear form of `Nφ = ∫ Bφ dW` form a joint Itô family
  (linearity in `E × F`).
* `QD.ItoFormula.Setting.ae_formula`: almost surely, the defect of the real Itô formula vanishes at all times of `[s₀, τ]`
  (rational times and continuous paths).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal

namespace QD.ItoFormula

section Joint

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]

/-- The joint integrands: coordinates of `σ` and a linear form of `Bφ`. -/
noncomputable def bOf (bE : Module.Basis ι ℝ E) (ℓ : F →ₗ[ℝ] ℝ) (σ : κ → ℝ≥0 → Ω → E) (Bφ : κ → ℝ≥0 → Ω → F) :
    Option ι → κ → ℝ≥0 → Ω → ℝ :=
  fun a i t ω => a.elim (ℓ (Bφ i t ω)) fun j => bE.coord j (σ i t ω)

/-- The joint integrals: coordinates of `N` and a linear form of `Nφ`. -/
noncomputable def MOf (bE : Module.Basis ι ℝ E) (ℓ : F →ₗ[ℝ] ℝ) (N : ℝ≥0 → Ω → E) (Nφ : ℝ≥0 → Ω → F) :
    Option ι → ℝ≥0 → Ω → ℝ :=
  fun a t ω => a.elim (ℓ (Nφ t ω)) fun j => bE.coord j (N t ω)

lemma jointIto_of (hIE : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W) (bE : Module.Basis ι ℝ E)
    (ℓ : F →ₗ[ℝ] ℝ) {σ : κ → ℝ≥0 → Ω → E} {N : ℝ≥0 → Ω → E} {Bφ : κ → ℝ≥0 → Ω → F} {Nφ : ℝ≥0 → Ω → F}
    (hN : IsItoIntegral P ℱ W σ N) (hNφ : IsItoIntegral P ℱ W Bφ Nφ) :
    JointIto P ℱ W (bOf bE ℓ σ Bφ) (MOf bE ℓ N Nφ) := by
  obtain ⟨-, -, -, h4, -⟩ := hIE Ω mΩ P ℱ κ W hW (E × F)
  have hA := QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inl ℝ E F)
  have hB := QD.Lib.Ito.isItoIntegral_linearMap hNφ (LinearMap.inr ℝ E F)
  have hAB := h4 _ _ _ _ 1 1 hA hB
  let T : E × F →ₗ[ℝ] (Option ι → ℝ) :=
    LinearMap.pi fun a => a.elim (ℓ.comp (LinearMap.snd ℝ E F)) fun j => (bE.coord j).comp (LinearMap.fst ℝ E F)
  have hT := QD.Lib.Ito.isItoIntegral_linearMap hAB T
  intro c
  let d : (Option ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ∑ x, c x * y x
      map_add' := fun y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have := hT d
  convert this using 1
  · funext i t ω
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x <;> simp [T, bOf]
  · funext t ω
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x <;> simp [T, MOf]

end Joint

section Pathwise

/-- A function continuous on `[s₀, t]` and vanishing at the rational times there vanishes at `t`. -/
lemma eq_zero_of_rat {f : ℝ≥0 → ℝ} {s₀ t : ℝ≥0} (hst : s₀ < t) (hf : ContinuousOn f (Icc s₀ t))
    (hz : ∀ q : ℚ, (q : ℝ).toNNReal ∈ Icc s₀ t → f (q : ℝ).toNNReal = 0) : f t = 0 := by
  by_contra h
  have hev := (hf t ⟨hst.le, le_rfl⟩).eventually (isOpen_ne.mem_nhds h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (s₀ : ℝ) ((t : ℝ) - ε) < t from
    max_lt (NNReal.coe_lt_coe.2 hst) (by linarith))
  have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg s₀).trans ((le_max_left _ _).trans hq1.le)
  have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have hmem : (q : ℝ).toNNReal ∈ Icc s₀ t := by
    constructor
    · rw [← NNReal.coe_le_coe, hqc]
      exact (le_max_left _ _).trans hq1.le
    · rw [← NNReal.coe_le_coe, hqc]
      exact hq2.le
  have hdist : (q : ℝ).toNNReal ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, NNReal.dist_eq, hqc, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right (s₀ : ℝ) ((t : ℝ) - ε)]
  exact hball ⟨hdist, hmem⟩ (hz q hmem)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- Integrability of the drift integrands along a path in `U`. -/
lemma integrable_drift (bE : Module.Basis ι ℝ E) {U : Set E} {φ : E → F} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    {x : ℝ≥0 → E} {s₀ t : ℝ≥0} (hst : s₀ ≤ t) (hx : ContinuousOn x (Icc s₀ t)) (hxU : ∀ u ∈ Icc s₀ t, x u ∈ U)
    {Df : ℝ≥0 → E} (hD : IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ t) {σf : κ → ℝ≥0 → E}
    (hσ : ∀ i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σf i s.toNNReal) * bE.coord j' (σf i s.toNNReal))
      volume s₀ t) :
    IntervalIntegrable (fun s : ℝ => fderiv ℝ φ (x s.toNNReal) (Df s.toNNReal)) volume s₀ t ∧
      IntervalIntegrable (fun s : ℝ => ∑ i, fderiv ℝ (fderiv ℝ φ) (x s.toNNReal) (σf i s.toNNReal)
        (σf i s.toNNReal)) volume s₀ t := by
  have hmaps : MapsTo x (Icc s₀ t) U := fun u hu => hxU u hu
  have h1 : ContinuousOn (fun u => fderiv ℝ φ (x u)) (Icc s₀ t) :=
    (continuousOn_fderiv_of_open hU hφ).comp hx hmaps
  have h2 : ContinuousOn (fun u => fderiv ℝ (fderiv ℝ φ) (x u)) (Icc s₀ t) :=
    (continuousOn_fderiv2_of_open hU hφ).comp hx hmaps
  exact ⟨QD.Lib.ItoTools.intervalIntegrable_clm_apply (continuousOn_comp_toNNReal hst h1) hD,
    intervalIntegrable_quadF bE _ (continuousOn_comp_toNNReal hst h2) (fun i s => σf i s.toNNReal) hσ⟩

end Pathwise

section Formula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {bE : Module.Basis ι ℝ E} {U : Set E} {ψ : E → ℝ} {s₀ : ℝ≥0}
  {τ : Ω → WithTop ℝ≥0} {X N D : ℝ≥0 → Ω → E} {σ : κ → ℝ≥0 → Ω → E} {b : Option ι → κ → ℝ≥0 → Ω → ℝ}
  {M : Option ι → ℝ≥0 → Ω → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The coordinate products of `σ` are locally integrable along almost every path. -/
lemma Setting.ae_coord_integrable (S : Setting P ℱ W bE U ψ s₀ τ X N D σ b M) :
    ∀ᵐ ω ∂P, ∀ (u v : ℝ≥0) i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σ i s.toNNReal ω) *
      bE.coord j' (σ i s.toNNReal ω)) volume u v := by
  have hBrk : ∀ᵐ ω ∂P, BrkPath b ω := S.hJ.ae_brk_eq
  filter_upwards [hBrk] with ω hω u v i j j'
  have := hω.intervalIntegrable (some j) (some j') i u v
  simpa only [S.hb] using this

/-- **The real Itô formula at all times of `[s₀, τ]`.** -/
theorem Setting.ae_formula [IsProbabilityMeasure P] (S : Setting P ℱ W bE U ψ s₀ τ X N D σ b M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω → Delta ψ X D σ (M none) s₀ t ω = 0 := by
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, s₀ ≤ (q : ℝ).toNNReal → (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω →
      Delta ψ X D σ (M none) s₀ (q : ℝ).toNNReal ω = 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases h : s₀ ≤ (q : ℝ).toNNReal
    · filter_upwards [ae_Delta_eq_zero S h] with ω hω _ h'
      exact hω h'
    · exact ae_of_all _ fun ω h' => absurd h' h
  filter_upwards [hq, S.ae_contX, S.ae_contM, S.hD, S.ae_coord_integrable] with ω hqω hX hM hD hσ t hst htτ
  rcases hst.lt_or_eq with hlt | heq
  · have hIcc : ∀ u ∈ Icc s₀ t, u ∈ tset s₀ (τ ω) := fun u hu =>
      ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans htτ⟩
    have hx : ContinuousOn (fun u => X u ω) (Icc s₀ t) := hX.1.mono fun u hu => hIcc u hu
    have hxU : ∀ u ∈ Icc s₀ t, X u ω ∈ U := fun u hu => hX.2 u (hIcc u hu)
    obtain ⟨hi1, hi2⟩ := integrable_drift bE S.hU S.hψ (x := fun u => X u ω) hst hx hxU
      (Df := fun u => D u ω) (hD t) (σf := fun i u => σ i u ω) fun i j j' => hσ s₀ t i j j'
    have hprim : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume s₀ t →
        ContinuousOn (fun u : ℝ≥0 => ∫ s in (s₀ : ℝ)..u, g s) (Icc s₀ t) := fun hg => by
      refine (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc).comp
        NNReal.continuous_coe.continuousOn fun u hu => ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)]
      exact ⟨NNReal.coe_le_coe.2 hu.1, NNReal.coe_le_coe.2 hu.2⟩
    have hψX : ContinuousOn (fun u => ψ (X u ω)) (Icc s₀ t) := S.hψ.continuousOn.comp hx fun u hu => hxU u hu
    refine eq_zero_of_rat (f := fun u => Delta ψ X D σ (M none) s₀ u ω) hlt ?_ fun q hq => ?_
    · simp only [Delta]
      refine ((hψX.sub continuousOn_const).sub (((hM none).continuousOn).sub continuousOn_const)).sub
        ((hprim hi1).add ((hprim hi2).const_smul (1 / 2 : ℝ)))
    · exact hqω q hq.1 ((WithTop.coe_le_coe.2 hq.2).trans htτ)
  · subst heq
    simp [Delta]

end Formula

section Vector

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ιF : Type*} [Fintype ιF]

omit [Fintype ιF] in
/-- A vector identity from its coordinates. -/
lemma vector_of_coord (bF : Module.Basis ιF ℝ F) {a0 a1 n1 : F} {f : ℝ → F} {s₀ t : ℝ}
    (hf : IntervalIntegrable f volume s₀ t)
    (h : ∀ l, bF.coord l a1 = bF.coord l a0 + bF.coord l n1 + ∫ s in s₀..t, bF.coord l (f s)) :
    a1 = a0 + n1 + ∫ s in s₀..t, f s := by
  refine bF.ext_elem fun l => ?_
  have hc := (LinearMap.toContinuousLinearMap (bF.coord l)).intervalIntegral_comp_comm hf
  simp only [LinearMap.coe_toContinuousLinearMap'] at hc
  have := h l
  simp only [Module.Basis.coord_apply] at this hc
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ← hc]
  exact this

end Vector

end QD.ItoFormula
