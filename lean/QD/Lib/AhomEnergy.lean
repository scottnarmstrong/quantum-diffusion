module

public import QD.Defs.Model.Homogenized
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Library: the energy of (1.3) on the closure of the stationary gradients, and quadratic forms of symmetric matrices

* `gradSubmodule μ`: the stationary gradients form a submodule of `L²(μ; ℝ³)`; its closure is the closure of `gradientFields μ`.
* `integrable_energy`, `energy_nonneg`: the energy is finite and nonnegative when `0 ≤ c_{0,e_j} ≤ ½` almost surely.
* `integral_comp_eq_zero`: under stationarity every field of the closure has mean zero, componentwise.
* `ahomQuad_le`, `le_ahomQuad`: the infimum `ahomQuad μ` and its bounds; `le_ahomQuad_of_stationary`: `c_* |ξ|² ≤ ahomQuad μ ξ`.
* `quad_add`, `eq_of_isSymm_of_quad`: a symmetric matrix is determined by its quadratic form.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.AhomEnergy

/-- The stationary gradients, as a submodule of `L²(μ; ℝ³)`. -/
noncomputable def gradSubmodule (μ : Measure Cond) : Submodule ℝ (Lp (Fin 3 → ℝ) 2 μ) where
  carrier := gradientFields μ
  add_mem' := by
    rintro u v ⟨f, hf, ⟨C, hC⟩, hu⟩ ⟨g, hg, ⟨D, hD⟩, hv⟩
    refine ⟨f + g, hf.add hg, ⟨C + D, fun c => (abs_add_le _ _).trans (add_le_add (hC c) (hD c))⟩, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with c h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    funext j
    simp only [statGrad, Pi.add_apply]
    ring
  zero_mem' := by
    refine ⟨0, measurable_const, ⟨0, fun c => by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero (Fin 3 → ℝ) 2 μ] with c h
    rw [h]
    funext j
    simp [statGrad]
  smul_mem' := by
    rintro t u ⟨f, hf, ⟨C, hC⟩, hu⟩
    refine ⟨fun c => t * f c, hf.const_mul t, ⟨|t| * C, fun c => ?_⟩, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC c) (abs_nonneg t)
    · filter_upwards [Lp.coeFn_smul t u, hu] with c h1 h2
      rw [h1, Pi.smul_apply, h2]
      funext j
      simp only [statGrad, Pi.smul_apply, smul_eq_mul]
      ring

theorem closure_gradientFields_eq (μ : Measure Cond) :
    closure (gradientFields μ) = ((gradSubmodule μ).topologicalClosure : Set (Lp (Fin 3 → ℝ) 2 μ)) := by
  rw [Submodule.topologicalClosure_coe]
  rfl

variable {μ : Measure Cond} {cstar : ℝ}

theorem zero_mem_closure : (0 : Lp (Fin 3 → ℝ) 2 μ) ∈ closure (gradientFields μ) := by
  rw [closure_gradientFields_eq]
  exact Submodule.zero_mem _

theorem add_mem_closure {u v : Lp (Fin 3 → ℝ) 2 μ} (hu : u ∈ closure (gradientFields μ))
    (hv : v ∈ closure (gradientFields μ)) : u + v ∈ closure (gradientFields μ) := by
  rw [closure_gradientFields_eq] at *
  exact Submodule.add_mem _ hu hv

theorem sub_mem_closure {u v : Lp (Fin 3 → ℝ) 2 μ} (hu : u ∈ closure (gradientFields μ))
    (hv : v ∈ closure (gradientFields μ)) : u - v ∈ closure (gradientFields μ) := by
  rw [closure_gradientFields_eq] at *
  exact Submodule.sub_mem _ hu hv

theorem smul_mem_closure (t : ℝ) {u : Lp (Fin 3 → ℝ) 2 μ} (hu : u ∈ closure (gradientFields μ)) :
    t • u ∈ closure (gradientFields μ) := by
  rw [closure_gradientFields_eq] at *
  exact Submodule.smul_mem _ t hu

/-- The `j`-th component of a field of `L²(μ; ℝ³)`, as an element of `L²(μ)`. -/
noncomputable def comp (j : Fin 3) (u : Lp (Fin 3 → ℝ) 2 μ) : Lp ℝ 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).compLp u

theorem coeFn_comp (j : Fin 3) (u : Lp (Fin 3 → ℝ) 2 μ) :
    (comp j u : Cond → ℝ) =ᵐ[μ] fun c => (u : Cond → Fin 3 → ℝ) c j :=
  ContinuousLinearMap.coeFn_compLp _ u

theorem memLp_comp (j : Fin 3) (u : Lp (Fin 3 → ℝ) 2 μ) :
    MemLp (fun c => (u : Cond → Fin 3 → ℝ) c j) 2 μ :=
  (Lp.memLp (comp j u)).ae_eq (coeFn_comp j u)

theorem integrable_comp [IsFiniteMeasure μ] (j : Fin 3) (u : Lp (Fin 3 → ℝ) 2 μ) :
    Integrable (fun c => (u : Cond → Fin 3 → ℝ) c j) μ :=
  (memLp_comp j u).integrable one_le_two

/-- The pointwise bounds `0 ≤ c_{0,e_j} ≤ ½`, almost surely. -/
def CondBounds (μ : Measure Cond) : Prop :=
  ∀ᵐ c ∂μ, ∀ j : Fin 3, 0 ≤ c 0 j ∧ c 0 j ≤ 1 / 2

theorem integrable_energy [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) :
    Integrable (fun c => ∑ j : Fin 3, c 0 j * (ξ j + (u : Cond → Fin 3 → ℝ) c j) ^ 2) μ := by
  refine integrable_finsetSum _ fun j _ => ?_
  have hsq : Integrable (fun c => (ξ j + (u : Cond → Fin 3 → ℝ) c j) ^ 2) μ :=
    ((memLp_const (ξ j)).add (memLp_comp j u)).integrable_sq
  have hmeas : Measurable fun c : Cond => c 0 j := by fun_prop
  refine hsq.bdd_mul (c := 1 / 2) hmeas.aestronglyMeasurable ?_
  filter_upwards [hc] with c hc
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(hc j).1, (hc j).2]

theorem energy_nonneg (hc : CondBounds μ) (ξ : Fin 3 → ℝ) (u : Cond → Fin 3 → ℝ) : 0 ≤ ahomEnergy μ ξ u := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hc] with c hc
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j).1 (sq_nonneg _)

theorem measurable_translate (z : Site) : Measurable (translate z) := by
  unfold translate
  fun_prop

/-- Under stationarity every field of the closure of the stationary gradients has mean zero in each component. -/
theorem integral_comp_eq_zero [IsProbabilityMeasure μ] (hstat : IsStationary μ) (j : Fin 3)
    {u : Lp (Fin 3 → ℝ) 2 μ} (hu : u ∈ closure (gradientFields μ)) :
    ∫ c, (u : Cond → Fin 3 → ℝ) c j ∂μ = 0 := by
  let m : Lp (Fin 3 → ℝ) 2 μ → ℝ := fun v =>
    inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)) (comp j v)
  have hm : ∀ v, m v = ∫ c, (v : Cond → Fin 3 → ℝ) c j ∂μ := by
    intro v
    simp only [m]
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    exact integral_congr_ae (coeFn_comp j v)
  have hmc : Continuous m :=
    continuous_const.inner ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).compLpL 2 μ).continuous
  have hsub : gradientFields μ ⊆ m ⁻¹' {0} := by
    rintro v ⟨f, hf, ⟨C, hC⟩, hv⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hm]
    have hτ := measurable_translate (coordVec j)
    have hi1 : Integrable (fun c => f (translate (coordVec j) c)) μ :=
      Integrable.of_bound (hf.comp hτ).aestronglyMeasurable C
        (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hC _)
    have hi2 : Integrable f μ :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hC _)
    have hmap : ∫ c, f (translate (coordVec j) c) ∂μ = ∫ c, f c ∂μ := by
      rw [← integral_map hτ.aemeasurable hf.aestronglyMeasurable, hstat]
    calc ∫ c, (v : Cond → Fin 3 → ℝ) c j ∂μ = ∫ c, (f (translate (coordVec j) c) - f c) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hv] with c h
          rw [h]
          rfl
      _ = 0 := by rw [integral_sub hi1 hi2, hmap, sub_self]
  have := closure_minimal hsub (isClosed_singleton.preimage hmc) hu
  rw [Set.mem_preimage, Set.mem_singleton_iff, hm] at this
  exact this

theorem ahomQuad_le (hc : CondBounds μ) (ξ : Fin 3 → ℝ) {u : Lp (Fin 3 → ℝ) 2 μ}
    (hu : u ∈ closure (gradientFields μ)) : ahomQuad μ ξ ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact energy_nonneg hc ξ _⟩ (⟨u, hu⟩ : closure (gradientFields μ))

theorem le_ahomQuad (ξ : Fin 3 → ℝ) {a : ℝ}
    (h : ∀ u ∈ closure (gradientFields μ), a ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ)) : a ≤ ahomQuad μ ξ := by
  have : Nonempty (closure (gradientFields μ)) := ⟨⟨0, zero_mem_closure⟩⟩
  exact le_ciInf fun u => h u u.2

/-- (C3) with `c_* > 0` gives `c_* ≤ c_{0,e_j} ≤ ½` almost surely. -/
theorem cond_bounds (hcs : 0 < cstar) (hell : IsElliptic cstar μ) :
    ∀ᵐ c ∂μ, ∀ j : Fin 3, cstar ≤ c 0 j ∧ c 0 j ≤ 1 / 2 := by
  filter_upwards [hell] with c ⟨h1, h2⟩
  intro j
  refine ⟨h1 0 j, ?_⟩
  have hd := h2 0
  have hle := Finset.single_le_sum (f := fun j' : Fin 3 => c 0 j' + c (0 - coordVec j') j')
    (fun j' _ => by linarith [h1 0 j', h1 (0 - coordVec j') j']) (Finset.mem_univ j)
  simp only [Cond.degree] at hd
  linarith [h1 (0 - coordVec j) j]

theorem condBounds (hcs : 0 < cstar) (hell : IsElliptic cstar μ) : CondBounds μ := by
  filter_upwards [cond_bounds hcs hell] with c h j
  exact ⟨hcs.le.trans (h j).1, (h j).2⟩

theorem le_ahomQuad_of_stationary [IsProbabilityMeasure μ] (hcs : 0 < cstar) (hell : IsElliptic cstar μ)
    (hstat : IsStationary μ) (ξ : Fin 3 → ℝ) : cstar * dotProduct ξ ξ ≤ ahomQuad μ ξ := by
  refine le_ahomQuad ξ fun u hu => ?_
  have hj : ∀ j : Fin 3, ∫ c, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ =
      cstar * (ξ j * ξ j) := by
    intro j
    calc ∫ c, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ
        = ∫ c, (cstar * (ξ j * ξ j) + 2 * cstar * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ := by
          congr 1
          funext c
          ring
      _ = cstar * (ξ j * ξ j) + 2 * cstar * ξ j * ∫ c, (u : Cond → Fin 3 → ℝ) c j ∂μ := by
          rw [integral_add (integrable_const _) ((integrable_comp j u).const_mul _),
            integral_const_mul (2 * cstar * ξ j)]
          simp
      _ = cstar * (ξ j * ξ j) := by rw [integral_comp_eq_zero hstat j hu, mul_zero, add_zero]
  have hintj : ∀ j : Fin 3,
      Integrable (fun c => cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j)) μ := fun j =>
    ((integrable_const _).add ((integrable_comp j u).const_mul (2 * ξ j))).const_mul cstar
  have hint : Integrable (fun c => ∑ j : Fin 3, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j)) μ :=
    integrable_finsetSum _ fun j _ => hintj j
  calc cstar * dotProduct ξ ξ
      = ∫ c, ∑ j : Fin 3, cstar * (ξ j * ξ j + 2 * ξ j * (u : Cond → Fin 3 → ℝ) c j) ∂μ := by
        rw [integral_finsetSum _ fun j _ => hintj j]
        simp only [hj, dotProduct, Finset.mul_sum]
    _ ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) := by
        refine integral_mono_ae hint (integrable_energy (condBounds hcs hell) ξ u) ?_
        filter_upwards [cond_bounds hcs hell] with c hc
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith [mul_le_mul_of_nonneg_right (hc j).1 (sq_nonneg (ξ j + (u : Cond → Fin 3 → ℝ) c j)),
          mul_nonneg hcs.le (sq_nonneg ((u : Cond → Fin 3 → ℝ) c j))]

section Quad

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The quadratic form of a symmetric matrix at `x + y`. -/
theorem quad_add {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y)) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  have hyx : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hyx]
  ring

/-- A symmetric matrix is determined by its quadratic form. -/
theorem eq_of_isSymm_of_quad {A A' : Matrix ι ι ℝ} (hA : A.IsSymm) (hA' : A'.IsSymm)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A' *ᵥ x)) : A = A' := by
  ext i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  rw [quad_add hA, quad_add hA', h (Pi.single i 1), h (Pi.single j 1)] at hij
  have hA'ij : Pi.single i 1 ⬝ᵥ (A' *ᵥ Pi.single j 1) = A' i j := by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  have hAij : Pi.single i 1 ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  linarith

end Quad

end QD.Lib.AhomEnergy
