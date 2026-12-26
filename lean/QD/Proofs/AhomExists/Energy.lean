module

public import QD.Defs.Model.Homogenized
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The energy of (1.3) on the closure of the stationary gradients

* `gradSubmodule μ`: the stationary gradients form a submodule of `L²(μ; ℝ³)`; its closure is the closure of
  `gradientFields μ`, so that closure is stable under `+`, `-` and scalars.
* `integrable_energy`, `energy_par`, `energy_smul`, `energy_nonneg`: the energy is a finite, nonnegative, jointly quadratic
  function of `(ξ, u)` when `0 ≤ c_{0,e_j} ≤ ½` almost surely.
* `integral_comp_eq_zero`: under stationarity every field of the closure has mean zero, componentwise.
* `ahomQuad_smul`, `ahomQuad_par`: the infimum `ahomQuad μ` is `2`-homogeneous and satisfies the parallelogram law.
-/

@[expose] public section

open MeasureTheory

namespace QD.AhomExists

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

variable {μ : Measure Cond}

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

theorem energy_smul (t : ℝ) (ξ : Fin 3 → ℝ) (u : Lp (Fin 3 → ℝ) 2 μ) :
    ahomEnergy μ (t • ξ) ((t • u : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) =
      t ^ 2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) := by
  unfold ahomEnergy
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul t u] with c h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem energy_par [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) (u v : Lp (Fin 3 → ℝ) 2 μ) :
    ahomEnergy μ (ξ + η) ((u + v : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) +
        ahomEnergy μ (ξ - η) ((u - v : Lp (Fin 3 → ℝ) 2 μ) : Cond → Fin 3 → ℝ) =
      2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
  unfold ahomEnergy
  rw [← integral_add (integrable_energy hc _ _) (integrable_energy hc _ _), ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((integrable_energy hc _ _).const_mul _)
      ((integrable_energy hc _ _).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v] with c h1 h2
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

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

/-! ### The infimum `ahomQuad` -/

theorem ahomQuad_le (hc : CondBounds μ) (ξ : Fin 3 → ℝ) {u : Lp (Fin 3 → ℝ) 2 μ}
    (hu : u ∈ closure (gradientFields μ)) : ahomQuad μ ξ ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact energy_nonneg hc ξ _⟩ (⟨u, hu⟩ : closure (gradientFields μ))

theorem le_ahomQuad (ξ : Fin 3 → ℝ) {a : ℝ}
    (h : ∀ u ∈ closure (gradientFields μ), a ≤ ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ)) : a ≤ ahomQuad μ ξ := by
  have : Nonempty (closure (gradientFields μ)) := ⟨⟨0, zero_mem_closure⟩⟩
  exact le_ciInf fun u => h u u.2

theorem ahomQuad_nonneg (hc : CondBounds μ) (ξ : Fin 3 → ℝ) : 0 ≤ ahomQuad μ ξ :=
  le_ahomQuad ξ fun _ _ => energy_nonneg hc ξ _

theorem ahomQuad_smul_le (hc : CondBounds μ) (t : ℝ) (ξ : Fin 3 → ℝ) : ahomQuad μ (t • ξ) ≤ t ^ 2 * ahomQuad μ ξ := by
  have : Nonempty (closure (gradientFields μ)) := ⟨⟨0, zero_mem_closure⟩⟩
  conv_rhs => rw [ahomQuad, Real.mul_iInf_of_nonneg (sq_nonneg t)]
  refine le_ciInf fun u => ?_
  rw [← energy_smul]
  exact ahomQuad_le hc _ (smul_mem_closure t u.2)

theorem ahomQuad_smul (hc : CondBounds μ) (t : ℝ) (ξ : Fin 3 → ℝ) : ahomQuad μ (t • ξ) = t ^ 2 * ahomQuad μ ξ := by
  refine le_antisymm (ahomQuad_smul_le hc t ξ) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_pow two_ne_zero, zero_mul]
    exact ahomQuad_nonneg hc _
  · have h := ahomQuad_smul_le hc t⁻¹ (t • ξ)
    rw [inv_smul_smul₀ ht] at h
    have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul] at h2

theorem ahomQuad_par_le [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) :
    ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤ 2 * ahomQuad μ ξ + 2 * ahomQuad μ η := by
  have h1 : ∀ u ∈ closure (gradientFields μ), ∀ v ∈ closure (gradientFields μ),
      ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤
        2 * ahomEnergy μ ξ (u : Cond → Fin 3 → ℝ) + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
    intro u hu v hv
    rw [← energy_par hc]
    exact add_le_add (ahomQuad_le hc _ (add_mem_closure hu hv)) (ahomQuad_le hc _ (sub_mem_closure hu hv))
  have h2 : ∀ v ∈ closure (gradientFields μ), ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) ≤
      2 * ahomQuad μ ξ + 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ) := by
    intro v hv
    have : (ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) - 2 * ahomEnergy μ η (v : Cond → Fin 3 → ℝ)) / 2 ≤
        ahomQuad μ ξ :=
      le_ahomQuad ξ fun u hu => by linarith [h1 u hu v hv]
    linarith
  have : (ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) - 2 * ahomQuad μ ξ) / 2 ≤ ahomQuad μ η :=
    le_ahomQuad η fun v hv => by linarith [h2 v hv]
  linarith

theorem ahomQuad_par [IsFiniteMeasure μ] (hc : CondBounds μ) (ξ η : Fin 3 → ℝ) :
    ahomQuad μ (ξ + η) + ahomQuad μ (ξ - η) = 2 * ahomQuad μ ξ + 2 * ahomQuad μ η := by
  refine le_antisymm (ahomQuad_par_le hc ξ η) ?_
  have h := ahomQuad_par_le hc (ξ + η) (ξ - η)
  rw [show ξ + η + (ξ - η) = (2 : ℝ) • ξ by rw [two_smul]; abel,
    show ξ + η - (ξ - η) = (2 : ℝ) • η by rw [two_smul]; abel, ahomQuad_smul hc, ahomQuad_smul hc] at h
  linarith

end QD.AhomExists
