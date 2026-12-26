module

public import QD.Proofs.FollmerDrift.PathLaw
public import QD.Proofs.FollmerDrift.FoellmerInnovationBrownian
public import QD.Proofs.FollmerDrift.FollmerEnergy

/-!
# Girsanov for the endpoint tilt, along the increments after `t`

For `t < T` and a start `(x, w)` with `h(t, x, w) > 0`, Föllmer's theorem for the endpoint density
`f = 1_K(x, w + √(T - t) ·) / h(t, x, w)` (`QD.FollmerDrift.Lit.Foellmer.isBrownianMotion_innovationPath`)
is transported to the drift `b` (`driftK`) along a rescaled path: the time integral of `b` over
`[t, t + r (T - t)]` is `√(T - t)` times the prefix integral of the heat drift of `f`
(`integral_pathDrift`). With the increments after `T` glued on (`glue`), the compensated increments
`Ψ = glue - ∫ b` satisfy, for `e ↦ 1_K(x, w + √(T - t) e)` the endpoint weight and every measurable `S`,
`𝔼 [1_K · 1_S(Ψ)] = h(t, x, w) · ℙ(glue ∈ S)` (`lintegral_tilt`).

`ae_memLp_two_driftProcess` is adapted from an earlier formalization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
  QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer QD.FollmerDrift.Lit.Foellmer
open scoped NNReal ENNReal

namespace QD.FollmerDrift

/-- The drift is square integrable in time for almost every tilted path. -/
theorem ae_memLp_two_driftProcess {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(endpointTilt ι f), MemLp (driftProcess f hf w) 2 (volume : Measure unitInterval) := by
  have hβ := measurable_driftProcess hf
  have henergy : Measurable (fun w : WienerPath ι =>
      ∫⁻ t, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2) ∂(volume : Measure unitInterval)) :=
    (ENNReal.measurable_ofReal.comp (hβ.norm.pow_const 2)).lintegral_prod_right'
  filter_upwards [ae_lt_top henergy (lintegral_lintegral_sq_driftProcess_lt_top hf).ne] with w hw
  exact memLp_two_of_lintegral_norm_sq_lt_top
    (hβ.comp measurable_prodMk_left).aestronglyMeasurable hw

/-- The projection of `ℝ` onto `[0, 1]`. -/
noncomputable def projI (x : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one x

lemma coe_projI_of_mem {ρ : ℝ} (h : ρ ∈ Set.Icc (0 : ℝ) 1) : ((projI ρ : unitInterval) : ℝ) = ρ := by
  rw [projI, Set.projIcc_of_mem _ h]

@[simp] lemma projI_coe (r : unitInterval) : projI r = r := Set.projIcc_val zero_le_one r

lemma continuous_projI : Continuous projI :=
  (continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one))

/-- A prefix integral on `[0, 1]` as an interval integral on `ℝ`. -/
lemma setIntegral_Iic_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : unitInterval → E) (r : unitInterval) :
    ∫ s in Set.Iic r, β s = ∫ x in (0 : ℝ)..r, β (projI x) := by
  rw [intervalIntegral.integral_of_le r.2.1, ← integral_Icc_eq_integral_Ioc]
  have h := unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe (fun x => β (projI x)) (Set.Icc 0 (r : ℝ))
  have hpre : ((↑) : unitInterval → ℝ) ⁻¹' Set.Icc 0 (r : ℝ) = Set.Iic r := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_Iic, x.2.1, true_and]
    rfl
  rw [hpre, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc_right r.2.2)] at h
  simpa only [projI_coe] using h

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] {K : Set (α × (κ → ℝ))} {T t : ℝ≥0}

/-- The drift `b` along a path `γ` on `[0, 1]` started from `(t, w)`:
`s ↦ b(s, x, w + √(T - t) γ((s - t) / (T - t)))`. -/
noncomputable def pathDrift (K : Set (α × (κ → ℝ))) (T t : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ)
    (γ : WienerPath κ) (s : ℝ) : EuclideanSpace ℝ κ :=
  driftK K T s.toNNReal x (w + Real.sqrt ((T : ℝ) - t) • γ (projI ((s - t) / ((T : ℝ) - t))))

lemma pathDrift_eq (hK : MeasurableSet K) (htT : t < T) {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) (γ : WienerPath κ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    pathDrift K T t x w γ (t + ((T : ℝ) - t) * ρ) = (Real.sqrt ((T : ℝ) - t))⁻¹ •
      driftProcess (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ (projI ρ) := by
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  have hmem : ρ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hρ
  have hs : projI ρ ∈ Set.Ioo (0 : unitInterval) 1 := by
    rw [mem_unitInterval_Ioo_iff, coe_projI_of_mem hmem]
    exact hρ
  rw [driftProcess_of_mem _ γ hs, heatDrift_endDensity hK htT h0 hs, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hτ).ne', one_smul, pathDrift]
  have h1 : ((t : ℝ) + ((T : ℝ) - t) * ρ - t) / ((T : ℝ) - t) = ρ := by
    field_simp
    ring
  have h2 : ((t : ℝ) + ((T : ℝ) - t) * ρ).toNNReal = timeAt t T (projI ρ) := by
    apply NNReal.eq
    rw [coe_timeAt htT.le, coe_projI_of_mem hmem]
    exact (Real.coe_toNNReal _ (add_nonneg t.2 (mul_nonneg hτ.le hρ.1.le))).trans (by simp only [NNReal.val_eq_coe]; ring)
  rw [h1, h2]

/-- **The time integral of the drift along a rescaled path:**
`∫_t^{t + (T - t) r} b_i = √(T - t) (∫_{[0, r]} β^f)_i`. -/
lemma integral_pathDrift (hK : MeasurableSet K) (htT : t < T) {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) {γ : WienerPath κ}
    (hint : Integrable (driftProcess (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ))
    (r : unitInterval) (i : κ) :
    ∫ s in (t : ℝ)..t + ((T : ℝ) - t) * r, pathDrift K T t x w γ s i =
      Real.sqrt ((T : ℝ) - t) * (∫ ρ in Set.Iic r,
        driftProcess (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ ρ) i := by
  set dp := driftProcess (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  have hsub : ∫ s in (t : ℝ)..t + ((T : ℝ) - t) * r, pathDrift K T t x w γ s i =
      ((T : ℝ) - t) • ∫ ρ in (0 : ℝ)..r, pathDrift K T t x w γ (t + ((T : ℝ) - t) * ρ) i := by
    have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := (r : ℝ))
      (fun s => pathDrift K T t x w γ s i) ((T : ℝ) - t) (t : ℝ)
    rw [mul_zero, add_zero] at this
    exact this.symm
  have hne : ∀ᵐ ρ : ℝ, ρ ≠ 1 := by
    simp [ae_iff, measure_singleton]
  have hcongr : ∫ ρ in (0 : ℝ)..r, pathDrift K T t x w γ (t + ((T : ℝ) - t) * ρ) i =
      ∫ ρ in (0 : ℝ)..r, (Real.sqrt ((T : ℝ) - t))⁻¹ * dp (projI ρ) i := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with ρ hρ1 hρ
    rw [Set.uIoc_of_le r.2.1] at hρ
    have hρ' : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, lt_of_le_of_ne (hρ.2.trans r.2.2) hρ1⟩
    rw [pathDrift_eq hK htT h0 γ hρ']
    rfl
  have hcoord : ∫ ρ in (0 : ℝ)..r, dp (projI ρ) i = (∫ ρ in Set.Iic r, dp ρ) i := by
    rw [← setIntegral_Iic_unit (fun ρ => dp ρ i) r]
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint.integrableOn (s := Set.Iic r))
    simpa using this
  rw [hsub, hcongr, intervalIntegral.integral_const_mul, hcoord, smul_eq_mul]
  have hcc : (T : ℝ) - t = Real.sqrt ((T : ℝ) - t) * Real.sqrt ((T : ℝ) - t) :=
    (Real.mul_self_sqrt hτ.le).symm
  have hsq : Real.sqrt ((T : ℝ) - t) ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  generalize Real.sqrt ((T : ℝ) - t) = c at hcc hsq ⊢
  rw [hcc]
  field_simp

end QD.FollmerDrift
