module

public import QD.Proofs.PHomog.AhomMin
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import QD.Lib.HomogStat

/-!
# Proposition 16.1: the energy (1.3) on the space of the inputs (proof of Proposition 16.1)

"The infimum over `L²(P)` equals the infimum over `L²(μ)`": the inputs `ω = (c, w)` carry Gaussian directions besides the
conductances. For a stationary gradient `U` of the inputs, the divergence-free flux `σ` of the minimizer of (1.3) (a function of
`c` only) is orthogonal to `U`: moving the translation onto `σ` by the invariance of the law of the inputs produces its divergence,
which vanishes. By convexity the energy of `ξ + U` is then at least `ā(ξ)`. Conversely the stationary gradients of `μ` are
stationary gradients of the inputs through `ω ↦ c`, so the minimizer itself is admissible.
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.AhomEnergy

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField QD.Lib.StatLattice

variable {M : ℕ} {μ : Measure Cond} [IsProbabilityMeasure μ]

/-- The law of the inputs is a probability measure. -/
instance inputLaw.instIsProbabilityMeasure : IsProbabilityMeasure (inputLaw μ : Measure (Input M)) := by
  unfold inputLaw
  infer_instance

lemma integral_fst (g : Cond → ℝ) : ∫ ω, g ω.1 ∂(inputLaw μ : Measure (Input M)) = ∫ c, g c ∂μ := by
  rw [inputLaw, integral_fun_fst, probReal_univ, one_smul]

/-! ### The lift of the stationary gradients of `μ` -/

/-- `u ↦ (ω ↦ u(ω.c))`, from `L²(μ; ℝ³)` to `L²(P; ℝ³)`. -/
noncomputable def liftL : Lp (Fin 3 → ℝ) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M)) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.compLpL 2 (inputLaw μ : Measure (Input M))).comp
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp_fst).toContinuousLinearMap

omit [IsProbabilityMeasure μ] in
lemma coeFn_liftL (u : Lp (Fin 3 → ℝ) 2 μ) :
    (fun ω => WithLp.ofLp ((liftL (M := M) u : Input M → EuclideanSpace ℝ (Fin 3)) ω)) =ᵐ[inputLaw μ]
      fun ω => (u : Cond → Fin 3 → ℝ) ω.1 := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (inputLaw μ : Measure (Input M)))
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp_fst u),
    Lp.coeFn_compMeasurePreserving u (mp_fst (M := M) (μ := μ))] with ω h1 h2
  rw [show liftL (M := M) u = ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.compLpL 2
    (inputLaw μ : Measure (Input M))) (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst mp_fst u) from rfl, h1]
  change (EuclideanSpace.equiv (Fin 3) ℝ) ((EuclideanSpace.equiv (Fin 3) ℝ).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact h2

/-- The lift of the closure of the stationary gradients of `μ` lies in the closure of the stationary gradients of the inputs. -/
theorem liftL_mem {u : Lp (Fin 3 → ℝ) 2 μ} (hu : u ∈ gradClosure μ) :
    liftL (M := M) u ∈ stGradClosure (inputLaw μ : Measure (Input M)) := by
  have hmaps : Set.MapsTo (liftL (M := M) (μ := μ)) (gradientFields μ) (stGradients (inputLaw μ)) := by
    rintro v ⟨g, hg, ⟨C, hC⟩, hv⟩
    refine ⟨fun ω => g ω.1, ?_, ?_⟩
    · exact MemLp.of_bound (hg.comp measurable_fst).aestronglyMeasurable C
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
    · filter_upwards [coeFn_liftL (M := M) v, ae_fst (M := M) hv] with ω h1 h2
      refine (WithLp.ofLp_injective 2).eq_iff.1 ?_
      rw [h1, h2]
      rfl
  have h1 := map_mem_closure liftL.continuous ((mem_gradClosure_iff u).1 hu) hmaps
  have h2 := closure_mono (Submodule.subset_span (R := ℝ)) h1
  rw [← Submodule.topologicalClosure_coe] at h2
  exact h2

/-! ### The lower bound -/

variable {cstar : ℝ} (hcb : CondBetween μ cstar) (hcs : 0 < cstar) (hstat : IsStationary μ)
  (hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ))

include hcb hcs hstat hsh in
/-- The flux of the minimizer is orthogonal to the stationary gradients of the inputs. -/
lemma flux_orth_input {ξ : Fin 3 → ℝ} {u : Lp (Fin 3 → ℝ) 2 μ}
    (hu : ∀ v ∈ gradClosure μ, ebil hcb hcs (ξ, u) (0, v) = 0) {f : Input M → ℝ} (hf : MemLp f 2 (inputLaw μ)) :
    ∫ ω, ∑ j, flux ξ u j ω.1 * (f (inputShift (coordVec j) ω) - f ω) ∂(inputLaw μ : Measure (Input M)) = 0 := by
  set P : Measure (Input M) := inputLaw μ with hP
  have hdiv := ae_fst (M := M) (flux_div_free hcb hcs hstat hu)
  have hσ : ∀ j, MemLp (fun ω : Input M => flux ξ u j ω.1) 2 P := fun j =>
    (memLp_flux hcb hcs ξ u j).comp_measurePreserving mp_fst
  have hσT : ∀ j, MemLp (fun ω : Input M => flux ξ u j (translate (-coordVec j) ω.1)) 2 P := fun j =>
    (hσ j).comp_measurePreserving (hsh (-coordVec j))
  have hfT : ∀ j, MemLp (fun ω => f (inputShift (coordVec j) ω)) 2 P := fun j => hf.comp_measurePreserving (hsh _)
  have hi1 : ∀ j, Integrable (fun ω : Input M => flux ξ u j ω.1 * f (inputShift (coordVec j) ω)) P := fun j =>
    (hσ j).integrable_mul (hfT j)
  have hi2 : ∀ j, Integrable (fun ω : Input M => flux ξ u j ω.1 * f ω) P := fun j => (hσ j).integrable_mul hf
  have hi3 : ∀ j, Integrable (fun ω : Input M => flux ξ u j (translate (-coordVec j) ω.1) * f ω) P := fun j =>
    (hσT j).integrable_mul hf
  have hmove : ∀ j, ∫ ω, flux ξ u j ω.1 * f (inputShift (coordVec j) ω) ∂P =
      ∫ ω, flux ξ u j (translate (-coordVec j) ω.1) * f ω ∂P := by
    intro j
    rw [← (hsh (-coordVec j)).integral_comp (shiftEquiv (-coordVec j)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change flux ξ u j (translate (-coordVec j) ω.1) * f (inputShift (coordVec j) (inputShift (-coordVec j) ω)) = _
    rw [shift_shift, neg_add_cancel, shift_zero]
  have hsplit : ∀ j ∈ Finset.univ, Integrable
      (fun ω : Input M => flux ξ u j ω.1 * f (inputShift (coordVec j) ω) - flux ξ u j ω.1 * f ω) P :=
    fun j _ => (hi1 j).sub (hi2 j)
  simp only [mul_sub]
  rw [integral_finsetSum _ hsplit]
  simp only [fun j => integral_sub (hi1 j) (hi2 j), hmove]
  have hsplit' : ∀ j ∈ Finset.univ, Integrable
      (fun ω : Input M => flux ξ u j (translate (-coordVec j) ω.1) * f ω - flux ξ u j ω.1 * f ω) P :=
    fun j _ => (hi3 j).sub (hi2 j)
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (hi3 j) (hi2 j)).symm, ← integral_finsetSum _ hsplit']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hdiv] with ω h
  change ∑ j, (flux ξ u j (translate (-coordVec j) ω.1) * f ω - flux ξ u j ω.1 * f ω) = 0
  have h' : ∑ j, (flux ξ u j (translate (-coordVec j) ω.1) - flux ξ u j ω.1) = 0 := h
  rw [show ∑ j, (flux ξ u j (translate (-coordVec j) ω.1) * f ω - flux ξ u j ω.1 * f ω) =
      (∑ j, (flux ξ u j (translate (-coordVec j) ω.1) - flux ξ u j ω.1)) * f ω by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm, h', zero_mul]

end QD.PHomog
