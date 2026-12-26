module

public import QD.Proofs.PHomog.AhomLift

/-!
# Proposition 16.1: `ā(ξ)` as an infimum over the stationary gradients of the inputs (proof of Proposition 16.1)

"The infimum over `L²(P)` equals the infimum over `L²(μ)`": for every `U` in the closure of the stationary gradients of the inputs,
`𝔼[∑_j c_{0,e_j}(ξ_j + U_j)²] ≥ ā(ξ)` (convexity and the orthogonality of the divergence-free flux of the minimizer), and the lifted
minimizer attains `ā(ξ)`.
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.AhomEnergy

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField QD.Lib.StatLattice

variable {M : ℕ} {μ : Measure Cond} [IsProbabilityMeasure μ] {cstar : ℝ} (hcb : CondBetween μ cstar) (hcs : 0 < cstar)
  (hstat : IsStationary μ)
  (hsh : ∀ z, MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ))

/-- The energy density `∑_j c_{0,e_j}(ξ_j + U_j)²` of a field of the inputs. -/
noncomputable def inputEnergy (ξ : Fin 3 → ℝ) (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M)))
    (ω : Input M) : ℝ :=
  ∑ j, ω.1 0 j * (ξ j + WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2

include hcb hcs in
lemma integrable_inputEnergy (ξ : Fin 3 → ℝ) (U : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))) :
    Integrable (inputEnergy ξ U) (inputLaw μ) := by
  have hb := ae_fst (M := M) hcb
  refine integrable_finsetSum _ fun j _ => ?_
  have hsq := ((memLp_const (ξ j)).add (memLp_coord U j)).integrable_sq
  refine (hsq.bdd_mul (c := 1 / 2) ((measurable_coef j).comp measurable_fst).aestronglyMeasurable ?_)
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(hω j).1, (hω j).2]

include hcb hcs hstat hsh in
/-- The flux of the minimizer is orthogonal to the closure of the stationary gradients of the inputs. -/
lemma flux_orth_closure {ξ : Fin 3 → ℝ} {u : Lp (Fin 3 → ℝ) 2 μ}
    (hu : ∀ v ∈ gradClosure μ, ebil hcb hcs (ξ, u) (0, v) = 0)
    {U : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))} (hU : U ∈ stGradClosure (inputLaw μ)) :
    ∫ ω, ∑ j, flux ξ u j ω.1 * WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j
      ∂(inputLaw μ : Measure (Input M)) = 0 := by
  set P : Measure (Input M) := inputLaw μ with hP
  have hσ : ∀ j, MemLp (fun ω : Input M => flux ξ u j ω.1) 2 P := fun j =>
    (memLp_flux hcb hcs ξ u j).comp_measurePreserving mp_fst
  let L : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →L[ℝ] ℝ :=
    ∑ j, (innerSL ℝ (hσ j).toLp).comp ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 P)
  have hL : ∀ V : Lp (EuclideanSpace ℝ (Fin 3)) 2 P,
      L V = ∫ ω, ∑ j, flux ξ u j ω.1 * WithLp.ofLp ((V : Input M → EuclideanSpace ℝ (Fin 3)) ω) j ∂P := by
    intro V
    have hi : ∀ j ∈ Finset.univ, Integrable
        (fun ω => flux ξ u j ω.1 * WithLp.ofLp ((V : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) P :=
      fun j _ => (hσ j).integrable_mul (memLp_coord V j)
    rw [integral_finsetSum _ hi]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hσ j).coeFn_toLp, ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P)
      (EuclideanSpace.proj (𝕜 := ℝ) j) V] with ω h1 h2
    rw [h2, h1, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have hle : stGradClosure P ≤ LinearMap.ker (L : Lp (EuclideanSpace ℝ (Fin 3)) 2 P →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) L.isClosed_ker
    rintro V ⟨f, hf, hV⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, ← flux_orth_input hcb hcs hstat hsh hu hf]
    refine integral_congr_ae ?_
    filter_upwards [hV] with ω h
    rw [h]
  have := LinearMap.mem_ker.1 (hle hU)
  rwa [ContinuousLinearMap.coe_coe, hL] at this

include hcb hcs hstat hsh in
/-- **`ā(ξ)` is at most the energy of `ξ + U` for every `U` in the closure of the stationary gradients of the inputs.** -/
theorem ahomQuad_le_input (ξ : Fin 3 → ℝ) {U : Lp (EuclideanSpace ℝ (Fin 3)) 2 (inputLaw μ : Measure (Input M))}
    (hU : U ∈ stGradClosure (inputLaw μ)) : ahomQuad μ ξ ≤ ∫ ω, inputEnergy ξ U ω ∂(inputLaw μ : Measure (Input M)) := by
  obtain ⟨u, hu, hq, hcrit⟩ := exists_ahom_min hcb hcs (μ := μ) ξ
  have hσ : ∀ j, MemLp (fun ω : Input M => flux ξ u j ω.1) 2 (inputLaw μ : Measure (Input M)) := fun j =>
    (memLp_flux hcb hcs ξ u j).comp_measurePreserving mp_fst
  set U' : Input M → Fin 3 → ℝ := fun ω j => WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j with hU'
  -- the three integrals
  have hA : Integrable (fun ω : Input M => ∑ j, ω.1 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j *
      ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j) (inputLaw μ : Measure (Input M)) :=
    mp_fst.integrable_comp_of_integrable (integrable_term hcb hcs (ξ, u) (ξ, u))
  have hB : Integrable (fun ω => ∑ j, flux ξ u j ω.1 * U' ω j) (inputLaw μ : Measure (Input M)) :=
    integrable_finsetSum _ fun j _ => (hσ j).integrable_mul (memLp_coord U j)
  have hC : Integrable (fun ω : Input M => ∑ j, flux ξ u j ω.1 * (u : Cond → Fin 3 → ℝ) ω.1 j) (inputLaw μ : Measure (Input M)) :=
    integrable_finsetSum _ fun j _ => (hσ j).integrable_mul ((memLp_comp j u).comp_measurePreserving mp_fst)
  have eA : ∫ ω, ∑ j, ω.1 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j *
      ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j ∂(inputLaw μ : Measure (Input M)) = ahomQuad μ ξ := by
    rw [integral_fst (fun c => ∑ j, c 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) c j *
      ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) c j), hq]
    rfl
  have eB : ∫ ω, ∑ j, flux ξ u j ω.1 * U' ω j ∂(inputLaw μ : Measure (Input M)) = 0 := flux_orth_closure hcb hcs hstat hsh hcrit hU
  have eC : ∫ ω, ∑ j, flux ξ u j ω.1 * (u : Cond → Fin 3 → ℝ) ω.1 j ∂(inputLaw μ : Measure (Input M)) = 0 := by
    rw [integral_fst (fun c => ∑ j, flux ξ u j c * (u : Cond → Fin 3 → ℝ) c j), ← hcrit u hu, ebil_apply]
    refine integral_congr_ae (ae_of_all _ fun c => Finset.sum_congr rfl fun j _ => ?_)
    simp only [flux, ef, Pi.zero_apply, zero_add]
  have hAB : Integrable (fun ω : Input M => ∑ j, ω.1 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j *
      ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j + 2 * ∑ j, flux ξ u j ω.1 * U' ω j)
      (inputLaw μ : Measure (Input M)) := hA.add (hB.const_mul 2)
  have hC2 : Integrable (fun ω : Input M => 2 * ∑ j, flux ξ u j ω.1 * (u : Cond → Fin 3 → ℝ) ω.1 j)
      (inputLaw μ : Measure (Input M)) := hC.const_mul 2
  have hG : Integrable (fun ω : Input M => ∑ j, ω.1 0 j * ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j *
      ef ((ξ, u) : (Fin 3 → ℝ) × Lp (Fin 3 → ℝ) 2 μ) ω.1 j + 2 * ∑ j, flux ξ u j ω.1 * U' ω j -
      2 * ∑ j, flux ξ u j ω.1 * (u : Cond → Fin 3 → ℝ) ω.1 j) (inputLaw μ : Measure (Input M)) := hAB.sub hC2
  have hle := integral_mono_ae hG (integrable_inputEnergy hcb hcs ξ U) (by
    filter_upwards [ae_fst (M := M) hcb] with ω hω
    simp only [inputEnergy, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc0 : 0 ≤ ω.1 0 j := hcs.le.trans (hω j).1
    have := mul_nonneg hc0 (sq_nonneg (U' ω j - (u : Cond → Fin 3 → ℝ) ω.1 j))
    simp only [flux, ef, hU'] at this ⊢
    nlinarith [this])
  rw [integral_sub hAB hC2, integral_add hA (hB.const_mul 2), integral_const_mul,
    integral_const_mul, eA, eB, eC] at hle
  linarith

include hcb hcs in
/-- **The lifted minimizer attains `ā(ξ)`,** and its field `ξ + U` has square norm at most `ā(ξ)/c_*`. -/
theorem exists_input_min (ξ : Fin 3 → ℝ) : ∃ U ∈ stGradClosure (inputLaw μ : Measure (Input M)),
    ∫ ω, inputEnergy ξ U ω ∂(inputLaw μ : Measure (Input M)) = ahomQuad μ ξ ∧
    ∫ ω, ∑ j, (ξ j + WithLp.ofLp ((U : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2
      ∂(inputLaw μ : Measure (Input M)) ≤ ahomQuad μ ξ / cstar := by
  obtain ⟨u, hu, hq, -⟩ := exists_ahom_min hcb hcs (μ := μ) ξ
  refine ⟨liftL u, liftL_mem hu, ?_, ?_⟩
  · rw [hq, ebil_apply, ← integral_fst (M := M)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_liftL (M := M) u] with ω h
    refine Finset.sum_congr rfl fun j _ => ?_
    have h' := congrFun h j
    simp only [ef, h']
    ring
  · have hsq : Integrable (fun c => ∑ j, (ξ j + (u : Cond → Fin 3 → ℝ) c j) ^ 2) μ :=
      integrable_finsetSum _ fun j _ => ((memLp_const (ξ j)).add (memLp_comp j u)).integrable_sq
    have e1 : ∫ ω, ∑ j, (ξ j + WithLp.ofLp ((liftL (M := M) u : Input M → EuclideanSpace ℝ (Fin 3)) ω) j) ^ 2
        ∂(inputLaw μ : Measure (Input M)) = ∫ c, ∑ j, (ξ j + (u : Cond → Fin 3 → ℝ) c j) ^ 2 ∂μ := by
      rw [← integral_fst (M := M)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_liftL (M := M) u] with ω h
      refine Finset.sum_congr rfl fun j _ => ?_
      have h' := congrFun h j
      rw [h']
    rw [e1, le_div_iff₀ hcs, hq, ebil_apply, ← integral_mul_const]
    refine integral_mono_ae (hsq.mul_const _) (integrable_term hcb hcs (ξ, u) (ξ, u)) ?_
    filter_upwards [hcb] with c hc
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [ef]
    nlinarith [(hc j).1, sq_nonneg (ξ j + (u : Cond → Fin 3 → ℝ) c j)]

end QD.PHomog
