module

public import QD.Proofs.ItoIntegralExists.SimpleInt

/-!
# Orthogonality relations for the uniqueness of the Itô integral

If `M`, `R = M N - C` are martingales (`M`, `N` in `L²`), then for a bounded `ℱ_c`-measurable `ξ` and `c ≤ d`,
`E[M_t ξ (N_{t∧d} - N_{t∧c})] = E[ξ (C_{t∧d} - C_{t∧c})]`; summed over cells this computes `E[M_t S_t]` for an elementary integral
`S` against `N`. Also two `L²` facts: passing `E[D K_j] = 0` to `L²` limits, and `E[M²] = E[J²]`, `E[(M - J) J] = 0` imply `M = J`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem integrable_bdd_mul' {ξ X : Ω → ℝ} (hξ : AEStronglyMeasurable ξ P) {K : ℝ} (hK : ∀ ω, |ξ ω| ≤ K)
    (hX : Integrable X P) : Integrable (fun ω ↦ ξ ω * X ω) P :=
  hX.bdd_mul hξ (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hK ω)

theorem integral_mul_N_eq [IsFiniteMeasure P] {M N C R : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hN : StronglyAdapted ℱ N) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hR : Martingale R ℱ P) (hRC : ∀ t, R t =ᵐ[P] fun ω ↦ M t ω * N t ω - C t ω)
    {c a t : ℝ≥0} (hca : c ≤ a) (hat : a ≤ t) {ξ : Ω → ℝ} (hξ : @StronglyMeasurable Ω ℝ _ (ℱ c) ξ) {K : ℝ}
    (hK : ∀ ω, |ξ ω| ≤ K) :
    ∫ ω, M t ω * (ξ ω * N a ω) ∂P = ∫ ω, ξ ω * C a ω ∂P + ∫ ω, ξ ω * R c ω ∂P := by
  have hξm : AEStronglyMeasurable ξ P := (hξ.mono (ℱ.le c)).aestronglyMeasurable
  have hξN : MemLp (fun ω ↦ ξ ω * N a ω) 2 P := memLp_bdd_mul hξm hK (hN2 a)
  have h1 : ∫ ω, M t ω * (ξ ω * N a ω) ∂P = ∫ ω, (ξ ω * N a ω) * M a ω ∂P := by
    simp_rw [mul_comm (M t _)]
    exact integral_mul_eq_of_martingale hM hat ((hξ.mono (ℱ.mono hca)).mul (hN a))
      (hξN.integrable_mul (hM2 t))
  have hCint : Integrable (fun ω ↦ M a ω * N a ω - R a ω) P :=
    ((hM2 a).integrable_mul (hN2 a)).sub (hR.integrable a)
  have h2 : (fun ω ↦ (ξ ω * N a ω) * M a ω) =ᵐ[P] fun ω ↦ ξ ω * R a ω + ξ ω * C a ω := by
    filter_upwards [hRC a] with ω h
    rw [h]
    ring
  have h3 : ∫ ω, ξ ω * R a ω ∂P = ∫ ω, ξ ω * R c ω ∂P :=
    integral_mul_eq_of_martingale hR hca hξ (integrable_bdd_mul' hξm hK (hR.integrable a))
  have hCa : Integrable (fun ω ↦ ξ ω * C a ω) P := by
    refine (integrable_bdd_mul' hξm hK hCint).congr ?_
    filter_upwards [hRC a] with ω h
    simp [h]
  rw [h1, integral_congr_ae h2, integral_add (integrable_bdd_mul' hξm hK (hR.integrable a)) hCa, h3, add_comm]

theorem integrable_mul_C [IsFiniteMeasure P] {M N C R : ℝ≥0 → Ω → ℝ}
    (hM2 : ∀ t, MemLp (M t) 2 P) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hR : Martingale R ℱ P) (hRC : ∀ t, R t =ᵐ[P] fun ω ↦ M t ω * N t ω - C t ω) {ξ : Ω → ℝ}
    (hξm : AEStronglyMeasurable ξ P) {K : ℝ} (hK : ∀ ω, |ξ ω| ≤ K) (a : ℝ≥0) :
    Integrable (fun ω ↦ ξ ω * C a ω) P := by
  refine (integrable_bdd_mul' hξm hK (((hM2 a).integrable_mul (hN2 a)).sub (hR.integrable a))).congr ?_
  filter_upwards [hRC a] with ω h
  simp [h]

/-- The orthogonality relation on one cell. -/
theorem integral_orth_cell [IsFiniteMeasure P] {M N C R : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hN : StronglyAdapted ℱ N) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hR : Martingale R ℱ P) (hRC : ∀ t, R t =ᵐ[P] fun ω ↦ M t ω * N t ω - C t ω)
    {c d : ℝ≥0} (hcd : c ≤ d) {ξ : Ω → ℝ} (hξ : @StronglyMeasurable Ω ℝ _ (ℱ c) ξ) {K : ℝ} (hK : ∀ ω, |ξ ω| ≤ K)
    (t : ℝ≥0) :
    ∫ ω, M t ω * (ξ ω * (N (min t d) ω - N (min t c) ω)) ∂P =
      ∫ ω, ξ ω * (C (min t d) ω - C (min t c) ω) ∂P := by
  have hξm : AEStronglyMeasurable ξ P := (hξ.mono (ℱ.le c)).aestronglyMeasurable
  rcases lt_or_ge t c with htc | hct
  · have e1 : min t d = t := min_eq_left (htc.le.trans hcd)
    have e2 : min t c = t := min_eq_left htc.le
    simp [e1, e2]
  · have e2 : min t c = c := min_eq_right hct
    rw [e2]
    have hi : ∀ a, Integrable (fun ω ↦ M t ω * (ξ ω * N a ω)) P := fun a ↦
      (hM2 t).integrable_mul (memLp_bdd_mul hξm hK (hN2 a))
    have hsplit : ∀ (X : ℝ≥0 → Ω → ℝ), (fun ω ↦ M t ω * (ξ ω * (X (min t d) ω - X c ω))) =
        fun ω ↦ M t ω * (ξ ω * X (min t d) ω) - M t ω * (ξ ω * X c ω) := fun X ↦ by
      funext ω; ring
    have hsplit' : (fun ω ↦ ξ ω * (C (min t d) ω - C c ω)) =
        fun ω ↦ ξ ω * C (min t d) ω - ξ ω * C c ω := by
      funext ω; ring
    rw [hsplit, hsplit', integral_sub (hi _) (hi _),
      integral_sub (integrable_mul_C hM2 hN2 hR hRC hξm hK _) (integrable_mul_C hM2 hN2 hR hRC hξm hK _),
      integral_mul_N_eq hM hM2 hN hN2 hR hRC (le_min hct hcd) (min_le_left _ _) hξ hK,
      integral_mul_N_eq hM hM2 hN hN2 hR hRC le_rfl hct hξ hK]
    ring

/-- The orthogonality relation for an elementary integral. -/
theorem integral_orth_cellInt [Fintype κ] [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} {N C R : κ → ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P) (hN : ∀ i, StronglyAdapted ℱ (N i))
    (hN2 : ∀ i t, MemLp (N i t) 2 P) (hR : ∀ i, Martingale (R i) ℱ P)
    (hRC : ∀ i t, R i t =ᵐ[P] fun ω ↦ M t ω * N i t ω - C i t ω)
    {g : ℕ → ℝ≥0} (hg : Monotone g) (n : ℕ) {ξ : ℕ → κ → Ω → ℝ} (hξ : IsCellCoeff ℱ g ξ) (t : ℝ≥0) :
    ∫ ω, M t ω * cellInt g n ξ N t ω ∂P =
      ∫ ω, ∑ k ∈ Finset.range n, ∑ i, ξ k i ω * (C i (min t (g (k + 1))) ω - C i (min t (g k)) ω) ∂P := by
  obtain ⟨K, hK⟩ := hξ.2
  have hξm : ∀ k i, AEStronglyMeasurable (ξ k i) P := fun k i ↦
    ((hξ.1 k i).mono (ℱ.le _) le_rfl).aestronglyMeasurable
  have hi1 : ∀ k i, Integrable (fun ω ↦ M t ω * (ξ k i ω *
      (N i (min t (g (k + 1))) ω - N i (min t (g k)) ω))) P := fun k i ↦
    (hM2 t).integrable_mul (memLp_bdd_mul (hξm k i) (hK k i) ((hN2 i _).sub (hN2 i _)))
  have hi2 : ∀ k i, Integrable (fun ω ↦ ξ k i ω * (C i (min t (g (k + 1))) ω - C i (min t (g k)) ω)) P :=
    fun k i ↦ by
      have := (integrable_mul_C hM2 (hN2 i) (hR i) (hRC i) (hξm k i) (hK k i) (min t (g (k + 1)))).sub
        (integrable_mul_C hM2 (hN2 i) (hR i) (hRC i) (hξm k i) (hK k i) (min t (g k)))
      refine this.congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.sub_apply]
      ring
  have e1 : (fun ω ↦ M t ω * cellInt g n ξ N t ω) = fun ω ↦ ∑ k ∈ Finset.range n, ∑ i,
      M t ω * (ξ k i ω * (N i (min t (g (k + 1))) ω - N i (min t (g k)) ω)) := by
    funext ω
    simp only [cellInt, Finset.mul_sum]
  rw [e1, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hi1 k i,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hi2 k i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hi1 k i, integral_finsetSum _ fun i _ ↦ hi2 k i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := integral_orth_cell hM hM2 (hN i) (hN2 i) (hR i) (hRC i) (hg (Nat.le_succ k))
    ((hξ.1 k i).stronglyMeasurable) (hK k i) t
  exact this

/-- The sum of cell increments of `C = ∫ β` is the time integral of the step process against `β`. -/
theorem sum_cells_eq_integral [Fintype κ] {m n : ℕ} {ξ : ℕ → κ → Ω → ℝ} (hξ : ∀ k, n ≤ k → ∀ i ω, ξ k i ω = 0)
    {K : ℝ} (hK : ∀ k i ω, |ξ k i ω| ≤ K) {C : κ → ℝ≥0 → Ω → ℝ} {β : κ → ℝ → ℝ} {ω : Ω} {t : ℝ≥0}
    (hβ : ∀ i, IntervalIntegrable (β i) volume 0 t) (hC : ∀ i (u : ℝ≥0), u ≤ t → C i u ω = ∫ s in (0 : ℝ)..u, β i s) :
    ∑ k ∈ Finset.range n, ∑ i, ξ k i ω * (C i (min t (dyadicGrid m (k + 1))) ω - C i (min t (dyadicGrid m k)) ω) =
      ∫ s in (0 : ℝ)..t, ∑ i, stepProc m ξ i s.toNNReal ω * β i s := by
  have hint : ∀ i, IntervalIntegrable (fun s ↦ stepProc m ξ i s.toNNReal ω * β i s) volume 0 t := by
    intro i
    have hβi := hβ i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)] at hβi ⊢
    refine hβi.bdd_mul ?_ (Eventually.of_forall fun s ↦ ?_) (c := K)
    · exact ((integrableOn_step m n (fun k ↦ ξ k i ω) (fun k hk ↦ hξ k hk i ω) t).mono_set
        Set.Ioc_subset_Icc_self).aestronglyMeasurable
    · simpa [Real.norm_eq_abs, stepProc] using hK _ i ω
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun s : ℝ ↦ stepProc m ξ i s.toNNReal ω * β i s) =
    fun s ↦ (fun k ↦ ξ k i ω) (cellIdx m s.toNNReal) * β i s from rfl,
    integral_step_mul m n (fun k ↦ ξ k i ω) (fun k hk ↦ hξ k hk i ω) t (hβ i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : ∀ u : ℝ≥0, u ≤ t → IntervalIntegrable (β i) volume 0 u := fun u hu ↦
    (hβ i).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg u, by exact_mod_cast hu⟩)))
  rw [hC i _ (min_le_left _ _), hC i _ (min_le_left _ _),
    intervalIntegral.integral_interval_sub_left (hsub _ (min_le_left _ _)) (hsub _ (min_le_left _ _))]
  simp only [NNReal.coe_min]

/-- `E[D K_j] = 0` passes to `L²` limits of `K_j`. -/
theorem integral_mul_eq_zero_of_tendsto {D J : Ω → ℝ} {K : ℕ → Ω → ℝ} (hD : MemLp D 2 P) (hJ : MemLp J 2 P)
    (hK : ∀ j, MemLp (K j) 2 P) (hlim : Tendsto (fun j ↦ eLpNorm (fun ω ↦ J ω - K j ω) 2 P) atTop (𝓝 0))
    (h0 : ∀ j, ∫ ω, D ω * K j ω ∂P = 0) : ∫ ω, D ω * J ω ∂P = 0 := by
  have hb : ∀ j, ‖∫ ω, D ω * J ω ∂P‖ₑ ≤ eLpNorm D 2 P * eLpNorm (fun ω ↦ J ω - K j ω) 2 P := by
    intro j
    have e : ∫ ω, D ω * J ω ∂P = ∫ ω, D ω * (J ω - K j ω) ∂P := by
      rw [show (fun ω ↦ D ω * (J ω - K j ω)) = fun ω ↦ D ω * J ω - D ω * K j ω from funext fun ω ↦ by ring,
        integral_sub (f := fun ω ↦ D ω * J ω) (g := fun ω ↦ D ω * K j ω) (hD.integrable_mul hJ)
          (hD.integrable_mul (hK j)), h0 j, sub_zero]
    rw [e]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mul_le_eLpNorm hD.aestronglyMeasurable (hJ.aestronglyMeasurable.sub (hK j).aestronglyMeasurable))
  have hl : Tendsto (fun j ↦ eLpNorm D 2 P * eLpNorm (fun ω ↦ J ω - K j ω) 2 P) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hlim (Or.inr hD.eLpNorm_lt_top.ne)
    simpa using this
  have : ‖∫ ω, D ω * J ω ∂P‖ₑ = 0 := nonpos_iff_eq_zero.mp (ge_of_tendsto' hl hb)
  simpa using this

/-- `E[M²] = E[J²]` and `E[(M - J) J] = 0` imply `M = J` a.s. -/
theorem ae_eq_of_integral_sq {M J : Ω → ℝ} (hM : MemLp M 2 P) (hJ : MemLp J 2 P)
    (h1 : ∫ ω, M ω * M ω ∂P = ∫ ω, J ω * J ω ∂P) (h2 : ∫ ω, (M ω - J ω) * J ω ∂P = 0) : M =ᵐ[P] J := by
  have hMJ : ∫ ω, M ω * J ω ∂P = ∫ ω, J ω * J ω ∂P := by
    rw [show (fun ω ↦ (M ω - J ω) * J ω) = fun ω ↦ M ω * J ω - J ω * J ω from funext fun ω ↦ by ring,
      integral_sub (f := fun ω ↦ M ω * J ω) (g := fun ω ↦ J ω * J ω) (hM.integrable_mul hJ)
        (hJ.integrable_mul hJ), sub_eq_zero] at h2
    exact h2
  have hsq : ∫ ω, (M ω - J ω) ^ 2 ∂P = 0 := by
    rw [show (fun ω ↦ (M ω - J ω) ^ 2) = fun ω ↦ M ω * M ω - 2 * (M ω * J ω) + J ω * J ω from
      funext fun ω ↦ by ring,
      integral_add (f := fun ω ↦ M ω * M ω - 2 * (M ω * J ω)) (g := fun ω ↦ J ω * J ω)
        ((hM.integrable_mul hM).sub ((hM.integrable_mul hJ).const_mul 2)) (hJ.integrable_mul hJ),
      integral_sub (f := fun ω ↦ M ω * M ω) (g := fun ω ↦ 2 * (M ω * J ω)) (hM.integrable_mul hM)
        ((hM.integrable_mul hJ).const_mul 2), integral_const_mul, hMJ, h1]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (M ω - J ω))
    ((hM.sub hJ).integrable_sq)).mp hsq
  filter_upwards [hz] with ω h
  have : (M ω - J ω) ^ 2 = 0 := h
  linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this]

end QD.ItoIntegralExists
