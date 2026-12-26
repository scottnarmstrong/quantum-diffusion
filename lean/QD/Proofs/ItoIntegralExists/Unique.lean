module

public import QD.Proofs.ItoIntegralExists.Char
public import QD.Proofs.ItoIntegralExists.Orth

/-!
# The core uniqueness argument

Let `h` be an `H²` integrand vanishing after a stopping time `ρ`, with integral `J`. If `M` is a continuous martingale started
at `0` such that `M² - ∫ ∑ hᵢ²` and `M Wᵢ^ρ - ∫ hᵢ` are martingales, then `M = J`: by the orthogonality relations,
`E[M_t K_t] = E[J_t K_t]` for the integrals `K` of the stopped simple integrands `stopF ρ φ`, which approximate `h`; hence
`E[(M_t - J_t) J_t] = 0`, and `E[M_t²] = E[J_t²]`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem integral_martingale_eq [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = ∫ ω, X 0 ω ∂P := by
  rw [← setIntegral_univ, ← hX.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ, setIntegral_univ]

theorem untopA_min_comm (t g : ℝ≥0) (x : WithTop ℝ≥0) :
    min (min (t : WithTop ℝ≥0) x).untopA g = (min ((min t g : ℝ≥0) : WithTop ℝ≥0) x).untopA := by
  apply WithTop.coe_injective
  rw [coe_untopA_min]
  simp only [WithTop.coe_min, coe_untopA_min]
  exact min_right_comm (α := WithTop ℝ≥0) _ _ _

theorem cellInt_stop [Fintype κ] (g : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ)
    (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    cellInt g n ξ B (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω = cellInt g n ξ (fun i ↦ stoppedProcess (B i) ρ) t ω := by
  simp only [cellInt, stoppedProcess, untopA_min_comm]

theorem ae_intervalIntegrable_of_isH2 [Fintype κ] [SFinite P] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hf : IsH2 ℱ P f T) : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s ↦ f i s.toNNReal ω) volume 0 t := by
  filter_upwards [ae_memLp_of_eLpNorm (measurable_vecOf_of_progressive hf.prog) hf.eLpNorm_ne_top] with ω h1 i t
  have hL : MemLp (fun s : ℝ ↦ f i s.toNNReal ω) 2 (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
    (h1 i).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self) le_rfl)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)).mpr (hL.integrable (by norm_num))

theorem norm_vecOf_stopF_le [Fintype κ] (τ : Ω → WithTop ℝ≥0) (g : κ → ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) :
    ‖vecOf (stopF τ g) p‖ ≤ ‖vecOf g p‖ := by
  by_cases hc : ((p.1.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ p.2
  · have e : (fun i ↦ stopF τ g i p.1.toNNReal p.2) = fun i ↦ g i p.1.toNNReal p.2 := funext fun i ↦
      Set.indicator_of_mem (show p.2 ∈ {ω' | ((p.1.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc) _
    simp only [vecOf, e, le_refl]
  · have e : (fun i ↦ stopF τ g i p.1.toNNReal p.2) = fun _ ↦ 0 := funext fun i ↦
      Set.indicator_of_notMem (show p.2 ∉ {ω' | ((p.1.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc) _
    simp only [vecOf, e]
    rw [show (fun _ : κ ↦ (0 : ℝ)) = 0 from rfl, WithLp.toLp_zero, norm_zero]
    exact norm_nonneg _

theorem sub_stopF_eq [Fintype κ] {τ : Ω → WithTop ℝ≥0} {h : κ → ℝ≥0 → Ω → ℝ}
    (hvan : ∀ i (s : ℝ≥0) ω, ¬ ((s : WithTop ℝ≥0) ≤ τ ω) → h i s ω = 0) (φ : κ → ℝ≥0 → Ω → ℝ) :
    h - stopF τ φ = stopF τ (h - φ) := by
  funext i s ω
  simp only [Pi.sub_apply, stopF, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hc
  · rfl
  · simp [hvan i s ω hc]

variable [Fintype κ]

theorem eLpNorm_sub_stopF_le {h ψ : κ → ℝ≥0 → Ω → ℝ} (hhp : ∀ i, IsStronglyProgressive ℱ (h i))
    (hψ : ∀ i, IsStronglyProgressive ℱ (ψ i)) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
    (hvan : ∀ i (s : ℝ≥0) ω, ¬ ((s : WithTop ℝ≥0) ≤ ρ ω) → h i s ω = 0) (μ : Measure (ℝ × Ω)) :
    eLpNorm (vecOf (h - stopF ρ ψ)) 2 μ ≤ eLpNorm (vecOf (h - ψ)) 2 μ := by
  have hp : ∀ i, IsStronglyProgressive ℱ ((h - ψ) i) := fun i t ↦ (hhp i t).sub (hψ i t)
  rw [sub_stopF_eq hvan]
  exact eLpNorm_mono (measurable_vecOf_of_progressive fun i ↦
    isStronglyProgressive_stop (hp i) hρ).aestronglyMeasurable fun p ↦ norm_vecOf_stopF_le ρ _ p

/-- **Core uniqueness**. -/
theorem eq_of_brackets (hW : IsBrownianFamily P ℱ W) {h : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hh : IsH2 ℱ P h T)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) (hvan : ∀ i (s : ℝ≥0) ω, ¬ ((s : WithTop ℝ≥0) ≤ ρ ω) → h i s ω = 0)
    {J : ℝ≥0 → Ω → ℝ} (hJ : IsH2Int P ℱ W h J) {M Q : ℝ≥0 → Ω → ℝ} {R : κ → ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hMc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : Martingale Q ℱ P)
    (hQe : ∀ t, Q t =ᵐ[P] fun ω ↦ M t ω * M t ω - ∫ s in (0 : ℝ)..t, ∑ i, h i s.toNNReal ω * h i s.toNNReal ω)
    (hR : ∀ i, Martingale (R i) ℱ P)
    (hRe : ∀ i t, R i t =ᵐ[P] fun ω ↦
      M t ω * W i (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω - ∫ s in (0 : ℝ)..t, h i s.toNNReal ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  have := bm_prob hW
  obtain ⟨H, hH⟩ : ∃ H : ℝ≥0 → Ω → ℝ,
      H = fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), ∑ i, h i s.toNNReal ω * h i s.toNNReal ω := ⟨_, rfl⟩
  have hB : Martingale (fun t ω ↦ J t ω * J t ω - H t ω) ℱ P := by
    rw [hH]; exact IsH2Int.bracket hW hJ hJ hh hh
  have hQe' : ∀ t, Q t =ᵐ[P] fun ω ↦ M t ω * M t ω - H t ω := by rw [hH]; exact hQe
  have hH0 : ∀ ω, H 0 ω = 0 := fun ω ↦ by simp [hH]
  have hHint : ∀ t, Integrable (H t) P := fun t ↦
    (((hJ.memLp hh t).integrable_mul (hJ.memLp hh t)).sub (hB.integrable t)).congr
      (ae_of_all _ fun ω ↦ by simp)
  have hMsq : ∀ t, Integrable (fun ω ↦ M t ω * M t ω) P := fun t ↦
    ((hQ.integrable t).add (hHint t)).congr (by filter_upwards [hQe' t] with ω e; simp [e])
  have hM2 : ∀ t, MemLp (M t) 2 P := fun t ↦
    (memLp_two_iff_integrable_sq ((hM.1 t).mono (ℱ.le t)).aestronglyMeasurable).mpr (by simpa [sq] using hMsq t)
  have hMM : ∀ t, ∫ ω, M t ω * M t ω ∂P = ∫ ω, J t ω * J t ω ∂P := by
    intro t
    have e1 : ∫ ω, M t ω * M t ω ∂P = ∫ ω, Q t ω ∂P + ∫ ω, H t ω ∂P := by
      rw [← integral_add (hQ.integrable t) (hHint t)]
      exact integral_congr_ae (by filter_upwards [hQe' t] with ω e; simp [e])
    have e2 : ∫ ω, J t ω * J t ω ∂P = ∫ ω, (J t ω * J t ω - H t ω) ∂P + ∫ ω, H t ω ∂P := by
      rw [← integral_add (hB.integrable t) (hHint t)]
      congr 1
      funext ω
      simp
    have hQ0 : ∫ ω, Q t ω ∂P = 0 := by
      rw [integral_martingale_eq hQ t]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hQe' 0, hM0] with ω e e0
      simp [e, e0, hH0]
    have hB0 : ∫ ω, (J t ω * J t ω - H t ω) ∂P = 0 := by
      refine (integral_martingale_eq hB t).trans (integral_eq_zero_of_ae ?_)
      filter_upwards [hJ.zero] with ω e0
      simp [e0, hH0]
    rw [e1, e2, hQ0, hB0]
  -- progressive versions of the Brownian motions, stopped at `ρ`
  have hWa : ∀ i, StronglyAdapted ℱ (W i) := fun i t ↦ (bm_measurable hW i t).stronglyMeasurable
  choose Wt hWt using fun i ↦ exists_progressive_version (hWa i) (bm_brownian hW i).cont
  have hWtm : ∀ i, Martingale (Wt i) ℱ P := fun i ↦
    martingale_congr_ae (martingale_W hW i) (hWt i).1.stronglyAdapted fun t ↦ by
      filter_upwards [(hWt i).2] with ω e using (e t).symm
  have hWtc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ Wt i t ω := fun i ↦ by
    filter_upwards [(hWt i).2, (bm_brownian hW i).cont] with ω e hc
    rwa [show (fun t ↦ Wt i t ω) = fun t ↦ W i t ω from funext fun t ↦ (e t).symm]
  obtain ⟨N, hNdef⟩ : ∃ N : κ → ℝ≥0 → Ω → ℝ, N = fun i ↦ stoppedProcess (Wt i) ρ := ⟨_, rfl⟩
  have hN : ∀ i, StronglyAdapted ℱ (N i) := fun i ↦ by
    rw [hNdef]; exact (hWt i).1.stronglyAdapted_stoppedProcess hρ
  have hN2 : ∀ i t, MemLp (N i t) 2 P := fun i t ↦ by
    have hW2 : MemLp (Wt i t) 2 P := (memLp_congr_ae (by filter_upwards [(hWt i).2] with ω e using e t)).mp
      (bm_memLp hW i t (by norm_num))
    rw [hNdef]
    exact memLp_stoppedValue_cont (hWtm i) (hWt i).1 (hWtc i) ((isStoppingTime_const ℱ t).min hρ)
      (fun ω ↦ min_le_left _ _) hW2
  have hNW : ∀ᵐ ω ∂P, ∀ i t, N i t ω = W i (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hWt i).2] with ω e i t
    rw [hNdef]
    exact (e i _).symm
  have hRC : ∀ i t, R i t =ᵐ[P] fun ω ↦ M t ω * N i t ω - (fun i t ω ↦ ∫ s in (0 : ℝ)..t, h i s.toNNReal ω) i t ω :=
    fun i t ↦ by
      filter_upwards [hRe i t, hNW] with ω e1 e2
      rw [e1, e2 i t]
  have hhint := ae_intervalIntegrable_of_isH2 hh
  -- the key identity for stopped simple integrands
  have hkey : ∀ m Nc ξ, IsSimple ℱ m Nc ξ → ∀ K, IsH2Int P ℱ W (stopF ρ (stepProc m ξ)) K → ∀ t,
      ∫ ω, (M t ω - J t ω) * K t ω ∂P = 0 := by
    intro m Nc ξ hξ K hK t
    have hφ : IsH2 ℱ P (stepProc m ξ) (dyadicGrid m Nc) := hξ.isH2
    obtain ⟨S2, hS2⟩ := exists_isH2Int hW hφ
    have hS2e := IsH2Int.eq_simple hW hS2 ⟨m, Nc, ξ, hξ, rfl, rfl⟩
    have hKe := IsH2Int.stop hW hS2 hφ hρ hK
    have hKN : ∀ᵐ ω ∂P, K t ω = cellInt (dyadicGrid m) Nc ξ N t ω := by
      filter_upwards [hS2e, hKe, ae_all_iff.mpr fun i ↦ (hWt i).2] with ω e1 e2 e3
      rw [← e2 t]
      change S2 (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω = _
      rw [e1, cellInt_stop, hNdef]
      unfold cellInt
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [stoppedProcess, e3 i]
    have hMK : ∫ ω, M t ω * K t ω ∂P = ∫ ω, (∫ s in (0 : ℝ)..t,
        ∑ i, h i s.toNNReal ω * stopF ρ (stepProc m ξ) i s.toNNReal ω) ∂P := by
      have e0 : ∫ ω, M t ω * K t ω ∂P = ∫ ω, M t ω * cellInt (dyadicGrid m) Nc ξ N t ω ∂P :=
        integral_congr_ae (by filter_upwards [hKN] with ω e; rw [e])
      rw [e0, integral_orth_cellInt hM hM2 hN hN2 hR hRC (dyadicGrid_mono m) Nc hξ.1 t]
      refine integral_congr_ae ?_
      filter_upwards [hhint] with ω hω
      obtain ⟨Kb, hKb⟩ := hξ.1.2
      rw [sum_cells_eq_integral (C := fun i (u : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(u : ℝ), h i s.toNNReal ω)
        (β := fun i s ↦ h i s.toNNReal ω) hξ.2 hKb (fun i ↦ hω i t) (fun i u _ ↦ rfl)]
      congr 1
      funext s
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [stopF, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hc
      · ring
      · simp [hvan i _ ω hc]
    have hJK : ∫ ω, J t ω * K t ω ∂P = ∫ ω, (∫ s in (0 : ℝ)..t,
        ∑ i, h i s.toNNReal ω * stopF ρ (stepProc m ξ) i s.toNNReal ω) ∂P := by
      have hBK := IsH2Int.bracket hW hJ hK hh (hφ.stop hρ)
      have e' : ∫ ω, (J t ω * K t ω - ∫ s in (0 : ℝ)..t,
          ∑ i, h i s.toNNReal ω * stopF ρ (stepProc m ξ) i s.toNNReal ω) ∂P = 0 := by
        refine (integral_martingale_eq hBK t).trans (integral_eq_zero_of_ae ?_)
        filter_upwards [hJ.zero] with ω e0
        simp [e0]
      have hint2 : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t,
          ∑ i, h i s.toNNReal ω * stopF ρ (stepProc m ξ) i s.toNNReal ω) P :=
        (((hJ.memLp hh t).integrable_mul (hK.memLp (hφ.stop hρ) t)).sub (hBK.integrable t)).congr
          (ae_of_all _ fun ω ↦ by simp)
      rw [integral_sub (f := fun ω ↦ J t ω * K t ω) ((hJ.memLp hh t).integrable_mul (hK.memLp (hφ.stop hρ) t))
        hint2, sub_eq_zero] at e'
      exact e'
    rw [show (fun ω ↦ (M t ω - J t ω) * K t ω) = fun ω ↦ M t ω * K t ω - J t ω * K t ω from
        funext fun ω ↦ by ring,
      integral_sub (f := fun ω ↦ M t ω * K t ω) (g := fun ω ↦ J t ω * K t ω)
        ((hM2 t).integrable_mul (hK.memLp (hφ.stop hρ) t)) ((hJ.memLp hh t).integrable_mul (hK.memLp (hφ.stop hρ) t)),
      hMK, hJK, sub_self]
  -- approximation
  refine indist_of_ae_eq (fun t ↦ ?_) hMc hJ.cont
  obtain ⟨φ, X, hX, hd⟩ := exists_seq_simple (W := W) hh
  choose m Nc ξ hξ hφ _ using hX
  have hst : ∀ j, IsH2 ℱ P (stopF ρ (stepProc (m j) (ξ j))) (dyadicGrid (m j) (Nc j)) := fun j ↦
    (hξ j).isH2.stop hρ
  choose K hK using fun j ↦ exists_isH2Int hW (hst j)
  have hlim : Tendsto (fun j ↦ eLpNorm (fun ω ↦ J t ω - K j t ω) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter
      (fun _ ↦ bot_le) fun j ↦ ?_
    calc eLpNorm (fun ω ↦ J t ω - K j t ω) 2 P
        ≤ eLpNorm (vecOf (h - stopF ρ (stepProc (m j) (ξ j)))) 2 (tpm P (Set.Icc 0 t)) :=
          hJ.dist_le (hK j) (hst j) t
      _ ≤ eLpNorm (vecOf (h - φ j)) 2 (tpm P (Set.Icc 0 t)) := by
          rw [← hφ j]
          exact eLpNorm_sub_stopF_le hh.prog ((hξ j).isH2 (P := P)).prog hρ hvan _
      _ ≤ eLpNorm (vecOf (h - φ j)) 2 (tpm P (Set.Ici 0)) := eLpNorm_tpm_Icc_le _ t
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1)) := (hd j).le
  exact ae_eq_of_integral_sq (hM2 t) (hJ.memLp hh t) (hMM t)
    (integral_mul_eq_zero_of_tendsto ((hM2 t).sub (hJ.memLp hh t)) (hJ.memLp hh t)
      (fun j ↦ (hK j).memLp (hst j) t) hlim fun j ↦ hkey _ _ _ (hξ j) _ (hK j) t)

end QD.ItoIntegralExists
