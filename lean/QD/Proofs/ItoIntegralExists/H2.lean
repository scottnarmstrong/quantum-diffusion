module

public import QD.Proofs.ItoIntegralExists.SimpleInt
public import QD.Proofs.ItoIntegralExists.Density
public import QD.Proofs.ItoIntegralExists.Maximal
public import QD.Proofs.ItoIntegralExists.Version
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The `H²` stochastic integral

`IsH2Int P ℱ W f I`: `I` is progressive with almost surely continuous paths, and `‖I t - X t‖₂ ≤ ‖f - φ‖_{L²([0,t] × Ω)}` for
every simple integral `X` of a simple integrand `φ`. It exists for `H²` integrands (`exists_isH2Int`: simple approximations
converge almost surely locally uniformly, by the maximal inequality and Borel–Cantelli), is unique up to indistinguishability,
is a square integrable martingale, is Lipschitz in the integrand and linear.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- `I` is the `H²` stochastic integral of `f` against `W`. -/
structure IsH2Int [Fintype κ] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ)
    (f : κ → ℝ≥0 → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop where
  prog : IsStronglyProgressive ℱ I
  cont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω
  approx : ∀ φ X, IsSimpleInt ℱ W φ X → ∀ t, eLpNorm (fun ω ↦ I t ω - X t ω) 2 P ≤
    eLpNorm (vecOf (f - φ)) 2 (tpm P (Set.Icc 0 t))

theorem eLpNorm_tpm_Icc_le [Fintype κ] [SFinite P] (g : ℝ × Ω → EuclideanSpace ℝ κ) (t : ℝ≥0) :
    eLpNorm g 2 (tpm P (Set.Icc 0 t)) ≤ eLpNorm g 2 (tpm P (Set.Ici 0)) :=
  eLpNorm_mono_measure _ (Measure.prod_mono (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl) le_rfl)

theorem eLpNorm_sub_le3 {a b c : Ω → ℝ} :
    eLpNorm (fun ω ↦ a ω - c ω) 2 P ≤ eLpNorm (fun ω ↦ a ω - b ω) 2 P + eLpNorm (fun ω ↦ b ω - c ω) 2 P := by
  have : (fun ω ↦ a ω - c ω) = (fun ω ↦ a ω - b ω) + (fun ω ↦ b ω - c ω) := by funext ω; simp
  rw [this]
  exact eLpNorm_add_le (by norm_num)

theorem eLpNorm_fun_sub_comm (a b : Ω → ℝ) (p : ℝ≥0∞) (μ : Measure Ω) :
    eLpNorm (fun ω ↦ a ω - b ω) p μ = eLpNorm (fun ω ↦ b ω - a ω) p μ :=
  eLpNorm_sub_comm a b p μ

theorem eLpNorm_vecOf_comm [Fintype κ] (f g : κ → ℝ≥0 → Ω → ℝ) (μ : Measure (ℝ × Ω)) :
    eLpNorm (vecOf (f - g)) 2 μ = eLpNorm (vecOf (g - f)) 2 μ := by
  rw [vecOf_sub, vecOf_sub, eLpNorm_sub_comm]

theorem tendsto_ofReal_quarter : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1))

/-- Simple approximations of an `H²` integrand. -/
theorem exists_seq_simple [Fintype κ] [IsFiniteMeasure P] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hf : IsH2 ℱ P f T) :
    ∃ (φ : ℕ → κ → ℝ≥0 → Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → ℝ), (∀ j, IsSimpleInt ℱ W (φ j) (X j)) ∧
      ∀ j, eLpNorm (vecOf (f - φ j)) 2 (tpm P (Set.Ici 0)) < ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1)) := by
  have hex : ∀ j : ℕ, ∃ φ X, IsSimpleInt ℱ W φ X ∧
      eLpNorm (vecOf (f - φ)) 2 (tpm P (Set.Ici 0)) < ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1)) := fun j ↦ by
    obtain ⟨m, N, ξ, hξ, h⟩ := exists_simple_approx hf (ε := ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1)))
      (ENNReal.ofReal_pos.mpr (by positivity))
    exact ⟨_, _, ⟨m, N, ξ, hξ, rfl, rfl⟩, h⟩
  choose φ X hX hd using hex
  exact ⟨φ, X, hX, hd⟩

theorem integral_abs_le_of_eLpNorm_le [IsProbabilityMeasure P] {D : Ω → ℝ} (hD : MemLp D 2 P) {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm D 2 P ≤ ENNReal.ofReal r) : ∫ ω, |D ω| ∂P ≤ r := by
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := D) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans h
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hD.integrable one_le_two)] at h1
  · simpa [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hr).mp h1
  · exact hD.aestronglyMeasurable

/-- Equality at every time and almost surely continuous paths give indistinguishability. -/
theorem indist_of_ae_eq {X Y : ℝ≥0 → Ω → ℝ} (h : ∀ t, X t =ᵐ[P] Y t) (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hY : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hgrid : ∀ᵐ ω ∂P, ∀ n k : ℕ, X (dyadicGrid n k) ω = Y (dyadicGrid n k) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ h _
  filter_upwards [hgrid, hX, hY] with ω hg hXω hYω t
  have h1 := (hXω.tendsto t).comp (tendsto_dyadicFloor t)
  have h2 := (hYω.tendsto t).comp (tendsto_dyadicFloor t)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp only [Function.comp_apply, dyadicFloor_eq_grid, hg]

theorem exists_isH2Int [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hf : IsH2 ℱ P f T) : ∃ I, IsH2Int P ℱ W f I := by
  have := bm_prob hW
  obtain ⟨φ, X, hX, hd⟩ := exists_seq_simple (W := W) hf
  have hdiff : ∀ j (T : ℝ≥0), ∫ ω, |X (j + 1) T ω - X j T ω| ∂P ≤ (1 / 4 : ℝ) ^ j := by
    intro j T
    have hs := (hX (j + 1)).sub (hX j)
    refine integral_abs_le_of_eLpNorm_le (hs.memLp hW T) (by positivity) ?_
    rw [hs.isometry hW T]
    refine (eLpNorm_tpm_Icc_le _ T).trans ?_
    have htri := eLpNorm_vecOf_sub_le (f := φ (j + 1)) (g := f) (h := φ j) (S := Set.Ici 0) (P := P)
    rw [eLpNorm_vecOf_comm (φ (j + 1)) f] at htri
    refine htri.trans ((ENNReal.add_lt_add (hd (j + 1)) (hd j)).le.trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 / 4 : ℝ) ^ (j + 1 + 1) + (1 / 4) ^ (j + 1) = (1 / 4) ^ j * (5 / 16) := by ring
    rw [this]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) j]
  have hconv := ae_uniformCauchy (fun j ↦ ((hX (j + 1)).martingale hW).sub ((hX j).martingale hW))
    (fun j ↦ (hX j).cont hW) hdiff
  have hcontall : ∀ᵐ ω ∂P, ∀ j, Continuous fun t ↦ X j t ω := ae_all_iff.mpr fun j ↦ (hX j).cont hW
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ progVersion X t ω) ∧
      ∀ t, Tendsto (fun j ↦ X j t ω) atTop (𝓝 (progVersion X t ω)) := by
    filter_upwards [hconv, hcontall] with ω hω hcj
    have hcs : ∀ t, CauchySeq fun j ↦ X j t ω := fun t ↦ (hω t).cauchySeq (Set.mem_Iic.mpr le_rfl)
    set L : ℝ≥0 → ℝ := fun t ↦ limUnder atTop fun j ↦ X j t ω
    have hL : ∀ t, Tendsto (fun j ↦ X j t ω) atTop (𝓝 (L t)) := fun t ↦ (hcs t).tendsto_limUnder
    have hU : ∀ T : ℝ≥0, TendstoUniformlyOn (fun j t ↦ X j t ω) L atTop (Set.Iic T) := fun T ↦
      (hω T).tendstoUniformlyOn_of_tendsto fun t _ ↦ hL t
    have hLc : Continuous L := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hon := (hU (t + 1)).continuousOn (Eventually.of_forall fun j ↦ (hcj j).continuousOn).frequently
      exact hon.continuousAt (Iic_mem_nhds (lt_add_one t))
    have heq : ∀ t, progVersion X t ω = L t :=
      progVersion_eq_of_tendstoUniformlyOn (Z := fun t _ ↦ L t) hU hLc
    simp only [heq]
    exact ⟨hLc, hL⟩
  refine ⟨progVersion X, isStronglyProgressive_progVersion fun j ↦ ((hX j).martingale hW).stronglyAdapted,
    hgood.mono fun ω h ↦ h.1, fun ψ Y hY t ↦ ?_⟩
  have hprog := isStronglyProgressive_progVersion (ℱ := ℱ) fun j ↦ ((hX j).martingale hW).stronglyAdapted
  have hIm : AEStronglyMeasurable (progVersion X t) P :=
    ((hprog.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  have hYm : AEStronglyMeasurable (Y t) P := (hY.memLp hW t).aestronglyMeasurable
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := P) (f := fun j ω ↦ X j t ω - Y t ω)
    (fun j ↦ ((hX j).memLp hW t).aestronglyMeasurable.sub hYm) (fun ω ↦ progVersion X t ω - Y t ω)
    (hIm.sub hYm) (hgood.mono fun ω h ↦ (h.2 t).sub tendsto_const_nhds)
  refine hfatou.trans ?_
  have hb : ∀ j, eLpNorm (fun ω ↦ X j t ω - Y t ω) 2 P ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1)) + eLpNorm (vecOf (f - ψ)) 2 (tpm P (Set.Icc 0 t)) := by
    intro j
    rw [((hX j).sub hY).isometry hW t]
    refine (eLpNorm_vecOf_sub_le (g := f)).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_vecOf_comm]
    exact ((eLpNorm_tpm_Icc_le _ t).trans (hd j).le)
  have hlim := (tendsto_ofReal_quarter.add_const (eLpNorm (vecOf (f - ψ)) 2 (tpm P (Set.Icc 0 t))))
  rw [zero_add] at hlim
  exact (liminf_le_liminf (Eventually.of_forall hb)).trans_eq hlim.liminf_eq

theorem IsH2.eLpNorm_ne_top [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hf : IsH2 ℱ P f T) :
    eLpNorm (vecOf f) 2 (tpm P (Set.Ici 0)) ≠ ∞ := by
  have h := hf.fin
  rw [en_eq_sq (measurable_vecOf_of_progressive hf.prog).aestronglyMeasurable] at h
  exact fun h' ↦ h (by rw [h']; rfl)

theorem IsH2Int.memLp [Fintype κ] [SFinite P] {f : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hI : IsH2Int P ℱ W f I) (hf : IsH2 ℱ P f T) (t : ℝ≥0) : MemLp (I t) 2 P := by
  rw [memLp_iff]
  have := hI.approx _ _ isSimpleInt_zero t
  simp only [sub_zero] at this
  have h0 : (f - fun _ _ _ ↦ (0 : ℝ)) = f := by funext i s ω; simp
  rw [h0] at this
  exact this.trans_lt ((eLpNorm_tpm_Icc_le _ t).trans_lt (lt_top_iff_ne_top.mpr hf.eLpNorm_ne_top))

/-- Lipschitz dependence on the integrand. -/
theorem IsH2Int.dist_le [Fintype κ] [IsFiniteMeasure P] {f g : κ → ℝ≥0 → Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hI : IsH2Int P ℱ W f I) (hJ : IsH2Int P ℱ W g J) (hg : IsH2 ℱ P g T) (t : ℝ≥0) :
    eLpNorm (fun ω ↦ I t ω - J t ω) 2 P ≤ eLpNorm (vecOf (f - g)) 2 (tpm P (Set.Icc 0 t)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨m, N, ξ, hξ, hd⟩ := exists_simple_approx hg (ε := (ε : ℝ≥0∞) / 2) (ENNReal.half_pos (by exact_mod_cast hε.ne'))
  have hs : IsSimpleInt ℱ W (stepProc m ξ) (cellInt (dyadicGrid m) N ξ W) := ⟨m, N, ξ, hξ, rfl, rfl⟩
  have hd' := (eLpNorm_tpm_Icc_le _ t).trans hd.le
  calc eLpNorm (fun ω ↦ I t ω - J t ω) 2 P
      ≤ eLpNorm (fun ω ↦ I t ω - cellInt (dyadicGrid m) N ξ W t ω) 2 P +
        eLpNorm (fun ω ↦ cellInt (dyadicGrid m) N ξ W t ω - J t ω) 2 P := eLpNorm_sub_le3
    _ ≤ (eLpNorm (vecOf (f - g)) 2 (tpm P (Set.Icc 0 t)) + ε / 2) + ε / 2 := by
        refine add_le_add ((hI.approx _ _ hs t).trans ((eLpNorm_vecOf_sub_le (g := g)).trans
          (add_le_add le_rfl hd'))) ?_
        rw [eLpNorm_fun_sub_comm]
        exact (hJ.approx _ _ hs t).trans hd'
    _ = eLpNorm (vecOf (f - g)) 2 (tpm P (Set.Icc 0 t)) + ε := by rw [add_assoc, ENNReal.add_halves]

/-- Uniqueness up to indistinguishability. -/
theorem IsH2Int.unique [Fintype κ] [IsFiniteMeasure P] {f : κ → ℝ≥0 → Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hI : IsH2Int P ℱ W f I) (hJ : IsH2Int P ℱ W f J) (hf : IsH2 ℱ P f T) : ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := by
  refine indist_of_ae_eq (fun t ↦ ?_) hI.cont hJ.cont
  have h := hI.dist_le hJ hf t
  have hz : vecOf (f - f) = 0 := by funext p; simp [vecOf]; rfl
  rw [hz, eLpNorm_zero] at h
  have h0 : eLpNorm (fun ω ↦ I t ω - J t ω) 2 P = 0 := le_antisymm h bot_le
  rw [eLpNorm_eq_zero_iff (by norm_num)] at h0
  filter_upwards [h0] with ω hω
  simpa [sub_eq_zero] using hω

theorem IsH2Int.martingale [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hI : IsH2Int P ℱ W f I) (hf : IsH2 ℱ P f T) : Martingale I ℱ P := by
  have := bm_prob hW
  obtain ⟨φ, X, hX, hd⟩ := exists_seq_simple (W := W) hf
  refine martingale_of_tendsto_L1 (fun j ↦ (hX j).martingale hW) hI.prog.stronglyAdapted fun t ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter (fun _ ↦ bot_le)
    fun j ↦ ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  · rw [eLpNorm_fun_sub_comm]
    exact (hI.approx _ _ (hX j) t).trans ((eLpNorm_tpm_Icc_le _ t).trans (hd j).le)
  · exact ((hX j).memLp hW t).aestronglyMeasurable.sub
      (((hI.prog.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)

end QD.ItoIntegralExists
