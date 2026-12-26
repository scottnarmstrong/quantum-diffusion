module

public import QD.Statements.Background.ItoIsometry
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.Sampling
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Itô isometry, martingale property and Doob's `L²` maximal inequality

The integral is localized by the stopping times of the two local martingales `I` and `I² - ∫ ∑ bᵢ²`; the stopped second moments
are bounded by the energy, which gives uniform integrability (martingale property), then Doob's `L²` inequality on dyadic grids,
which dominates the stopped squares and gives the isometry.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace QD.ItoIsometry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma coe_untopA_of_le {x : WithTop ℝ≥0} {t : ℝ≥0} (h : x ≤ t) : ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  rfl

/-- A martingale with a.s. continuous paths, stopped at any stopping time, is integrable and has constant integrals on the
events of the past (no adaptedness of the stopped process is claimed). -/
private lemma stopped_setIntegral_eq [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (stoppedProcess X ρ t) P ∧
      ∀ B, MeasurableSet[ℱ s] B → ∫ ω in B, stoppedProcess X ρ t ω ∂P = ∫ ω in B, stoppedProcess X ρ s ω ∂P := by
  have hint : ∀ u : ℝ≥0, Integrable (stoppedProcess X ρ u) P := by
    intro u
    have hle : ∀ ω, min (u : WithTop ℝ≥0) (ρ ω) ≤ u := fun ω => min_le_left _ _
    have h1 : IsStoppingTime ℱ fun ω => (((min (u : WithTop ℝ≥0) (ρ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) := by
      simp only [coe_untopA_of_le (hle _)]
      exact (isStoppingTime_const ℱ u).min hρ
    exact (QD.Lib.Sampling.integrable_and_setIntegral_eq_of_stopping hX hc h1 (t := 0) (T := u) zero_le
      (fun _ => zero_le) (fun ω => WithTop.coe_le_coe.1 (by rw [coe_untopA_of_le (hle ω)]; exact hle ω))).1
  refine ⟨hint t, fun B hB => ?_⟩
  set A : Set Ω := {ω | ρ ω ≤ s} with hA
  have hAm : MeasurableSet[ℱ s] A := hρ s
  have hAm' : MeasurableSet A := ℱ.le s _ hAm
  rw [← integral_inter_add_sdiff hAm' (hint t).integrableOn, ← integral_inter_add_sdiff hAm' (hint s).integrableOn]
  congr 1
  · refine setIntegral_congr_fun ((ℱ.le s B hB).inter hAm') fun ω hω => ?_
    have h : ρ ω ≤ s := hω.2
    simp only [stoppedProcess]
    rw [min_eq_right h, min_eq_right (h.trans (WithTop.coe_le_coe.2 hst))]
  · set σ : Ω → ℝ≥0 := fun ω => (max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (ρ ω))).untopA with hσ
    have hle : ∀ ω, max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (ρ ω)) ≤ t :=
      fun ω => max_le (WithTop.coe_le_coe.2 hst) (min_le_left _ _)
    have h1 : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0) := by
      simp only [hσ, coe_untopA_of_le (hle _)]
      exact (isStoppingTime_const ℱ s).max ((isStoppingTime_const ℱ t).min hρ)
    have h2 := (QD.Lib.Sampling.integrable_and_setIntegral_eq_of_stopping hX hc h1 (t := s) (T := t) hst
      (fun ω => WithTop.coe_le_coe.1 (by simp only [hσ, coe_untopA_of_le (hle ω)]; exact le_max_left _ _))
      (fun ω => WithTop.coe_le_coe.1 (by simp only [hσ, coe_untopA_of_le (hle ω)]; exact hle ω))).2
      (B \ A) (hB.diff hAm)
    have hlt : ∀ ω ∈ B \ A, (s : WithTop ℝ≥0) < ρ ω := fun ω hω => not_le.1 hω.2
    have e1 : ∫ ω in B \ A, stoppedProcess X ρ t ω ∂P = ∫ ω in B \ A, X (σ ω) ω ∂P := by
      refine setIntegral_congr_fun ((ℱ.le s B hB).diff hAm') fun ω hω => ?_
      have h : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
        le_min (WithTop.coe_le_coe.2 hst) (hlt ω hω).le
      simp only [stoppedProcess, hσ, max_eq_right h]
    have e2 : ∫ ω in B \ A, stoppedProcess X ρ s ω ∂P = ∫ ω in B \ A, X s ω ∂P := by
      refine setIntegral_congr_fun ((ℱ.le s B hB).diff hAm') fun ω hω => ?_
      simp only [stoppedProcess, min_eq_left (hlt ω hω).le]
      rfl
    rw [e1, e2, h2]

/-- A sequence bounded in `L²` that converges a.e.: the limit is in `L²` with the same bound and the set integrals converge. -/
private lemma tendsto_of_sq_bound [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ C ∧
      ∀ B : Set Ω, Tendsto (fun n => ∫ ω in B, f n ω ∂P) atTop (𝓝 (∫ ω in B, g ω ∂P)) := by
  have hg : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hgb : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ C := by
    have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (g ω ^ 2) = liminf (fun n => ENNReal.ofReal (f n ω ^ 2)) atTop := by
      filter_upwards [hlim] with ω hω
      exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae h1]
    refine (lintegral_liminf_le' fun n => ((hf n).aemeasurable.pow_const 2).ennreal_ofReal).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hb)
  have hmem : ∀ h : Ω → ℝ, AEStronglyMeasurable h P → ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P ≤ C → MemLp h 2 P := by
    intro h hh hhb
    refine (memLp_two_iff_integrable_sq hh).2 ⟨hh.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (h ω))]
    exact hhb.trans_lt hC.lt_top
  have hgi : Integrable g P := (hmem g hg hgb).integrable one_le_two
  have hfi : ∀ n, Integrable (f n) P := fun n => (hmem _ (hf n) (hb n)).integrable one_le_two
  set D : ℝ≥0∞ := C ^ (1 / 2 : ℝ) with hD
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have h2 : ∀ n, eLpNorm (f n) 2 P ≤ D := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf n), hD]
    refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr fun ω => ?_) (hb n)) (by norm_num)
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hui : UnifIntegrable f 1 P := by
    refine unifIntegrable_iff'.2 fun ε hε => ?_
    set e : ℝ := (min ε 1).toReal with he
    have hetop : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hepos : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne' hetop
    set K : ℝ := D.toReal + 1 with hK
    have hKpos : 0 < K := by positivity
    refine ⟨ENNReal.ofReal ((e / K) ^ 2), ENNReal.ofReal_pos.2 (by positivity), fun n s _ hμs => ?_⟩
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two (hf n).restrict).trans ?_
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
    rw [hexp, Measure.restrict_apply_univ]
    have h3 : eLpNorm (f n) 2 (P.restrict s) ≤ ENNReal.ofReal K := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((h2 n).trans ?_)
      rw [← ENNReal.ofReal_toReal hDtop]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h4 : P s ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (e / K) := by
      refine (ENNReal.rpow_le_rpow hμs (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
    refine (mul_le_mul' h3 h4).trans ?_
    rw [← ENNReal.ofReal_mul hKpos.le, mul_div_cancel₀ _ hKpos.ne', he, ENNReal.ofReal_toReal hetop]
    exact min_le_left _ _
  have hL1 : Tendsto (fun n => eLpNorm (f n - g) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf (memLp_one_iff_integrable.2 hgi) hui hlim
  exact ⟨hgi, hgb, fun B => tendsto_setIntegral_of_L1' (μ := P) g (Eventually.of_forall hfi) hL1 B⟩

private lemma aemeasurable_finsup {g : ℕ → Ω → ℝ} {s : Finset ℕ} (H : s.Nonempty)
    (h : ∀ k ∈ s, AEMeasurable (g k) P) : AEMeasurable (fun ω => s.sup' H fun k => g k ω) P := by
  have h1 : AEMeasurable (s.sup' H g) P :=
    sup'_induction (p := fun h => AEMeasurable h P) H g (fun _ ha _ hb => ha.sup hb) h
  exact h1.congr (ae_of_all _ fun ω => Finset.sup'_apply H g ω)

/-- Doob's `L²` maximal inequality for a martingale indexed by `ℕ`. -/
private lemma doob_sq [IsFiniteMeasure P] {𝒢 : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} (hf : Martingale f 𝒢 P) (n : ℕ)
    (h2 : ∀ k, MemLp (f k) 2 P) :
    ∫⁻ ω, ENNReal.ofReal (((range (n + 1)).sup' nonempty_range_add_one fun k => |f k ω|) ^ 2) ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P := by
  set g : ℕ → Ω → ℝ := fun k ω => |f k ω| with hg
  have hsub : Submartingale g 𝒢 P := hf.submartingale.sup hf.neg.submartingale
  set M : Ω → ℝ := fun ω => (range (n + 1)).sup' nonempty_range_add_one fun k => g k ω with hM
  change ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P ≤ _
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω =>
    (abs_nonneg (f 0 ω)).trans (le_sup' (fun k => g k ω) (mem_range.2 (Nat.succ_pos n)))
  have hMm : AEStronglyMeasurable M P :=
    (aemeasurable_finsup _ fun k _ => (h2 k).abs.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hM2 : MemLp M 2 P := by
    refine (memLp_finsetSum (range (n + 1)) fun k _ => (h2 k).abs).mono' hMm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hM0 ω)]
    exact sup'_le _ _ fun k hk => single_le_sum (f := fun k => |f k ω|) (fun _ _ => abs_nonneg _) hk
  have habs : MemLp (g n) 2 P := (h2 n).abs
  set ν : Measure Ω := P.withDensity fun ω => ENNReal.ofReal (g n ω) with hν
  have key : ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P ≤ 2 * ∫⁻ ω, ENNReal.ofReal (g n ω * M ω) ∂P := by
    have h1 := lintegral_rpow_eq_lintegral_meas_le_mul (p := 2) P (ae_of_all _ hM0) hMm.aemeasurable two_pos
    have h3 : ∫⁻ ω, ENNReal.ofReal (g n ω * M ω) ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ M ω} := by
      rw [← lintegral_eq_lintegral_meas_le ν (ae_of_all _ hM0)
        (hMm.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)), hν,
        lintegral_withDensity_eq_lintegral_mul₀ habs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          hMm.aemeasurable.ennreal_ofReal]
      exact lintegral_congr fun ω => ENNReal.ofReal_mul (abs_nonneg _)
    simp only [Real.rpow_two] at h1
    rw [h1, h3, ENNReal.ofReal_ofNat]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) 2
    have ht0 : (0 : ℝ) < t := ht
    have hmax := maximal_ineq hsub (fun k ω => abs_nonneg (f k ω)) (ε := t.toNNReal) n
    rw [Real.coe_toNNReal t ht0.le] at hmax
    change (t.toNNReal : ℝ≥0∞) * P {ω | t ≤ M ω} ≤ ENNReal.ofReal (∫ ω in {ω | t ≤ M ω}, g n ω ∂P) at hmax
    rw [show t ^ ((2 : ℝ) - 1) = t by norm_num, mul_comm]
    refine hmax.trans (le_of_eq ?_)
    rw [hν, withDensity_apply' _ {ω | t ≤ M ω}]
    exact ofReal_integral_eq_lintegral_ofReal (habs.integrable one_le_two).integrableOn
      (ae_of_all _ fun ω => abs_nonneg _)
  have hMs : Integrable (fun ω => M ω ^ 2) P := hM2.integrable_sq
  have hfs : Integrable (fun ω => f n ω ^ 2) P := (h2 n).integrable_sq
  have hfM : Integrable (fun ω => g n ω * M ω) P := habs.integrable_mul hM2
  have hfM0 : ∀ ω, 0 ≤ g n ω * M ω := fun ω => mul_nonneg (abs_nonneg _) (hM0 ω)
  rw [← ofReal_integral_eq_lintegral_ofReal hMs (ae_of_all _ fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hfs (ae_of_all _ fun ω => sq_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hMs (ae_of_all _ fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hfM (ae_of_all _ hfM0), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (integral_nonneg hfM0))] at key
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 2 * ∫ ω, g n ω * M ω ∂P ≤ (∫ ω, M ω ^ 2 ∂P) / 2 + 2 * ∫ ω, f n ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul,
      ← integral_add (hMs.div_const 2) (hfs.const_mul 2)]
    refine integral_mono (hfM.const_mul 2) ((hMs.div_const 2).add (hfs.const_mul 2)) fun ω => ?_
    have hsq : g n ω ^ 2 = f n ω ^ 2 := sq_abs _
    nlinarith only [sq_nonneg (M ω - 2 * g n ω), hsq]
  linarith

/-- Doob's `L²` maximal inequality on `[0, T]` for a martingale with a.s. continuous paths. -/
private lemma doob_continuous [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) (T : ℝ≥0) (h2 : ∀ t ≤ T, MemLp (X t) 2 P) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (X t ω ^ 2) ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal (X T ω ^ 2) ∂P := by
  set g : ℕ → ℕ → ℝ≥0 := fun n k => T * ((min k (2 ^ n) : ℕ) : ℝ≥0) / 2 ^ n with hg
  have hgm : ∀ n, Monotone (g n) := by
    intro n i j hij
    simp only [hg]
    gcongr
  have hgT : ∀ n k, g n k ≤ T := by
    intro n k
    simp only [hg]
    rw [div_le_iff₀ (by positivity)]
    refine mul_le_mul_right ?_ T
    exact_mod_cast min_le_right k (2 ^ n)
  set M : ℕ → Ω → ℝ := fun n ω =>
    (range (2 ^ n + 1)).sup' nonempty_range_add_one fun k => |X (g n k) ω| with hM
  have hM0 : ∀ n ω, 0 ≤ M n ω := fun n ω =>
    (abs_nonneg _).trans (le_sup' (fun k => |X (g n k) ω|) (mem_range.2 (Nat.succ_pos _)))
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (M n ω ^ 2) with hF
  have hFm : ∀ n, AEMeasurable (F n) P := by
    intro n
    exact ((aemeasurable_finsup _ fun k _ =>
      (h2 _ (hgT n k)).abs.aestronglyMeasurable.aemeasurable).pow_const 2).ennreal_ofReal
  have hFmono : ∀ᵐ ω ∂P, Monotone fun n => F n ω := by
    refine ae_of_all _ fun ω => monotone_nat_of_le_succ fun n => ?_
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM0 n ω) (sup'_le _ _ fun k hk => ?_) 2)
    have hk' : k ≤ 2 ^ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h2k : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
    have he : g (n + 1) (2 * k) = g n k := by
      simp only [hg, min_eq_left h2k, min_eq_left hk']
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_left_comm, mul_div_mul_left _ _ two_ne_zero]
    rw [← he]
    exact le_sup' (fun k => |X (g (n + 1) k) ω|) (mem_range.2 (Nat.lt_succ_iff.2 h2k))
  have hsup : ∀ᵐ ω ∂P, (⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (X t ω ^ 2)) ≤ ⨆ n, F n ω := by
    filter_upwards [hc] with ω hω
    refine iSup₂_le fun t ht => ?_
    set x : ℝ≥0 := t / T with hx
    have hx1 : x ≤ 1 := div_le_one_of_le₀ ht zero_le
    have hTx : T * x = t := by
      rcases eq_or_ne T 0 with h | h
      · have : t = 0 := le_antisymm (h ▸ ht) zero_le
        simp [h, this]
      · rw [hx, mul_div_cancel₀ _ h]
    set k : ℕ → ℕ := fun n => ⌊x * 2 ^ n⌋₊ with hk
    have hkle : ∀ n, k n ≤ 2 ^ n := by
      intro n
      refine Nat.floor_le_of_le ?_
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_left zero_le hx1
    have hlim : Tendsto (fun n => g n (k n)) atTop (𝓝 t) := by
      have h1 : Tendsto (fun n : ℕ => (⌊x * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 x) := by
        have h5 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) x.coe_nonneg).comp
          (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
        refine NNReal.tendsto_coe.1 (h5.congr fun n => ?_)
        have h6 : ⌊(x : ℝ) * 2 ^ n⌋₊ = ⌊x * 2 ^ n⌋₊ := by
          refine Nat.floor_congr fun m => ?_
          rw [← NNReal.coe_le_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
        rw [Function.comp_apply, h6, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      have h3 := h1.const_mul T
      rw [hTx] at h3
      refine h3.congr fun n => ?_
      simp only [hg, hk]
      rw [min_eq_left (show ⌊x * 2 ^ n⌋₊ ≤ 2 ^ n from hkle n), mul_div_assoc]
    have h4 : Tendsto (fun n => ENNReal.ofReal (X (g n (k n)) ω ^ 2)) atTop (𝓝 (ENNReal.ofReal (X t ω ^ 2))) :=
      ENNReal.tendsto_ofReal (((hω.tendsto t).comp hlim).pow 2)
    refine le_of_tendsto' h4 fun n => le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (le_sup' (fun k => |X (g n k) ω|) (mem_range.2 (Nat.lt_succ_iff.2 (hkle n)))) 2
  refine (lintegral_mono_ae hsup).trans ?_
  rw [lintegral_iSup' hFm hFmono]
  refine iSup_le fun n => ?_
  have hmart : Martingale (fun k => X (g n k))
      (⟨fun k => ℱ (g n k), fun _ _ h => ℱ.mono (hgm n h), fun k => ℱ.le (g n k)⟩ : Filtration ℕ mΩ) P :=
    ⟨fun k => hX.1 (g n k), fun i j h => hX.2 (g n i) (g n j) (hgm n h)⟩
  have hend : g n (2 ^ n) = T := by
    simp only [hg, min_self, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ T (pow_ne_zero n two_ne_zero)
  have h := doob_sq hmart (2 ^ n) fun k => h2 _ (hgT n k)
  rwa [hend] at h

/-- **Itô isometry**, the martingale property and Doob's `L²` inequality for square-integrable Itô integrals. -/
theorem proof : QD.ItoIntegralExists.Stmt → QD.ItoIsometry.Stmt := by
  intro _ Ω mΩ P ℱ κ _ W hW b I hI T hE
  have hP : IsProbabilityMeasure P := hW.1
  obtain ⟨hprog, hbint, hIad, hI0, ⟨hIc, Y, hIY, hY⟩, ⟨-, Z, hIZ, hZ⟩, -⟩ := hI
  set a : ℝ≥0 → Ω → ℝ := fun t ω => timeIntegral (fun s => ∑ i, b i s ω ^ 2) 0 t with ha
  set E : ℝ≥0∞ := ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (b i s.toNNReal ω ^ 2)) ∂P with hEdef
  -- the increasing process
  have hgint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => ∑ i, b i s.toNNReal ω ^ 2) volume 0 t := by
    filter_upwards [hbint] with ω hω t
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun i _ => hω i t
  have hsum0 : ∀ (ω : Ω) (s : ℝ), 0 ≤ ∑ i, b i s.toNNReal ω ^ 2 := fun ω s => sum_nonneg fun i _ => sq_nonneg _
  have ha0 : ∀ t ω, 0 ≤ a t ω := by
    intro t ω
    exact intervalIntegral.integral_nonneg t.coe_nonneg fun s _ => hsum0 ω s
  have hamono : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → a s ω ≤ a t ω := by
    filter_upwards [hgint] with ω hω s t hst
    exact intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (NNReal.coe_le_coe.2 hst)
      (ae_of_all _ (hsum0 ω)) (hω t)
  have haT : ∀ᵐ ω ∂P, ENNReal.ofReal (a T ω) =
      ∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (b i s.toNNReal ω ^ 2) := by
    filter_upwards [hgint] with ω hω
    have h := hω T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at h
    simp only [ha, timeIntegral, NNReal.coe_zero]
    rw [intervalIntegral.integral_of_le T.coe_nonneg,
      ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (hsum0 ω))]
    exact lintegral_congr fun s => ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
  have haTm : AEStronglyMeasurable (a T) P := by
    have hb : ∀ i, StronglyMeasurable fun p : Ω × ℝ => b i (min p.2.toNNReal T) p.1 := by
      intro i
      have h1 : StronglyMeasurable fun q : Set.Iic T × Ω => b i q.1 q.2 :=
        (hprog i T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le T)))
      exact h1.comp_measurable (g := fun p : Ω × ℝ => ((⟨min p.2.toNNReal T, min_le_right _ _⟩ : Set.Iic T), p.1))
        (((measurable_snd.real_toNNReal.min measurable_const).subtype_mk).prodMk measurable_fst)
    have h2 : StronglyMeasurable fun ω => ∫ s in Set.Ioc (0 : ℝ) T, ∑ i, b i (min s.toNNReal T) ω ^ 2 := by
      refine StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) T))
        (f := fun p : Ω × ℝ => ∑ i, b i (min p.2.toNNReal T) p.1 ^ 2) ?_
      exact Finset.stronglyMeasurable_fun_sum _ fun i _ => (hb i).pow 2
    refine h2.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)
    simp only [ha, timeIntegral, NNReal.coe_zero]
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have haTE : ∫⁻ ω, ENNReal.ofReal (a T ω) ∂P = E := lintegral_congr_ae haT
  have haTi : Integrable (a T) P := by
    refine ⟨haTm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (ha0 T)), haTE]
    exact hE
  -- localization
  obtain ⟨τ, hτ, hYτ⟩ := hY
  obtain ⟨ρ, hρ, hZρ⟩ := hZ
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τ n ω) (ρ n ω) with hσdef
  have hσ : IsLocalizingSequence ℱ σ P := hτ.min hρ
  set G : ℕ → Set Ω := fun n => {ω | ⊥ < σ n ω} with hGdef
  have hG : ∀ n s, MeasurableSet[ℱ s] (G n) := by
    intro n s
    have h := (hσ.isStoppingTime n 0).compl
    have he : G n = {ω | σ n ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [hGdef, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rfl
    rw [he]
    exact ℱ.mono zero_le _ h
  have hGm : ∀ n, MeasurableSet (G n) := fun n => ℱ.le 0 _ (hG n 0)
  set U : ℕ → ℝ≥0 → Ω → ℝ := fun n t => (G n).indicator (stoppedProcess I (σ n) t) with hU
  set V : ℕ → ℝ≥0 → Ω → ℝ := fun n t =>
    (G n).indicator (stoppedProcess (fun t ω => I t ω ^ 2 - a t ω) (σ n) t) with hV
  -- transfer of the martingale identities to `U` and `V`
  have htransfer : ∀ (X Xv : ℝ≥0 → Ω → ℝ) (κ' : ℕ → Ω → WithTop ℝ≥0) (n : ℕ),
      (∀ᵐ ω ∂P, ∀ t, X t ω = Xv t ω) → (∀ᵐ ω ∂P, Continuous fun t => X t ω) → IsStoppingTime ℱ (κ' n) →
      Martingale (stoppedProcess (fun i => {ω | ⊥ < κ' n ω}.indicator (Xv i)) (κ' n)) ℱ P →
      (∀ ω, σ n ω ≤ κ' n ω) → ∀ s t : ℝ≥0, s ≤ t →
        Integrable ((G n).indicator (stoppedProcess X (σ n) t)) P ∧
          ∀ B, MeasurableSet[ℱ s] B → ∫ ω in B, (G n).indicator (stoppedProcess X (σ n) t) ω ∂P =
            ∫ ω in B, (G n).indicator (stoppedProcess X (σ n) s) ω ∂P := by
    intro X Xv κ' n hXv hXc hκ hM hle s t hst
    set M := stoppedProcess (fun i => {ω | ⊥ < κ' n ω}.indicator (Xv i)) (κ' n) with hMdef
    have hMc : ∀ᵐ ω ∂P, Continuous fun t => M t ω := by
      filter_upwards [hXv, hXc] with ω h1 h2
      have h3 : Continuous fun t => stoppedProcess X (κ' n) t ω := by
        have hu : (fun t => X t ω) = fun t => Xv t ω := funext h1
        exact continuousOn_univ.1 (by
          have := (WithTop.continuousOn_untopA (ι := ℝ≥0))
          refine continuousOn_univ.2 (h2.comp ?_)
          refine this.comp_continuous (WithTop.continuous_coe.min continuous_const) fun t => ?_
          exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      by_cases hpos : ⊥ < κ' n ω
      · refine h3.congr fun t => ?_
        simp only [hMdef, stoppedProcess, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < κ' n ω} from hpos), h1]
      · refine (continuous_const (y := (0 : ℝ))).congr fun t => ?_
        simp only [hMdef, stoppedProcess, Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < κ' n ω} from hpos)]
    have hae : ∀ u : ℝ≥0, (G n).indicator (stoppedProcess X (σ n) u) =ᵐ[P] (G n).indicator (stoppedProcess M (σ n) u) := by
      intro u
      filter_upwards [hXv] with ω h1
      by_cases hω : ω ∈ G n
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have hpos : ω ∈ {ω | ⊥ < κ' n ω} := lt_of_lt_of_le hω (hle ω)
        have hm : min (u : WithTop ℝ≥0) (σ n ω) ≤ u := min_le_left _ _
        have he : min (((min (u : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) (κ' n ω) =
            min (u : WithTop ℝ≥0) (σ n ω) := by
          rw [coe_untopA_of_le hm]
          exact min_eq_left ((min_le_right _ _).trans (hle ω))
        simp only [hMdef, stoppedProcess, he, Set.indicator_of_mem hpos, h1]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have ht := stopped_setIntegral_eq hM hMc (hσ.isStoppingTime n) hst
    have hs := stopped_setIntegral_eq hM hMc (hσ.isStoppingTime n) (le_refl s)
    refine ⟨(ht.1.indicator (hGm n)).congr (hae t).symm, fun B hB => ?_⟩
    rw [setIntegral_congr_ae (ℱ.le s B hB) ((hae t).mono fun ω h _ => h),
      setIntegral_congr_ae (ℱ.le s B hB) ((hae s).mono fun ω h _ => h),
      setIntegral_indicator (hGm n), setIntegral_indicator (hGm n)]
    exact ht.2 _ (hB.inter (hG n s))
  have hUm := fun n => htransfer I Y τ n hIY hIc (hτ.isStoppingTime n) (hYτ n) fun ω => min_le_left _ _
  have hac : ∀ᵐ ω ∂P, Continuous fun t => I t ω ^ 2 - a t ω := by
    filter_upwards [hIc, hgint] with ω h1 h2
    have hint : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ => ∑ i, b i s.toNNReal ω ^ 2) volume x y := by
      have h0 : ∀ x : ℝ, IntervalIntegrable (fun s : ℝ => ∑ i, b i s.toNNReal ω ^ 2) volume 0 x := by
        intro x
        rcases le_total 0 x with hx | hx
        · simpa only [Real.coe_toNNReal x hx] using h2 x.toNNReal
        · refine (intervalIntegrable_const (c := ∑ i, b i 0 ω ^ 2)).congr fun s hs => ?_
          rw [Set.uIoc_of_ge hx] at hs
          simp only [Real.toNNReal_of_nonpos hs.2]
      exact fun x y => (h0 x).symm.trans (h0 y)
    exact (h1.pow 2).sub ((intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe)
  have hVm := fun n => htransfer (fun t ω => I t ω ^ 2 - a t ω) Z ρ n hIZ hac (hρ.isStoppingTime n) (hZρ n)
    fun ω => min_le_right _ _
  -- second moments of the stopped integral
  have hsq : ∀ n, ∀ t ≤ T, ∀ᵐ ω ∂P, U n t ω ^ 2 - V n t ω =
      (G n).indicator (fun ω => a (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω) ω ∧
      (G n).indicator (fun ω => a (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω) ω ≤ a T ω := by
    intro n t ht
    filter_upwards [hamono] with ω h
    by_cases hω : ω ∈ G n
    · simp only [hU, hV, Set.indicator_of_mem hω, stoppedProcess]
      refine ⟨by ring, h _ _ (le_trans ?_ ht)⟩
      exact WithTop.coe_le_coe.1 (by rw [coe_untopA_of_le (min_le_left _ _)]; exact min_le_left _ _)
    · simp only [hU, hV, Set.indicator_of_notMem hω]
      exact ⟨by ring, ha0 T ω⟩
  have hV0 : ∀ n, ∀ t : ℝ≥0, ∫ ω, V n t ω ∂P = 0 := by
    intro n t
    have h := (hVm n 0 t zero_le).2 Set.univ MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    refine h.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [hI0] with ω h0
    have h1 : stoppedProcess (fun t ω => I t ω ^ 2 - a t ω) (σ n) 0 ω = 0 := by
      have he : min ((0 : ℝ≥0) : WithTop ℝ≥0) (σ n ω) = ((0 : ℝ≥0) : WithTop ℝ≥0) := min_eq_left bot_le
      have h2 : (((0 : ℝ≥0) : WithTop ℝ≥0).untopA : ℝ≥0) = 0 := rfl
      simp only [stoppedProcess, he, h2, h0, ha, timeIntegral, intervalIntegral.integral_same]
      ring
    simp only [Set.indicator_apply, h1, ite_self, Pi.zero_apply]
  have hUsq : ∀ n, ∀ t ≤ T, Integrable (fun ω => U n t ω ^ 2) P ∧
      ∫ ω, U n t ω ^ 2 ∂P = ∫ ω, (G n).indicator (fun ω => a (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω) ω ∂P := by
    intro n t ht
    set R : Ω → ℝ := (G n).indicator (fun ω => a (min (t : WithTop ℝ≥0) (σ n ω)).untopA ω) with hR
    have hVi : Integrable (V n t) P := (hVm n 0 t zero_le).1
    have hUi : Integrable (U n t) P := (hUm n 0 t zero_le).1
    have hRm : AEStronglyMeasurable R P :=
      ((hUi.aestronglyMeasurable.pow 2).sub hVi.aestronglyMeasurable).congr ((hsq n t ht).mono fun ω h => h.1)
    have hRi : Integrable R P := by
      refine haTi.mono' hRm ((hsq n t ht).mono fun ω h => ?_)
      rw [Real.norm_of_nonneg]
      · exact h.2
      · exact Set.indicator_nonneg (fun ω _ => ha0 _ ω) ω
    have he : (fun ω => U n t ω ^ 2) =ᵐ[P] fun ω => R ω + V n t ω :=
      (hsq n t ht).mono fun ω h => by
        have h1 := h.1
        simp only
        linarith
    refine ⟨(hRi.add hVi).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_add hRi hVi, hV0, add_zero]
  have hUb : ∀ n, ∀ t ≤ T, ∫⁻ ω, ENNReal.ofReal (U n t ω ^ 2) ∂P ≤ E := by
    intro n t ht
    rw [← haTE, ← ofReal_integral_eq_lintegral_ofReal (hUsq n t ht).1 (ae_of_all _ fun ω => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal haTi (ae_of_all _ (ha0 T)), (hUsq n t ht).2]
    refine ENNReal.ofReal_le_ofReal (integral_mono_of_nonneg
      (ae_of_all _ fun ω => Set.indicator_nonneg (fun ω _ => ha0 _ ω) ω) haTi ?_)
    exact (hsq n t ht).mono fun ω h => h.2
  -- removal of the localization
  have hev : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, ω ∈ G n ∧ min (t : WithTop ℝ≥0) (σ n ω) = t := by
    filter_upwards [hσ.tendsto_top] with ω hω t
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact ⟨lt_of_le_of_lt bot_le hn, min_eq_left hn.le⟩
  have hUlim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n => U n t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [hev] with ω hω t
    refine tendsto_const_nhds.congr' ((hω t).mono fun n hn => ?_)
    simp only [hU, Set.indicator_of_mem hn.1, stoppedProcess, hn.2]
    rfl
  have hlim : ∀ t ≤ T, Integrable (I t) P ∧ ∫⁻ ω, ENNReal.ofReal (I t ω ^ 2) ∂P ≤ E ∧
      ∀ B : Set Ω, Tendsto (fun n => ∫ ω in B, U n t ω ∂P) atTop (𝓝 (∫ ω in B, I t ω ∂P)) := fun t ht =>
    tendsto_of_sq_bound hE.ne (fun n => (hUm n 0 t zero_le).1.aestronglyMeasurable) (fun n => hUb n t ht)
      (hUlim.mono fun ω h => h t)
  have hIset : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ B, MeasurableSet[ℱ s] B →
      ∫ ω in B, I t ω ∂P = ∫ ω in B, I s ω ∂P := by
    intro s t hst htT B hB
    refine tendsto_nhds_unique ((hlim t htT).2.2 B) (((hlim s (hst.trans htT)).2.2 B).congr fun n => ?_)
    exact ((hUm n s t hst).2 B hB).symm
  set X : ℝ≥0 → Ω → ℝ := fun t ω => I (min t T) ω with hXdef
  have hXm : Martingale X ℱ P := by
    refine ⟨fun t => (hIad (min t T)).mono (ℱ.mono (min_le_left _ _)), fun s t hst => ?_⟩
    have hmin : min s T ≤ min t T := min_le_min hst le_rfl
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlim _ (min_le_right _ _)).1
      (fun B _ _ => (hlim _ (min_le_right _ _)).1.integrableOn) (fun B hB _ => ?_)
      ((hIad (min s T)).mono (ℱ.mono (min_le_left _ _))).aestronglyMeasurable).symm
    rcases le_total s T with h | h
    · rw [min_eq_left h] at hmin ⊢
      exact (hIset _ _ hmin (min_le_right _ _) B hB).symm
    · rw [min_eq_right h, min_eq_right (h.trans hst)]
  have hmean : ∫ ω, I T ω ∂P = 0 := by
    have h := hIset 0 T zero_le le_rfl Set.univ MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    exact h.trans (integral_eq_zero_of_ae hI0)
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
    filter_upwards [hIc] with ω h
    exact h.comp (continuous_id.min continuous_const)
  have hX2 : ∀ t ≤ T, MemLp (X t) 2 P := by
    intro t _
    have h := hlim (min t T) (min_le_right _ _)
    refine (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).2 ⟨h.1.aestronglyMeasurable.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact h.2.1.trans_lt hE
  have hD := doob_continuous hXm hXc T hX2
  have hXT : X T = I T := by simp only [hXdef, min_self]
  have hsupX : ∀ ω, (⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (X t ω ^ 2)) =
      ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (I t ω ^ 2) := fun ω =>
    iSup_congr fun t => iSup_congr fun ht => by simp only [hXdef, min_eq_left ht]
  rw [lintegral_congr hsupX, hXT] at hD
  have hIT := hlim T le_rfl
  -- the isometry, by domination with the maximal function
  have hiso : ∫⁻ ω, ENNReal.ofReal (I T ω ^ 2) ∂P = E := by
    set S : Ω → ℝ≥0∞ := fun ω => ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (I t ω ^ 2) with hS
    have h1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (U n T ω ^ 2) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (I T ω ^ 2) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence' S
        (fun n => ((hUm n 0 T zero_le).1.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)
        (fun n => ae_of_all _ fun ω => ?_) ?_ (hUlim.mono fun ω h => ENNReal.tendsto_ofReal ((h T).pow 2))
      · by_cases hω : ω ∈ G n
        · simp only [hU, Set.indicator_of_mem hω, stoppedProcess]
          refine le_iSup₂_of_le (f := fun (t : ℝ≥0) (_ : t ≤ T) => ENNReal.ofReal (I t ω ^ 2))
            (min (T : WithTop ℝ≥0) (σ n ω)).untopA ?_ le_rfl
          exact WithTop.coe_le_coe.1 (by rw [coe_untopA_of_le (min_le_left _ _)]; exact min_le_left _ _)
        · simp only [hU, Set.indicator_of_notMem hω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            ENNReal.ofReal_zero, zero_le]
      · exact (hD.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hIT.2.1.trans_lt hE))).ne
    have h2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (U n T ω ^ 2) ∂P) atTop (𝓝 E) := by
      have h3 : Tendsto (fun n => ∫ ω, (G n).indicator (fun ω => a (min (T : WithTop ℝ≥0) (σ n ω)).untopA ω) ω ∂P)
          atTop (𝓝 (∫ ω, a T ω ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (a T) (fun n => ?_) haTi (fun n => ?_) ?_
        · exact (((hUm n 0 T zero_le).1.aestronglyMeasurable.pow 2).sub
            (hVm n 0 T zero_le).1.aestronglyMeasurable).congr ((hsq n T le_rfl).mono fun ω h => h.1)
        · refine (hsq n T le_rfl).mono fun ω h => ?_
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun ω _ => ha0 _ ω) ω)]
          exact h.2
        · filter_upwards [hev] with ω hω
          refine tendsto_const_nhds.congr' ((hω T).mono fun n hn => ?_)
          simp only [Set.indicator_of_mem hn.1, hn.2]
          rfl
      rw [← haTE, ← ofReal_integral_eq_lintegral_ofReal haTi (ae_of_all _ (ha0 T))]
      refine (ENNReal.tendsto_ofReal h3).congr fun n => ?_
      rw [← (hUsq n T le_rfl).2]
      exact ofReal_integral_eq_lintegral_ofReal (hUsq n T le_rfl).1 (ae_of_all _ fun ω => sq_nonneg _)
    exact tendsto_nhds_unique h1 h2
  exact ⟨hXm, hmean, hiso, hiso ▸ hD⟩

end QD.ItoIsometry
