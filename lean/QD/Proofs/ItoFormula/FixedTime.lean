module

public import QD.Proofs.ItoFormula.Fixed
public import QD.Proofs.ItoFormula.Zero
public import QD.Proofs.ItoFormula.Taylor

/-!
# The real Itô formula at a fixed time

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

`QD.ItoFormula.ae_Delta_eq_zero`: in the `QD.ItoFormula.Setting`, for a fixed time `t ≥ s₀`, almost surely on `{t ≤ τ}` the
defect `QD.ItoFormula.Delta` of Itô's formula vanishes. Proof: localize jointly (`QD.ItoFormula.localization_joint`) with the
exit processes `QD.ItoFormula.Vproc`; on the event `{t ≤ Rₙ}` where the path starts in the compact `Kₙ`, replace `ψ` by a
compactly supported `C²` function `ψ'` equal to `ψ` near `Kₙ`, decompose the defect along the grid
(`QD.ItoFormula.decomp`), and conclude with Chebyshev's inequality for the `L²`-small sums and the pathwise limits
(`QD.ItoFormula.ae_abs_le_of_eventually_mem`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal ENNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {κ : Type*} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The defect of Itô's formula at time `t`. -/
noncomputable def Delta (ψ : E → ℝ) (X D : ℝ≥0 → Ω → E) (σ : κ → ℝ≥0 → Ω → E) (J : ℝ≥0 → Ω → ℝ) (s₀ t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ψ (X t ω) - ψ (X s₀ ω) - (J t ω - J s₀ ω) - ((∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ (X s.toNNReal ω) (D s.toNNReal ω)) +
    (1 / 2) * ∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ) (X s.toNNReal ω) (σ i s.toNNReal ω) (σ i s.toNNReal ω))

variable {bE : Module.Basis ι ℝ E} {U : Set E} {ψ : E → ℝ} {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {X N D : ℝ≥0 → Ω → E}
  {σ : κ → ℝ≥0 → Ω → E} {b : Option ι → κ → ℝ≥0 → Ω → ℝ} {M : Option ι → ℝ≥0 → Ω → ℝ}

/-- **The pathwise decomposition of the defect** on `{t ≤ R} ∩ G'`, where `ψ'` agrees with `ψ` to second order along the
path. -/
lemma Delta_eq {ψ' : E → ℝ} {G' : Set Ω} {R : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hb : ∀ j i s ω, b (some j) i s ω = bE.coord j (σ i s ω)) (hM : ∀ j t ω, M (some j) t ω = bE.coord j (N t ω))
    (hω : BrkPath b ω) (hG : ω ∈ G') (hst : s₀ ≤ t) (htR : (t : WithTop ℝ≥0) ≤ R ω)
    (heq : ∀ u ∈ Icc s₀ t, ψ' (X u ω) = ψ (X u ω) ∧ fderiv ℝ ψ' (X u ω) = fderiv ℝ ψ (X u ω) ∧
      fderiv ℝ (fderiv ℝ ψ') (X u ω) = fderiv ℝ (fderiv ℝ ψ) (X u ω))
    (hD : IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ t)
    (hrep : ∀ u ∈ Icc s₀ t, X u ω = X s₀ ω + (N u ω - N s₀ ω) + ∫ s in (s₀ : ℝ)..u, D s.toNNReal ω) (m : ℕ) :
    Delta ψ X D σ (M none) s₀ t ω = Q1R bE ψ' G' X s₀ t M R m ω + (1 / 2) * Q2R bE ψ' G' X s₀ t b M R m ω +
      Pd ψ' s₀ t (fun u => X u ω) (fun u => D u ω) m + (1 / 2) * Pq ψ' s₀ t (fun u => X u ω) (fun i u => σ i u ω) m +
      (1 / 2) * Pc ψ' s₀ t (fun u => X u ω) (fun u => N u ω) (fun u => D u ω) m + Rm ψ' s₀ t (fun u => X u ω) m := by
  have e1 : Delta ψ X D σ (M none) s₀ t ω = Delta ψ' X D σ (M none) s₀ t ω := by
    have hs : ∀ s ∈ uIcc (s₀ : ℝ) t, s.toNNReal ∈ Icc s₀ t := fun s hs => by
      rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hs
      exact toNNReal_mem hs
    have i1 : (∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ (X s.toNNReal ω) (D s.toNNReal ω)) =
        ∫ s in (s₀ : ℝ)..t, fderiv ℝ ψ' (X s.toNNReal ω) (D s.toNNReal ω) :=
      intervalIntegral.integral_congr fun s hs' => by simp only [(heq _ (hs s hs')).2.1]
    have i2 : (∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ) (X s.toNNReal ω) (σ i s.toNNReal ω)
        (σ i s.toNNReal ω)) = ∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ ψ') (X s.toNNReal ω)
        (σ i s.toNNReal ω) (σ i s.toNNReal ω) :=
      intervalIntegral.integral_congr fun s hs' => by simp only [(heq _ (hs s hs')).2.2]
    simp only [Delta]
    rw [← (heq t ⟨hst, le_rfl⟩).1, ← (heq s₀ ⟨le_rfl, hst⟩).1, i1, i2]
  have hd := decomp ψ' hst (fun u => X u ω) (fun u => N u ω) (fun u => D u ω) (fun i u => σ i u ω)
    (fun u => M none u ω) m (fun k => incr_eq (Df := fun u => D u ω) hst hD hrep m k)
  rw [e1]
  refine hd.trans ?_
  rw [Q1R_eq bE hM hG hst htR m, Q2R_eq bE hb hM hω hG hst htR m]

variable [FiniteDimensional ℝ E]

/-- **One localization level.** -/
theorem ae_Delta_eq_zero_of_level [IsProbabilityMeasure P] (S : Setting P ℱ W bE U ψ s₀ τ X N D σ b M) {t : ℝ≥0}
    (hst : s₀ ≤ t) {R : Ω → WithTop ℝ≥0} (hRτ : ∀ ω, R ω ≤ τ ω) {n : ℕ}
    (hDH : DiscreteHyp P (nullFiltration ℱ P) (fun a => stoppedProcess (M a) R)
      (fun a a' => stoppedProcess (brk b a a') R) n)
    (hVb : ∀ᵐ ω ∂P, ∀ e (u : ℝ≥0), s₀ ≤ u → (u : WithTop ℝ≥0) ≤ R ω → Vproc U X s₀ τ e s₀ ω ≤ n →
      Vproc U X s₀ τ e u ω ≤ n) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ R ω → (∀ e, Vproc U X s₀ τ e s₀ ω ≤ n) → Delta ψ X D σ (M none) s₀ t ω = 0 := by
  set G' : Set Ω := {ω | ∀ e, Vproc U X s₀ τ e s₀ ω ≤ n} with hG'def
  have hG' : MeasurableSet[ℱ s₀] G' := by
    have e : G' = ⋂ e, {ω | Vproc U X s₀ τ e s₀ ω ≤ n} := by ext ω; simp [hG'def]
    rw [e]
    exact MeasurableSet.iInter fun e => measurableSet_le (measurable_Vproc S.hX S.hτ e le_rfl) measurable_const
  obtain ⟨ψ', hψc, hψs, V, hVo, hKV, hEq⟩ := exists_cutoff S.hU S.hψ (isCompact_Kset U n) (Kset_subset U n)
  have hBrk : ∀ᵐ ω ∂P, BrkPath b ω := S.hJ.ae_brk_eq
  -- the path stays in `Kₙ` up to `R` on `G'`
  have hK : ∀ᵐ ω ∂P, ω ∈ G' → ∀ u ∈ tset s₀ (R ω), X u ω ∈ Kset U n := by
    filter_upwards [hVb, S.ae_contX] with ω hω hX hG u hu
    have hu' : u ∈ tset s₀ (τ ω) := tset_mono (hRτ ω) hu
    exact mem_Kset_of_Vproc S.hU hu' (hX.2 u hu') fun e => hω e u hu.1 hu.2 (hG e)
  have hder : ∀ x ∈ Kset U n, ψ' x = ψ x ∧ fderiv ℝ ψ' x = fderiv ℝ ψ x ∧
      fderiv ℝ (fderiv ℝ ψ') x = fderiv ℝ (fderiv ℝ ψ) x := fun x hx =>
    ⟨hEq (hKV hx), fderiv_eq_of_eqOn hVo hEq (hKV hx)⟩
  have hkey : ∀ᵐ ω ∂P, ω ∈ G' → ∀ u ∈ Icc s₀ t, (u : WithTop ℝ≥0) ≤ R ω → ∀ i,
      b none i u ω = fderiv ℝ ψ' (X u ω) (σ i u ω) := by
    filter_upwards [hK, S.hbJ] with ω hKω hbJ hG u hu huR i
    rw [hbJ i u hu.1 (huR.trans (hRτ ω)), (hder _ (hKω hG u ⟨hu.1, huR⟩)).2.1]
  have hc1 : Continuous (fderiv ℝ ψ') := hψc.continuous_fderiv (by norm_num)
  have hZc : ∀ᵐ ω ∂P, ω ∈ G' → Continuous fun u => fderiv ℝ ψ' (X (clampTime s₀ u (R ω)) ω) := by
    filter_upwards [S.ae_contX] with ω hX _
    exact continuous_comp_clampTime (f := fun v => fderiv ℝ ψ' (X v ω)) (hc1.comp_continuousOn hX.1) (hRτ ω)
  have hmono := ae_mono_stopped (R := R) hBrk
  have hcM : ∀ᵐ ω ∂P, ∀ a, ContinuousOn (fun u => stoppedProcess (M a) R u ω) (Icc s₀ t) := by
    filter_upwards [S.ae_contM] with ω hω a
    exact (continuous_stoppedProcess_path (hω a) R).continuousOn
  have hcβ : ∀ᵐ ω ∂P, ∀ a a', ContinuousOn (fun u => stoppedProcess (brk b a a') R u ω) (Icc s₀ t) := by
    filter_upwards [S.hJ.continuous_brk] with ω hω a a'
    exact (continuous_stoppedProcess_path (hω a a') R).continuousOn
  have hvar := ae_var_stopped hBrk hDH.bddβ s₀ t
  have hQ1 := tendsto_Q1R hDH S.hX hψc hψs hG' hst S.hb hBrk hkey hZc
  have hQ2 := tendsto_Q2R (bE := bE) hDH S.hX hψc hψs hG' hst hmono hcM hcβ _ hvar
  have hSR := integral_SR_sq_le (s₀ := s₀) (t := t) hDH hmono
  -- constants
  set CE := ∑ j, ‖bE j‖ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := Finset.sum_nonneg fun j _ => sq_nonneg _
  set B : ℝ := 16 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set card : ℝ := (Fintype.card ι : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  set Gn : Set Ω := {ω | (t : WithTop ℝ≥0) ≤ R ω ∧ ω ∈ G'} with hGn
  -- the defect is at most `δ` on `Gn`
  have hδ : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ω ∈ Gn → |Delta ψ X D σ (M none) s₀ t ω| ≤ δ := by
    intro δ hδ
    refine ae_abs_le_of_eventually_mem fun η hη => ?_
    set c : ℝ := δ / 8 with hc
    have hc0 : 0 < c := by positivity
    set L : ℝ := 3 * (card + 1) * B / η + 1 with hL
    have hL1 : 1 ≤ L := le_add_of_nonneg_left (by positivity)
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    set ε : ℝ := δ / (4 * (2 * CE * (card * L) + 1)) with hε
    have hden : 0 < 4 * (2 * CE * (card * L) + 1) := by positivity
    have hε0 : 0 < ε := div_pos hδ hden
    refine ⟨fun m => {ω | c ≤ |Q1R bE ψ' G' X s₀ t M R m ω|} ∪ {ω | c ≤ |Q2R bE ψ' G' X s₀ t b M R m ω|} ∪
      ⋃ j, {ω | L ≤ |SR s₀ t M R j m ω|}, ?_, ?_⟩
    · -- the measure of the exceptional sets
      have hev1 := hQ1.eventually (Iic_mem_nhds (show (0 : ℝ) < η / 3 * c ^ 2 by positivity))
      have hev2 := hQ2.eventually (Iic_mem_nhds (show (0 : ℝ) < η / 3 * c ^ 2 by positivity))
      filter_upwards [hev1, hev2] with m h1 h2
      have hA1 : P {ω | c ≤ |Q1R bE ψ' G' X s₀ t M R m ω|} ≤ ENNReal.ofReal (η / 3) := by
        refine (measure_le_abs_le ((isBdd_Q1R hDH hψc hψs m).integrable_sq (aesm_Q1R hDH S.hX hψc hG' m))
          hc0).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [div_le_iff₀ (by positivity)]
        exact h1
      have hA2 : P {ω | c ≤ |Q2R bE ψ' G' X s₀ t b M R m ω|} ≤ ENNReal.ofReal (η / 3) := by
        refine (measure_le_abs_le ((isBdd_Q2R hDH hψc hψs m).integrable_sq (aesm_Q2R hDH S.hX hψc hG' m))
          hc0).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [div_le_iff₀ (by positivity)]
        exact h2
      have hy : B / L ^ 2 ≤ η / (3 * (card + 1)) := by
        have h1 : B / L ^ 2 ≤ B / L := div_le_div_of_nonneg_left hB0 hL0 (by nlinarith)
        refine h1.trans ?_
        rw [div_le_div_iff₀ hL0 (by positivity)]
        have hηL : η * L = 3 * (card + 1) * B + η := by
          rw [hL]
          field_simp
        nlinarith [hηL]
      have hA3 : ∀ j, P {ω | L ≤ |SR s₀ t M R j m ω|} ≤ ENNReal.ofReal (η / (3 * (card + 1))) := by
        intro j
        refine (measure_le_abs_le ((isBdd_SR hDH j m).integrable_sq (aesm_SR hDH j m)) hL0).trans
          (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (hSR j m) (by positivity)).trans hy))
      have hU3 : P (⋃ j, {ω | L ≤ |SR s₀ t M R j m ω|}) ≤ ENNReal.ofReal (card * (η / (3 * (card + 1)))) := by
        refine (measure_iUnion_fintype_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => hA3 j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hcard0, hcard,
          ENNReal.ofReal_natCast]
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add ((measure_union_le _ _).trans (add_le_add hA1 hA2)) hU3).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : card * (η / (3 * (card + 1))) ≤ η / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · -- pathwise: a large defect forces the exceptional sets
      filter_upwards [hBrk, hK, S.hD, S.hrep, S.ae_contX, S.ae_contN] with ω hω hKω hDω hrepω hXω hNω hGω hlarge
      obtain ⟨htR, hG⟩ := hGω
      have hIcc : ∀ u ∈ Icc s₀ t, u ∈ tset s₀ (τ ω) := fun u hu =>
        ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans (htR.trans (hRτ ω))⟩
      have hIccR : ∀ u ∈ Icc s₀ t, u ∈ tset s₀ (R ω) := fun u hu => ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans htR⟩
      have heq : ∀ u ∈ Icc s₀ t, ψ' (X u ω) = ψ (X u ω) ∧ fderiv ℝ ψ' (X u ω) = fderiv ℝ ψ (X u ω) ∧
          fderiv ℝ (fderiv ℝ ψ') (X u ω) = fderiv ℝ (fderiv ℝ ψ) (X u ω) := fun u hu =>
        hder _ (hKω hG u (hIccR u hu))
      have hrep' : ∀ u ∈ Icc s₀ t, X u ω = X s₀ ω + (N u ω - N s₀ ω) + ∫ s in (s₀ : ℝ)..u, D s.toNNReal ω :=
        fun u hu => (hrepω u (hIcc u hu)).1
      have hx : ContinuousOn (fun u => X u ω) (Icc s₀ t) := hXω.1.mono fun u hu => hIcc u hu
      have hD' := hDω t
      have hσ : ∀ i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σ i s.toNNReal ω) *
          bE.coord j' (σ i s.toNNReal ω)) volume s₀ t := fun i j j' => by
        have := hω.intervalIntegrable (some j) (some j') i s₀ t
        simpa only [S.hb] using this
      have hPd := tendsto_Pd (Df := fun u => D u ω) hψc hst hx hD'
      have hPq := tendsto_Pq bE (σf := fun i u => σ i u ω) hψc hst hx hσ
      have hPc := tendsto_Pc (x := fun u => X u ω) (Df := fun u => D u ω) hψc hψs hst hNω.continuousOn hD'
      have hRm := eventually_abs_Rm_le bE (Df := fun u => D u ω) (Nf := fun u => N u ω) hψc hψs hst hx hD' hrep' hε0
      have hsmall : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ m in atTop, |f m| ≤ δ / 8 := fun hf => by
        have := hf.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < δ / 8 by positivity))
        filter_upwards [this] with m hm
        rwa [Real.dist_eq, sub_zero] at hm
      filter_upwards [hsmall hPd, hsmall hPq, hsmall hPc, hRm] with m h1 h2 h3 h4
      by_contra hE
      simp only [Set.mem_union, mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_le] at hE
      obtain ⟨⟨hq1, hq2⟩, hs⟩ := hE
      have hdec := Delta_eq S.hb S.hM hω hG hst htR heq hD' hrep' m
      have hS : ∑ j, ∑ k ∈ range (m + 1), (bE.coord j (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω)) ^ 2 ≤
          card * L := by
        calc ∑ j, ∑ k ∈ range (m + 1), (bE.coord j (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω)) ^ 2
            = ∑ j, SR s₀ t M R j m ω := Finset.sum_congr rfl fun j _ => (SR_eq bE S.hM hst htR j m).symm
          _ ≤ ∑ _j : ι, L := Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hs j).le
          _ = card * L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hR4 : |Rm ψ' s₀ t (fun u => X u ω) m| ≤ δ / 4 := by
        refine h4.trans ?_
        calc ε * (2 * CE * ∑ j, ∑ k ∈ range (m + 1),
              (bE.coord j (N (grid s₀ t m (k + 1)) ω - N (grid s₀ t m k) ω)) ^ 2 + 1)
            ≤ ε * (2 * CE * (card * L) + 1) := by gcongr
          _ = δ / 4 := by
              rw [hε]
              field_simp
      rw [abs_lt] at hq1 hq2
      rw [abs_le] at h1 h2 h3 hR4
      have hlt : |Delta ψ X D σ (M none) s₀ t ω| < δ := by
        rw [hdec, abs_lt]
        constructor <;> linarith [hq1.1, hq1.2, hq2.1, hq2.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hR4.1, hR4.2]
      exact absurd hlarge (not_lt.2 hlt.le)
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ω ∈ Gn → |Delta ψ X D σ (M none) s₀ t ω| ≤ 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => hδ _ (by positivity)
  filter_upwards [hall] with ω hω htR hG
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
  exact absurd (hω k ⟨htR, hG⟩) (not_le.2 hk)

/-- **The real Itô formula at a fixed time.** -/
theorem ae_Delta_eq_zero [IsProbabilityMeasure P] (S : Setting P ℱ W bE U ψ s₀ τ X N D σ b M) {t : ℝ≥0}
    (hst : s₀ ≤ t) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → Delta ψ X D σ (M none) s₀ t ω = 0 := by
  have hVc : ∀ e, ∀ᵐ ω ∂P, ContinuousOn (fun u => Vproc U X s₀ τ e u ω) (Ici s₀) := fun e => by
    filter_upwards [S.ae_contX] with ω hω
    exact (continuous_Vproc hω.1 hω.2 S.hU e).continuousOn
  obtain ⟨R, -, hRτ, hDH, hVb, -, hRev⟩ := localization_joint S.hJ (Vproc U X s₀ τ) (fun _ => s₀)
    (fun e _ hu => measurable_Vproc S.hX S.hτ e hu) hVc τ S.hτ
  have hlev : ∀ n : ℕ, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ R n ω → (∀ e, Vproc U X s₀ τ e s₀ ω ≤ n) →
      Delta ψ X D σ (M none) s₀ t ω = 0 := fun n =>
    ae_Delta_eq_zero_of_level S hst (hRτ n) (hDH n) (hVb.mono fun _ h e u hu1 hu2 h0 => h n e u hu1 hu2 h0)
  filter_upwards [ae_all_iff.2 hlev, hRev] with ω hω hev htτ
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ e, Vproc U X s₀ τ e s₀ ω ≤ n :=
    eventually_all.2 fun e => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n, hn1, hn2⟩ := ((hev t htτ).and h2).exists
  exact hω n hn1 hn2

end QD.ItoFormula
