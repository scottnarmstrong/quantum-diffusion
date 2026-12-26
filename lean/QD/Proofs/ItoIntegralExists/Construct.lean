module

public import QD.Proofs.ItoIntegralExists.Stop
public import QD.Proofs.ItoIntegralExists.NF
public import QD.Proofs.ItoIntegralExists.Trunc

/-!
# Construction of the Itô integral of a locally square integrable integrand

`gloc b n = stopF (θ n) b'` is an `H²` integrand (energy at most `n + 1`), `Iloc n` its integral; by the stopping theorem,
`(Iloc m)^{θ n} = Iloc n` for `n ≤ m`, and `Yint = progVersion Iloc` glues them: `Yint^{θ n} = Iloc n`. Then `Yint`, `Yint² - ∫ ∑ bᵢ²`
and `Yint Wᵢ - ∫ bᵢ` are continuous local martingales (the brackets of `H2b`, and `W_i^{n+1}` as a simple integral), so `Yint`
satisfies the characterization `QD.IsItoIntegralReal`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem progVersion_eq_of_eventually {X : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} {N : ℕ}
    (hN : ∀ n, N ≤ n → ∀ s ≤ t, X n s ω = X N s ω) (hc : Continuous fun s ↦ X N s ω) :
    progVersion X t ω = X N t ω := by
  unfold progVersion
  have h1 : Tendsto (fun n ↦ X N (dyadicFloor n t) ω) atTop (𝓝 (X N t ω)) :=
    (hc.tendsto t).comp (tendsto_dyadicFloor t)
  refine (h1.congr' ?_).limsup_eq
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN n hn _ (dyadicFloor_le n t)).symm

theorem stop_ind_eq_of_pos {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ⊥ < τ ω) (t : ℝ≥0) :
    stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ t ω = stoppedProcess X τ t ω := by
  simp only [stoppedProcess, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]

theorem stoppedProcess_eq_of_le {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stoppedProcess X τ t ω = X t ω := by
  simp only [stoppedProcess, min_eq_left h, untopA_coe]

theorem intervalIntegrable_of_sq {h : ℝ → ℝ} (hm : Measurable h) {t : ℝ≥0}
    (h2 : IntervalIntegrable (fun s ↦ h s ^ 2) volume 0 t) : IntervalIntegrable h volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)] at h2 ⊢
  have hL : MemLp h 2 (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h2
  exact hL.integrable (by norm_num)

variable [Fintype κ] {b : κ → ℝ≥0 → Ω → ℝ}

/-- The localized integrands `stopF (θ n) b'`. -/
noncomputable def gloc (b : κ → ℝ≥0 → Ω → ℝ) (n : ℕ) : κ → ℝ≥0 → Ω → ℝ := stopF (theta b n) (trunc b)

theorem isH2_gloc (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (n : ℕ) :
    IsH2 ℱ P (gloc b n) ((n : ℝ≥0) + 1) := by
  have := bm_prob hW
  have hprog : ∀ i, IsStronglyProgressive ℱ (gloc b n i) := fun i ↦
    isStronglyProgressive_stop (progressive_trunc hb i) (isStoppingTime_theta hb n)
  refine ⟨hprog, fun i s ω hs ↦ ?_, ?_⟩
  · simp only [gloc, stopF]
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    have : (s : WithTop ℝ≥0) ≤ (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := le_trans h (theta_le b n ω)
    exact absurd (WithTop.coe_le_coe.mp this) (not_le.mpr hs)
  · have hF : Measurable fun p : ℝ × Ω ↦ ENNReal.ofReal (∑ i, gloc b n i p.1.toNNReal p.2 ^ 2) :=
      (Finset.measurable_sum _ fun i _ ↦ (measurable_toNNReal_uncurry (hprog i)).pow_const 2).ennreal_ofReal
    have hin : ∀ ω, ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (∑ i, gloc b n i r.toNNReal ω ^ 2) ≤ (n : ℝ≥0∞) + 1 := by
      intro ω
      have htop : theta b n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (theta_le b n ω)
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop
      calc ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (∑ i, gloc b n i r.toNNReal ω ^ 2)
          ≤ ∫⁻ r in Set.Ici (0 : ℝ), (Set.Iic (u : ℝ)).indicator
              (fun r ↦ ENNReal.ofReal (sqSum (trunc b) r.toNNReal ω)) r := by
            refine lintegral_mono fun r ↦ ?_
            by_cases hr : r ≤ u
            · rw [Set.indicator_of_mem (show r ∈ Set.Iic (u : ℝ) from hr)]
              exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ sq_indicator_le ω)
            · rw [Set.indicator_of_notMem (show r ∉ Set.Iic (u : ℝ) from hr)]
              have hc : ¬ ((r.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω := by
                rw [← hu, WithTop.coe_le_coe]
                exact fun h ↦ hr (Real.toNNReal_le_iff_le_coe.mp h)
              have hz : ∀ i, gloc b n i r.toNNReal ω = 0 := fun i ↦
                Set.indicator_of_notMem (show ω ∉ {ω' | ((r.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ theta b n ω'} from hc) _
              simp [hz]
        _ = Afun b u ω := by
            rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ici]
            rfl
        _ ≤ (n : ℝ≥0∞) + 1 := Afun_le_of_le_theta hb hu.le
    unfold en tpm
    rw [lintegral_prod_symm' _ hF]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hin)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top P _)

/-- The `H²` integrals of the localized integrands. -/
noncomputable def Iloc (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (n : ℕ) :
    ℝ≥0 → Ω → ℝ :=
  (exists_isH2Int hW (isH2_gloc hW hb n)).choose

theorem isH2Int_Iloc (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (n : ℕ) :
    IsH2Int P ℱ W (gloc b n) (Iloc hW hb n) :=
  (exists_isH2Int hW (isH2_gloc hW hb n)).choose_spec

theorem stopF_gloc (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {n m : ℕ} (hnm : n ≤ m) :
    stopF (theta b n) (gloc b m) = gloc b n := by
  funext i s ω
  simp only [gloc, stopF, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1.trans (theta_mono hb ω hnm)) h2
  · rfl

theorem Iloc_local (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {n m : ℕ}
    (hnm : n ≤ m) : ∀ᵐ ω ∂P, ∀ t, stoppedProcess (Iloc hW hb m) (theta b n) t ω = Iloc hW hb n t ω :=
  IsH2Int.stop hW (isH2Int_Iloc hW hb m) (isH2_gloc hW hb m) (isStoppingTime_theta hb n)
    (by rw [stopF_gloc hb hnm]; exact isH2Int_Iloc hW hb n)

/-- The glued integral. -/
noncomputable def Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) : ℝ≥0 → Ω → ℝ :=
  progVersion (Iloc hW hb)

/-- The good paths. -/
def GoodPath (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (ω : Ω) : Prop :=
  (∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) ∧
    (∀ n m, n ≤ m → ∀ t, stoppedProcess (Iloc hW hb m) (theta b n) t ω = Iloc hW hb n t ω) ∧
    ∀ n, Continuous fun t ↦ Iloc hW hb n t ω

theorem ae_goodPath (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    ∀ᵐ ω ∂P, GoodPath hW hb ω := by
  have hloc : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → ∀ t, stoppedProcess (Iloc hW hb m) (theta b n) t ω = Iloc hW hb n t ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    by_cases h : n ≤ m
    · filter_upwards [Iloc_local hW hb h] with ω hω _ using hω
    · exact ae_of_all _ fun ω h' ↦ absurd h' h
  filter_upwards [hint, hloc, ae_all_iff.mpr fun n ↦ (isH2Int_Iloc hW hb n).cont] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem Yint_eq (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hω : GoodPath hW hb ω) {t : ℝ≥0} {N : ℕ} (htN : (t : WithTop ℝ≥0) ≤ theta b N ω) :
    Yint hW hb t ω = Iloc hW hb N t ω := by
  refine progVersion_eq_of_eventually (fun n hn s hs ↦ ?_) (hω.2.2 N)
  have h := hω.2.1 N n hn s
  rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htN)] at h

theorem Yint_stop_eq (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hω : GoodPath hW hb ω) (n : ℕ) (t : ℝ≥0) :
    stoppedProcess (Yint hW hb) (theta b n) t ω = Iloc hW hb n t ω := by
  have h1 : stoppedProcess (Yint hW hb) (theta b n) t ω =
      Yint hW hb (min (t : WithTop ℝ≥0) (theta b n ω)).untopA ω := rfl
  rw [h1, Yint_eq hW hb hω (coe_untopA_min_le t _)]
  exact hω.2.1 n n le_rfl t

theorem continuous_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hω : GoodPath hW hb ω) : Continuous fun t ↦ Yint hW hb t ω := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hev := (WithTop.tendsto_nhds_top_iff _).mp (tendsto_theta_of_good hb hω.1) (t₀ + 1)
  obtain ⟨N, hN⟩ := hev.exists
  refine ((hω.2.2 N).continuousAt).congr ?_
  filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
  have h' : (t : WithTop ℝ≥0) ≤ ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr ht
  exact (Yint_eq hW hb hω (h'.trans hN.le)).symm

theorem progressive_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i)) :
    IsStronglyProgressive ℱ (Yint hW hb) :=
  isStronglyProgressive_progVersion fun n ↦ (isH2Int_Iloc hW hb n).prog.stronglyAdapted

/-! ### `W` stopped at an integer time as a simple integral -/

/-- The coefficients of `Wᵢ^T`. -/
noncomputable def unitCoeff [DecidableEq κ] (i : κ) (T : ℕ) (k : ℕ) (j : κ) (_ω : Ω) : ℝ :=
  if j = i ∧ k < T then 1 else 0

omit [Fintype κ] in
theorem isSimple_unit [DecidableEq κ] (i : κ) (T : ℕ) : IsSimple ℱ 0 T (unitCoeff (Ω := Ω) i T) := by
  refine ⟨⟨fun k j ↦ measurable_const, 1, fun k j ω ↦ ?_⟩, fun k hk j ω ↦ ?_⟩
  · simp only [unitCoeff]
    split_ifs <;> simp
  · simp [unitCoeff, not_lt.mpr hk]

theorem dyadicGrid_zero_level (k : ℕ) : dyadicGrid 0 k = k := by
  apply NNReal.eq
  rw [coe_dyadicGrid]
  simp

theorem cellInt_unit [DecidableEq κ] (i : κ) (T : ℕ) (t : ℝ≥0) (ω : Ω) :
    cellInt (dyadicGrid 0) T (unitCoeff i T) W t ω = W i (min t T) ω - W i 0 ω := by
  unfold cellInt
  have h1 : ∀ k ∈ Finset.range T, ∑ j, unitCoeff i T k j ω *
      (W j (min t (dyadicGrid 0 (k + 1))) ω - W j (min t (dyadicGrid 0 k)) ω) =
      W i (min t (dyadicGrid 0 (k + 1))) ω - W i (min t (dyadicGrid 0 k)) ω := by
    intro k hk
    simp [unitCoeff, Finset.mem_range.mp hk]
  rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun k ↦ W i (min t (dyadicGrid 0 k)) ω), dyadicGrid_zero,
    dyadicGrid_zero_level]
  simp

omit [Fintype κ] in
theorem stepProc_unit [DecidableEq κ] (i : κ) {T : ℕ} (hT : 1 ≤ T) (j : κ) {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
    stepProc 0 (unitCoeff (Ω := Ω) i T) j s ω = if j = i then 1 else 0 := by
  have hlt : cellIdx 0 s < T := by
    unfold cellIdx
    have : ⌈(2 ^ 0 : ℝ) * (s : ℝ)⌉₊ ≤ T := Nat.ceil_le.mpr (by simpa using (show (s : ℝ) ≤ T by exact_mod_cast hs))
    omega
  simp [stepProc, unitCoeff, hlt]

end QD.ItoIntegralExists
