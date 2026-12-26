module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.SupermartingaleMaximal
public import Mathlib.Probability.Martingale.OptionalStopping
public import QD.Lib.Sampling

/-!
# Ville's maximal inequality for a nonnegative Itô process with nonpositive drift

`U t = Z s₀ + (N t - N s₀)` dominates `Z` on `[s₀, τ]`. Along a localizing sequence, the value of the stopped `U` at
`min τ T` is a nonnegative integrable variable on the events `A ∩ {s₀ ≤ τ} ∩ {Z s₀ ≤ K}`; its conditional expectations on a
finite time grid form a nonnegative martingale equal to the stopped `U` before `τ` (optional sampling). Doob's inequality on the
grid, the limit along the localizing sequence, then finer grids, give the bound.
-/

public section

open MeasureTheory ProbabilityTheory Filter QD.Lib.Sampling
open scoped NNReal ENNReal Topology

namespace QD.SupermartingaleMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The stopped process of a localizing step. -/
noncomputable def localized (Y : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (fun i => {ω | ⊥ < ρ ω}.indicator (Y i)) ρ

lemma localized_of_lt {Y : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} {ω : Ω} {s₀ t : ℝ≥0} (h : (s₀ : WithTop ℝ≥0) < ρ ω)
    (ht : s₀ ≤ t) : ∃ r : ℝ≥0, (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) ∧ s₀ ≤ r ∧
      localized Y ρ t ω = Y r ω := by
  have hne : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  have hbot : ω ∈ {ω | ⊥ < ρ ω} := lt_of_le_of_lt bot_le h
  refine ⟨r, hr, ?_, ?_⟩
  · have : (s₀ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := hr ▸ le_min (WithTop.coe_le_coe.2 ht) h.le
    exact WithTop.coe_le_coe.1 this
  · simp only [localized, stoppedProcess, ← hr, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
      Set.indicator_of_mem hbot]

lemma localized_of_le {Y : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} {ω : Ω} {s₀ t : ℝ≥0} (h : ρ ω ≤ (s₀ : WithTop ℝ≥0))
    (ht : s₀ ≤ t) : localized Y ρ t ω = localized Y ρ s₀ ω := by
  have h' : ρ ω ≤ (t : WithTop ℝ≥0) := h.trans (WithTop.coe_le_coe.2 ht)
  simp only [localized, stoppedProcess, min_eq_right h, min_eq_right h']

lemma continuous_localized {Y : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : Continuous fun t => Y t ω) :
    Continuous fun t => localized Y ρ t ω := by
  by_cases hbot : ω ∈ {ω | ⊥ < ρ ω}
  · simp only [localized, stoppedProcess, Set.indicator_of_mem hbot]
    refine h.comp ?_
    by_cases htop : ρ ω = ⊤
    · simpa only [htop, min_top_right, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        using continuous_id'
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
      simpa only [← ha, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        using continuous_id'.min continuous_const
  · simp only [localized, stoppedProcess, Set.indicator_of_notMem hbot]
    exact continuous_const

/-- The bound on one finite time grid `s₀ + k / 2 ^ m`, `k ≤ m * 2 ^ m`. -/
noncomputable def gridTime (s₀ : ℝ≥0) (m k : ℕ) : ℝ≥0 := s₀ + k / 2 ^ m

/-- The event that `U` exceeds `c` at a grid time of order `m` not after `τ`. -/
def gridEvent (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (c : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ k ≤ m * 2 ^ m, (gridTime s₀ m k : WithTop ℝ≥0) ≤ τ ω ∧ c < U (gridTime s₀ m k) ω}

lemma monotone_gridEvent (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    Monotone (gridEvent s₀ τ U c) := by
  refine monotone_nat_of_le_succ fun m ω ⟨k, hk, h⟩ => ?_
  have hg : gridTime s₀ (m + 1) (2 * k) = gridTime s₀ m k := by
    rw [gridTime, gridTime, pow_succ', Nat.cast_mul, Nat.cast_two, mul_div_mul_left _ _ two_ne_zero]
  refine ⟨2 * k, ?_, by rwa [hg]⟩
  calc 2 * k ≤ 2 * (m * 2 ^ m) := Nat.mul_le_mul_left 2 hk
    _ = m * 2 ^ (m + 1) := by ring
    _ ≤ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)

lemma exists_mem_gridEvent {s₀ t : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {U : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω}
    (hU : Continuous fun t => U t ω) (hst : s₀ ≤ t) (htτ : (t : WithTop ℝ≥0) ≤ τ ω) (hc : c < U t ω) :
    ∃ m, ω ∈ gridEvent s₀ τ U c m := by
  set d : ℝ≥0 := t - s₀ with hd
  set k : ℕ → ℕ := fun m => ⌊d * 2 ^ m⌋₊ with hk
  have hle : ∀ m, gridTime s₀ m (k m) ≤ t := by
    intro m
    have : (k m : ℝ≥0) / 2 ^ m ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le zero_le
    exact (add_le_add le_rfl this).trans (add_tsub_cancel_of_le hst).le
  have hge : ∀ m, t ≤ gridTime s₀ m (k m) + (1 / 2) ^ m := by
    intro m
    have : d ≤ (k m : ℝ≥0) / 2 ^ m + (1 / 2) ^ m := by
      rw [one_div, inv_pow, inv_eq_one_div, ← add_div, le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    rw [gridTime, add_assoc, ← add_tsub_cancel_of_le hst]
    exact add_le_add le_rfl this
  have htend : Tendsto (fun m => gridTime s₀ m (k m)) atTop (𝓝 t) := by
    have h : Tendsto (fun m : ℕ => t - (1 / 2 : ℝ≥0) ^ m) atTop (𝓝 (t - 0)) :=
      tendsto_const_nhds.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    rw [tsub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun m => tsub_le_iff_right.2 (hge m)) hle
  have hev : ∀ᶠ m in atTop, c < U (gridTime s₀ m (k m)) ω :=
    ((hU.tendsto t).comp htend).eventually (lt_mem_nhds hc)
  obtain ⟨m, hm, hdm⟩ := (hev.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop d)).exists
  refine ⟨m, k m, ?_, (WithTop.coe_le_coe.2 (hle m)).trans htτ, hm⟩
  refine Nat.floor_le_of_le ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  exact mul_le_mul_left hdm _

/-- Doob's inequality on the grid of order `m`, for one localized process `X`. -/
lemma measure_grid_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Z₀ : Ω → ℝ} (hZ₀ : Measurable[ℱ s₀] Z₀) {B : Set Ω} (hB : MeasurableSet[ℱ s₀] B)
    (hBτ : ∀ ω ∈ B, (s₀ : WithTop ℝ≥0) ≤ τ ω) (hZint : Integrable (B.indicator Z₀) P)
    (hfinal : ∀ᵐ ω ∂P, ω ∈ B → ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω → 0 ≤ X t ω - X s₀ ω + Z₀ ω)
    (m : ℕ) {c : ℝ} (hc0 : 0 < c) :
    ∃ F : Set Ω, P F ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (∫ ω in B, Z₀ ω ∂P) ∧
      ∀ᵐ ω ∂P, ω ∈ B → (∃ k ≤ m * 2 ^ m, (gridTime s₀ m k : WithTop ℝ≥0) ≤ τ ω ∧
        c < X (gridTime s₀ m k) ω - X s₀ ω + Z₀ ω) → ω ∈ F := by
  set K : ℕ := m * 2 ^ m with hK
  set T : ℝ≥0 := s₀ + m with hT
  have hsT : s₀ ≤ T := le_self_add
  set g : ℕ → ℝ≥0 := fun k => gridTime s₀ m (min k K) with hg
  have hsg : ∀ k, s₀ ≤ g k := fun k => le_self_add
  have hgT : ∀ k, g k ≤ T := by
    intro k
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ (by positivity)]
    calc ((min k K : ℕ) : ℝ≥0) ≤ (K : ℝ≥0) := Nat.cast_le.2 (min_le_right _ _)
      _ = m * 2 ^ m := by rw [hK, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  have hgmono : Monotone g := by
    intro i j hij
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.2 (min_le_min hij le_rfl)) zero_le)
  -- the stopping time `min τ T`, kept above `s₀`
  set σ : Ω → ℝ≥0 := fun ω => (max (min (τ ω) (T : WithTop ℝ≥0)) (s₀ : WithTop ℝ≥0)).untopA with hσ
  have hσcoe : ∀ ω, (σ ω : WithTop ℝ≥0) = max (min (τ ω) (T : WithTop ℝ≥0)) (s₀ : WithTop ℝ≥0) := by
    intro ω
    have hne : max (min (τ ω) (T : WithTop ℝ≥0)) (s₀ : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T))
        (max_le (min_le_right _ _) (WithTop.coe_le_coe.2 hsT))
    rw [hσ]
    simp only [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
  have hσst : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0) := by
    simp only [hσcoe]
    exact (hτ.min_const T).max (isStoppingTime_const ℱ s₀)
  have hsσ : ∀ ω, s₀ ≤ σ ω := fun ω => WithTop.coe_le_coe.1 (hσcoe ω ▸ le_max_right _ _)
  have hσT : ∀ ω, σ ω ≤ T := fun ω =>
    WithTop.coe_le_coe.1 (hσcoe ω ▸ max_le (min_le_right _ _) (WithTop.coe_le_coe.2 hsT))
  have hσsamp := integrable_and_setIntegral_eq_of_stopping hX hc hσst hsT hsσ hσT
  have hBm : MeasurableSet B := ℱ.le s₀ B hB
  set V : Ω → ℝ := B.indicator fun ω => X (σ ω) ω - X s₀ ω + Z₀ ω with hV
  have hint : ∀ (Y : Ω → ℝ), Integrable Y P → Integrable (B.indicator fun ω => Y ω - X s₀ ω + Z₀ ω) P := by
    intro Y hY
    refine (((hY.sub (hX.integrable s₀)).indicator hBm).add hZint).congr (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ B <;> simp [h]
  have hVint : Integrable V P := hint _ hσsamp.1
  have hV0 : 0 ≤ᵐ[P] V := by
    filter_upwards [hfinal] with ω hω
    by_cases h : ω ∈ B
    · simp only [hV, Set.indicator_of_mem h, Pi.zero_apply]
      refine hω h _ (hsσ ω) ?_
      rw [hσcoe]
      exact max_le (min_le_left _ _) (hBτ ω h)
    · simp [hV, h]
  have hsplit : ∀ (Y : Ω → ℝ), Integrable Y P → ∀ C : Set Ω, C ⊆ B → MeasurableSet C →
      ∫ ω in C, (Y ω - X s₀ ω + Z₀ ω) ∂P = (∫ ω in C, Y ω ∂P) - (∫ ω in C, X s₀ ω ∂P) + ∫ ω in C, Z₀ ω ∂P := by
    intro Y hY C hCB hC
    have hZC : IntegrableOn Z₀ C P :=
      hZint.integrableOn.congr_fun (fun ω h => Set.indicator_of_mem (hCB h) _) hC
    have h₁ : Integrable (fun ω => Y ω - X s₀ ω) (P.restrict C) :=
      hY.integrableOn.sub (hX.integrable s₀).integrableOn
    rw [integral_add h₁ hZC, integral_sub hY.integrableOn (hX.integrable s₀).integrableOn]
  have hVtot : ∫ ω, V ω ∂P = ∫ ω in B, Z₀ ω ∂P := by
    rw [hV, integral_indicator hBm, hsplit _ hσsamp.1 B subset_rfl hBm, hσsamp.2 B hB, sub_self, zero_add]
  set 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k => ℱ (g k)
      mono' := fun i j hij => ℱ.mono (hgmono hij)
      le' := fun k => ℱ.le (g k) } with h𝒢
  set M : ℕ → Ω → ℝ := fun k => condExp (𝒢 k) P V with hM
  set M' : ℕ → Ω → ℝ := fun k ω => max (M k ω) 0 with hM'
  have hsub : Submartingale M' 𝒢 P := (martingale_condExp V 𝒢 P).submartingale.pos
  have hMW : ∀ᵐ ω ∂P, ∀ k, ω ∈ B → (g k : WithTop ℝ≥0) ≤ τ ω → M k ω = X (g k) ω - X s₀ ω + Z₀ ω := by
    refine ae_all_iff.2 fun k => ?_
    set C : Set Ω := B ∩ {ω | (g k : WithTop ℝ≥0) ≤ τ ω} with hC
    have hCk : MeasurableSet[ℱ (g k)] C := (ℱ.mono (hsg k) B hB).inter (hτ.measurableSet_ge (g k))
    have hCm : MeasurableSet C := ℱ.le _ _ hCk
    set W : Ω → ℝ := fun ω => X (g k) ω - X s₀ ω + Z₀ ω with hW
    have hWm : Measurable[ℱ (g k)] W :=
      ((hX.stronglyMeasurable (g k)).measurable.sub
        ((hX.stronglyMeasurable s₀).measurable.mono (ℱ.mono (hsg k)) le_rfl)).add (hZ₀.mono (ℱ.mono (hsg k)) le_rfl)
    have hCW : Integrable (C.indicator W) P := by
      have h := (hint _ (hX.integrable (g k))).indicator hCm
      rwa [Set.indicator_indicator, Set.inter_eq_left.2 (show C ⊆ B from Set.inter_subset_left)] at h
    have hce : C.indicator W =ᵐ[P] condExp (ℱ (g k)) P (C.indicator V) := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (g k)) (hVint.indicator hCm)
        (fun _ _ _ => hCW.integrableOn) (fun s hs _ => ?_) (hWm.indicator hCk).stronglyMeasurable.aestronglyMeasurable
      rw [setIntegral_indicator hCm, setIntegral_indicator hCm]
      have hD : MeasurableSet[ℱ (g k)] (s ∩ C) := hs.inter hCk
      have hDm : MeasurableSet (s ∩ C) := ℱ.le _ _ hD
      have hDB : s ∩ C ⊆ B := fun ω h => h.2.1
      set σk : Ω → ℝ≥0 := fun ω => max (σ ω) (g k) with hσk
      have hσkst : IsStoppingTime ℱ fun ω => (σk ω : WithTop ℝ≥0) := by
        simp only [hσk, WithTop.coe_max]
        exact hσst.max (isStoppingTime_const ℱ (g k))
      have hk := integrable_and_setIntegral_eq_of_stopping hX hc hσkst (hgT k) (fun ω => le_max_right (σ ω) (g k))
        (fun ω => max_le (hσT ω) (hgT k))
      have heq : Set.EqOn V (fun ω => X (σk ω) ω - X s₀ ω + Z₀ ω) (s ∩ C) := by
        intro ω h
        have hle : g k ≤ σ ω := by
          refine WithTop.coe_le_coe.1 ?_
          rw [hσcoe]
          exact le_max_of_le_left (le_min h.2.2 (WithTop.coe_le_coe.2 (hgT k)))
        simp only [hV, Set.indicator_of_mem (hDB h), hσk, max_eq_left hle]
      rw [setIntegral_congr_fun hDm heq, hW, hsplit _ hk.1 _ hDB hDm,
        hsplit _ (hX.integrable _) _ hDB hDm, hk.2 _ hD]
    filter_upwards [hce, condExp_indicator hVint hCk] with ω h₁ h₂ hωB hωτ
    have hωC : ω ∈ C := ⟨hωB, hωτ⟩
    rw [h₂, Set.indicator_of_mem hωC, Set.indicator_of_mem hωC] at h₁
    exact h₁.symm
  set F : Set Ω := {ω | ((c.toNNReal : ℝ≥0) : ℝ) ≤
    (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun k => M' k ω} with hF
  refine ⟨F, ?_, ?_⟩
  · have hdoob := maximal_ineq hsub (fun k ω => le_max_right (M k ω) 0) (ε := c.toNNReal) K
    have hM0 : 0 ≤ᵐ[P] M K := condExp_nonneg hV0
    have hpos : M' K =ᵐ[P] M K := by
      filter_upwards [hM0] with ω h
      exact max_eq_left h
    have hbd : ∫ ω in F, M' K ω ∂P ≤ ∫ ω in B, Z₀ ω ∂P := by
      refine (setIntegral_le_integral (hsub.integrable K)
        (Eventually.of_forall fun ω => le_max_right (M K ω) 0)).trans_eq ?_
      rw [integral_congr_ae hpos, hM, integral_condExp (𝒢.le K), hVtot]
    have h := hdoob.trans (ENNReal.ofReal_le_ofReal hbd)
    rw [ENNReal.ofReal_inv_of_pos hc0, mul_comm, ← div_eq_mul_inv]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc0).ne') (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rw [mul_comm]
    exact h
  · filter_upwards [hMW] with ω hω hωB ⟨k, hk, hkτ, hkc⟩
    have hgk : g k = gridTime s₀ m k := by simp only [hg, min_eq_left hk]
    have hval : c < M k ω := by
      rw [hω k hωB (hgk ▸ hkτ), hgk]
      exact hkc
    rw [hF, Set.mem_ofPred_eq, Real.coe_toNNReal c hc0.le]
    refine Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) ?_
    exact hval.le.trans (le_max_left (M k ω) 0)

theorem proof : QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt := by
  intro _ Ω mΩ P ℱ κ _ W hW s₀ τ hτ Z σ N D hZ₀ hN hdec A hA c hc
  have : IsProbabilityMeasure P := hW.1
  obtain ⟨-, -, -, -, ⟨hNc, Y, hNY, hYloc⟩, -, -⟩ := hN
  obtain ⟨ρ, hρ, hmart⟩ := hYloc
  set X : ℕ → ℝ≥0 → Ω → ℝ := fun n => localized Y (ρ n) with hX
  set U : ℝ≥0 → Ω → ℝ := fun t ω => Z s₀ ω + (N t ω - N s₀ ω) with hU
  have hXc : ∀ n, ∀ᵐ ω ∂P, Continuous fun t => X n t ω := by
    intro n
    filter_upwards [hNc, hNY] with ω h₁ h₂
    exact continuous_localized (by simpa only [h₂] using h₁)
  -- `U` dominates `Z ≥ 0` on `[s₀, τ]`
  have hZU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω → Z t ω ≤ U t ω ∧ 0 ≤ Z t ω := by
    filter_upwards [hdec] with ω h t hst htτ
    obtain ⟨heq, h0, -⟩ := h t hst htτ
    have hD : timeIntegral (fun s => D s ω) s₀ t ≤ 0 := by
      have : 0 ≤ ∫ s in (s₀ : ℝ)..(t : ℝ), -D s.toNNReal ω := by
        refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun s hs => ?_
        have h₁ : s₀ ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le (s₀.coe_nonneg.trans hs.1) |>.2 hs.1
        have h₂ : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
        exact neg_nonneg.2 (h _ h₁ ((WithTop.coe_le_coe.2 h₂).trans htτ)).2.2
      rw [intervalIntegral.integral_neg] at this
      exact neg_nonneg.1 this
    refine ⟨?_, h0⟩
    rw [heq]
    exact add_le_of_nonpos_right hD
  set S : Set Ω := {ω | (s₀ : WithTop ℝ≥0) ≤ τ ω} with hS
  have hSm : MeasurableSet[ℱ s₀] S := hτ.measurableSet_ge s₀
  set B : ℕ → Set Ω := fun K => A ∩ S ∩ {ω | Z s₀ ω ≤ K} with hB
  have hBm : ∀ K, MeasurableSet[ℱ s₀] (B K) := fun K =>
    (hA.inter hSm).inter (measurableSet_le hZ₀ measurable_const)
  set Ev : Set Ω := {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ c ≤ Z t ω} with hEv
  -- the bound on the events where `Z s₀` is bounded
  have hmain : ∀ K, P (B K ∩ Ev) ≤ ENNReal.ofReal c⁻¹ * ∫⁻ ω in A, ENNReal.ofReal (Z s₀ ω) ∂P := by
    intro K
    have hBm' : MeasurableSet (B K) := ℱ.le _ _ (hBm K)
    have hZ0 : ∀ᵐ ω ∂P, ω ∈ B K → 0 ≤ Z s₀ ω := by
      filter_upwards [hZU] with ω h hω
      exact (h s₀ le_rfl hω.1.2).2
    have hZint : Integrable ((B K).indicator (Z s₀)) P := by
      refine Integrable.of_bound
        ((hZ₀.mono (ℱ.le s₀) le_rfl).indicator hBm').aestronglyMeasurable (K : ℝ) ?_
      filter_upwards [hZ0] with ω h
      by_cases hω : ω ∈ B K
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (h hω)]
        exact hω.2
      · simp [hω]
    set I : ℝ≥0∞ := ENNReal.ofReal (∫ ω in B K, Z s₀ ω ∂P) with hI
    have hIle : I ≤ ∫⁻ ω in A, ENNReal.ofReal (Z s₀ ω) ∂P := by
      have hon : IntegrableOn (Z s₀) (B K) P :=
        hZint.integrableOn.congr_fun (fun ω h => Set.indicator_of_mem h _) hBm'
      rw [hI, ofReal_integral_eq_lintegral_ofReal hon ((ae_restrict_iff' hBm').2 hZ0)]
      exact lintegral_mono_set fun ω h => h.1.1
    have hfinal : ∀ n, ∀ᵐ ω ∂P, ω ∈ B K → ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        0 ≤ X n t ω - X n s₀ ω + Z s₀ ω := by
      intro n
      filter_upwards [hZU, hNY] with ω h hY hω t hst htτ
      by_cases hρn : (s₀ : WithTop ℝ≥0) < ρ n ω
      · obtain ⟨r, hr, hsr, hXr⟩ := localized_of_lt (Y := Y) hρn hst
        obtain ⟨r₀, hr₀, -, hXr₀⟩ := localized_of_lt (Y := Y) hρn le_rfl
        rw [min_eq_left hρn.le] at hr₀
        have hrτ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ (min_le_left _ _).trans htτ
        have h' := h r hsr hrτ
        simp only [hX, hXr, hXr₀, WithTop.coe_injective hr₀, ← hY]
        have := h'.2.trans h'.1
        simp only [hU] at this
        rwa [add_comm]
      · simp only [hX, localized_of_le (Y := Y) (not_lt.1 hρn) hst, sub_self, zero_add]
        exact (h s₀ le_rfl hω.1.2).2.trans_eq rfl
    have hgrid : ∀ c' : ℝ, 0 < c' → ∀ m, P (B K ∩ gridEvent s₀ τ U c' m) ≤ ENNReal.ofReal c'⁻¹ * I := by
      intro c' hc' m
      choose F hF hsub using fun n => measure_grid_le (hmart n) (hXc n) hτ hZ₀ (hBm K) (fun ω h => h.1.2) hZint
        (hfinal n) m hc'
      set H : ℕ → Set Ω := fun n => ⋂ j ≥ n, F j with hH
      have hHmono : Monotone H := fun i j hij => Set.biInter_mono (fun _ h => le_trans hij h) fun _ _ => subset_rfl
      have hcover : (B K ∩ gridEvent s₀ τ U c' m : Set Ω) ≤ᵐ[P] (⋃ n, H n : Set Ω) := by
        filter_upwards [ae_all_iff.2 hsub, hNY, hρ.tendsto_top] with ω h hY htop ⟨hωB, k, hk, hkτ, hkc⟩
        have hev : ∀ᶠ n in atTop, ((s₀ + m : ℝ≥0) : WithTop ℝ≥0) < ρ n ω :=
          htop.eventually (lt_mem_nhds (WithTop.coe_lt_top _))
        obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
        refine Set.mem_iUnion.2 ⟨n₀, Set.mem_iInter₂.2 fun n hn => h n hωB ⟨k, hk, hkτ, ?_⟩⟩
        have hkm : gridTime s₀ m k ≤ s₀ + m := by
          refine add_le_add le_rfl ?_
          rw [div_le_iff₀ (by positivity)]
          exact (Nat.cast_le.2 hk).trans_eq (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two])
        have hval : ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s₀ + m → X n t ω = N t ω := by
          intro t hst htm
          have htρ : (t : WithTop ℝ≥0) < ρ n ω := lt_of_le_of_lt (WithTop.coe_le_coe.2 htm) (hn₀ n hn)
          obtain ⟨r, hr, -, hXr⟩ := localized_of_lt (Y := Y)
            (lt_of_le_of_lt (WithTop.coe_le_coe.2 hst) htρ) hst
          rw [min_eq_left htρ.le] at hr
          simp only [hX, hXr, WithTop.coe_injective hr, hY]
        change c' < X n (gridTime s₀ m k) ω - X n s₀ ω + Z s₀ ω
        rw [hval (gridTime s₀ m k) le_self_add hkm, hval s₀ le_rfl le_self_add, add_comm]
        exact hkc
      refine (measure_mono_ae hcover).trans ?_
      rw [hHmono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (Set.biInter_subset_of_mem (le_refl n))).trans (hF n)
    have hlt : ∀ c' : ℝ, 0 < c' → c' < c → P (B K ∩ Ev) ≤ ENNReal.ofReal c'⁻¹ * I := by
      intro c' hc' hcc
      have hcover : (B K ∩ Ev : Set Ω) ≤ᵐ[P] (⋃ m, B K ∩ gridEvent s₀ τ U c' m : Set Ω) := by
        filter_upwards [hNc, hZU] with ω hcont h ⟨hωB, t, hst, htτ, hct⟩
        have hUc : Continuous fun t => U t ω := continuous_const.add (hcont.sub continuous_const)
        obtain ⟨m, hm⟩ := exists_mem_gridEvent hUc hst htτ (hcc.trans_le (hct.trans (h t hst htτ).1))
        exact Set.mem_iUnion.2 ⟨m, hωB, hm⟩
      refine (measure_mono_ae hcover).trans ?_
      have hmono : Monotone fun m => B K ∩ gridEvent s₀ τ U c' m := fun i j hij =>
        Set.inter_subset_inter_right _ (monotone_gridEvent s₀ τ U c' hij)
      rw [hmono.measure_iUnion]
      exact iSup_le (hgrid c' hc')
    have hcI : P (B K ∩ Ev) ≤ ENNReal.ofReal c⁻¹ * I := by
      have hseq : Tendsto (fun j : ℕ => c - c * (1 / 2) ^ (j + 1)) atTop (𝓝 (c - c * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)))
      rw [mul_zero, sub_zero] at hseq
      have htend : Tendsto (fun j : ℕ => ENNReal.ofReal (c - c * (1 / 2) ^ (j + 1))⁻¹ * I) atTop
          (𝓝 (ENNReal.ofReal c⁻¹ * I)) :=
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hseq.inv₀ hc.ne'))
          (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne')
      refine ge_of_tendsto' htend fun j => ?_
      have h₁ : (1 / 2 : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
      have h₂ : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
      exact hlt _ (sub_pos.2 (mul_lt_of_lt_one_right hc h₁)) (sub_lt_self _ (mul_pos hc h₂))
    exact hcI.trans (mul_le_mul_right hIle _)
  have hmono : Monotone fun K => B K ∩ Ev := fun i j hij =>
    Set.inter_subset_inter_left _ (Set.inter_subset_inter_right _ fun ω (h : Z s₀ ω ≤ i) =>
      h.trans (Nat.cast_le.2 hij))
  have hcover : A ∩ Ev ⊆ ⋃ K, B K ∩ Ev := by
    rintro ω ⟨hωA, hωE⟩
    obtain ⟨K, hK⟩ := exists_nat_ge (Z s₀ ω)
    have hωS : ω ∈ S := by
      obtain ⟨t, hst, htτ, -⟩ := hωE
      exact (WithTop.coe_le_coe.2 hst).trans htτ
    exact Set.mem_iUnion.2 ⟨K, ⟨⟨hωA, hωS⟩, hK⟩, hωE⟩
  refine (measure_mono hcover).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hmain

end QD.SupermartingaleMaximal
