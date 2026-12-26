module

public import QD.Proofs.ItoIntegralExists.Simple
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Density of simple integrands

An `H²` integrand (`IsH2`: progressive, vanishing after a time `T`, finite energy) is the `L²(ds ⊗ dP)` limit of dyadic simple
integrands (`exists_simple_approx`). First truncate (`clipF`), then take on each dyadic cell the average of the integrand over the
previous cell (`avgCoeff`); these converge pointwise at every Lebesgue point (Lebesgue differentiation theorem), and in energy by
dominated convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### Time integrals of progressive processes are adapted -/

theorem measurable_intervalIntegral_aux {m : MeasurableSpace Ω} {F : Ω × ℝ → ℝ} (hF : Measurable F) (a b : ℝ) :
    Measurable fun ω ↦ ∫ s in a..b, F (ω, s) := by
  simp only [intervalIntegral]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable.sub
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))).measurable

theorem measurable_integral_progressive_aux {m : MeasurableSpace Ω} {u : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hu : Measurable fun p : Set.Iic t × Ω ↦ u p.1 p.2) (a b : ℝ) :
    Measurable fun ω ↦ ∫ s in a..b, u (min s.toNNReal t) ω :=
  measurable_intervalIntegral_aux (F := fun q : Ω × ℝ ↦ u (min q.2.toNNReal t) q.1)
    (hu.comp ((Measurable.subtype_mk (f := fun q : Ω × ℝ ↦ min q.2.toNNReal t) (h := fun _ ↦ min_le_right _ _)
      (measurable_snd.real_toNNReal.min measurable_const)).prodMk measurable_fst)) a b

/-- `ω ↦ ∫ₐᵇ u(s) ds` is `ℱ t`-measurable for a progressive `u` and `a, b ≤ t`. -/
theorem measurable_integral_progressive {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) {t : ℝ≥0} {a b : ℝ}
    (ha : a ≤ t) (hb : b ≤ t) : Measurable[ℱ t] fun ω ↦ ∫ s in a..b, u s.toNNReal ω := by
  have h := measurable_integral_progressive_aux (m := ℱ t) (hu t).measurable a b
  have heq : (fun ω ↦ ∫ s in a..b, u (min s.toNNReal t) ω) = fun ω ↦ ∫ s in a..b, u s.toNNReal ω := by
    funext ω
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have : s ≤ t := (Set.mem_uIcc.mp hs).elim (fun h ↦ h.2.trans hb) fun h ↦ h.2.trans ha
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr this)]
  rwa [heq] at h

/-! ### `H²` integrands -/

/-- An `H²` integrand: progressive, vanishing after `T`, with finite energy. -/
structure IsH2 [Fintype κ] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (f : κ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop where
  prog : ∀ i, IsStronglyProgressive ℱ (f i)
  vanish : ∀ i s ω, T < s → f i s ω = 0
  fin : en P (Set.Ici 0) f ≠ ∞

/-- Truncation at level `M`. -/
def clipF (M : ℝ) (f : κ → ℝ≥0 → Ω → ℝ) (i : κ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-M) (min M (f i s ω))

theorem abs_sub_clip_le (M x : ℝ) (hM : 0 ≤ M) : |x - max (-M) (min M x)| ≤ |x| := by
  rcases le_total x M with h | h
  · rw [min_eq_right h]
    rcases le_total (-M) x with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h', abs_of_nonpos (by linarith : x - -M ≤ 0), abs_of_nonpos (by linarith : x ≤ 0)]
      linarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - M),
      abs_of_nonneg (by linarith : 0 ≤ x)]
    linarith

theorem clip_eq_of_abs_le {M x : ℝ} (h : |x| ≤ M) : max (-M) (min M x) = x := by
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem measurable_uncurry_toNNReal [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} (hf : ∀ i, IsStronglyProgressive ℱ (f i))
    (i : κ) : Measurable fun p : ℝ × Ω ↦ f i p.1.toNNReal p.2 :=
  measurable_toNNReal_uncurry (hf i)

theorem isStronglyProgressive_clip {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) (M : ℝ) :
    IsStronglyProgressive ℱ fun s ω ↦ max (-M) (min M (u s ω)) := fun t ↦
  ((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable (hu t))

theorem tendsto_en_clip [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hf : IsH2 ℱ P f T) :
    Tendsto (fun M : ℕ ↦ en P (Set.Ici 0) (f - clipF (M : ℝ) f)) atTop (𝓝 0) := by
  have hm := measurable_uncurry_toNNReal hf.prog
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := tpm P (Set.Ici 0))
    (F := fun M : ℕ ↦ fun p : ℝ × Ω ↦ ENNReal.ofReal (∑ i, (f - clipF (M : ℝ) f) i p.1.toNNReal p.2 ^ 2))
    (f := fun _ ↦ 0) (fun p ↦ ENNReal.ofReal (∑ i, f i p.1.toNNReal p.2 ^ 2)) (fun M ↦ ?_) (fun M ↦ ?_) hf.fin ?_
  · unfold en
    simpa only [lintegral_zero] using hlim
  · refine (Finset.measurable_sum _ fun i _ ↦ ?_).ennreal_ofReal
    exact ((hm i).sub ((measurable_const.max (measurable_const.min (hm i))))).pow_const 2
  · refine Eventually.of_forall fun p ↦ ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [Pi.sub_apply, clipF]
    rw [← sq_abs, ← sq_abs (f i _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clip_le _ _ (Nat.cast_nonneg _)) 2
  · refine Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ?_
    obtain ⟨M0, hM0⟩ := exists_nat_ge (∑ i, |f i p.1.toNNReal p.2|)
    filter_upwards [eventually_ge_atTop M0] with M hM
    have : ∀ i, |f i p.1.toNNReal p.2| ≤ (M : ℝ) := fun i ↦
      (Finset.single_le_sum (f := fun i ↦ |f i p.1.toNNReal p.2|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (hM0.trans (by exact_mod_cast hM))
    simp [clipF, clip_eq_of_abs_le (this _)]

/-! ### Averages over the previous cell -/

/-- The average of `f` over the dyadic cell before the `k`-th one (and `0` for `k = 0`). -/
noncomputable def avgCoeff (m : ℕ) (f : κ → ℝ≥0 → Ω → ℝ) (k : ℕ) (i : κ) (ω : Ω) : ℝ :=
  if k = 0 then 0 else 2 ^ m * ∫ s in (dyadicGrid m (k - 1) : ℝ)..(dyadicGrid m k : ℝ), f i s.toNNReal ω

theorem coe_dyadicGrid_pred (m k : ℕ) (hk : k ≠ 0) :
    (dyadicGrid m (k - 1) : ℝ) = (dyadicGrid m k : ℝ) - 1 / 2 ^ m := by
  rw [coe_dyadicGrid, coe_dyadicGrid, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk)]
  ring

theorem abs_avgCoeff_le {f : κ → ℝ≥0 → Ω → ℝ} {M : ℝ} (hM : ∀ i s ω, |f i s ω| ≤ M) (m k : ℕ) (i : κ) (ω : Ω) :
    |avgCoeff m f k i ω| ≤ M := by
  unfold avgCoeff
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i 0 ω)
  by_cases hk : k = 0
  · simp [hk, hM0]
  · simp only [hk, ↓reduceIte]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (dyadicGrid m (k - 1) : ℝ))
      (b := (dyadicGrid m k : ℝ)) (C := M) (f := fun s ↦ f i s.toNNReal ω) fun s _ ↦ hM i _ ω
    rw [coe_dyadicGrid_pred m k hk, Real.norm_eq_abs, sub_sub_cancel,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ m)] at this
    rw [coe_dyadicGrid_pred m k hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp)

theorem isSimple_avgCoeff [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} (hprog : ∀ i, IsStronglyProgressive ℱ (f i)) {M : ℝ}
    (hM : ∀ i s ω, |f i s ω| ≤ M) {T : ℝ≥0} (hT : ∀ i s ω, T < s → f i s ω = 0) (m : ℕ) :
    IsSimple ℱ m (⌈(2 ^ m : ℝ) * (T : ℝ)⌉₊ + 1) (avgCoeff m f) := by
  refine ⟨⟨fun k i ↦ ?_, M, fun k i ω ↦ ?_⟩, fun k hk i ω ↦ ?_⟩
  · unfold avgCoeff
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact measurable_const
    · simp only [hk, ↓reduceIte]
      exact (measurable_integral_progressive (hprog i)
        (NNReal.coe_le_coe.mpr (dyadicGrid_mono m (Nat.sub_le k 1))) le_rfl).const_mul _
  · unfold avgCoeff
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i 0 ω)
    by_cases hk : k = 0
    · simp [hk, hM0]
    · simp only [hk, ↓reduceIte]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (dyadicGrid m (k - 1) : ℝ))
        (b := (dyadicGrid m k : ℝ)) (C := M) (f := fun s ↦ f i s.toNNReal ω) fun s _ ↦ hM i _ ω
      rw [coe_dyadicGrid_pred m k hk, Real.norm_eq_abs, sub_sub_cancel,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ m)] at this
      rw [coe_dyadicGrid_pred m k hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp)
  · unfold avgCoeff
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have hTle : (T : ℝ) ≤ dyadicGrid m (k - 1) :=
      NNReal.coe_le_coe.mpr (le_dyadicGrid_ceil m T (by omega))
    have hle : (dyadicGrid m (k - 1) : ℝ) ≤ dyadicGrid m k :=
      NNReal.coe_le_coe.mpr (dyadicGrid_mono m (Nat.sub_le k 1))
    rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ hT i _ ω (Real.lt_toNNReal_iff_coe_lt.mpr (hTle.trans_lt hs.1)), integral_zero, mul_zero]

theorem stepProc_avgCoeff_eq_zero [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hT : ∀ i s ω, T < s → f i s ω = 0) (m : ℕ) (i : κ) {s : ℝ≥0} (hs : T + 2 < s) (ω : Ω) :
    stepProc m (avgCoeff m f) i s ω = 0 := by
  have hs0 : 0 < s := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ T + 2) hs
  obtain ⟨_, h2⟩ := cellIdx_spec m hs0
  unfold stepProc avgCoeff
  set k := cellIdx m s
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
  simp only [hk, ↓reduceIte]
  have hTle : (T : ℝ) ≤ dyadicGrid m (k - 1) := by
    rw [coe_dyadicGrid_pred m k hk]
    have h2' : (s : ℝ) ≤ dyadicGrid m (k + 1) := NNReal.coe_le_coe.mpr h2
    have hs' : (T : ℝ) + 2 < s := by exact_mod_cast hs
    rw [coe_dyadicGrid] at h2' ⊢
    have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) / 2 ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact hp
    push_cast at h2'
    rw [add_div] at h2'
    linarith
  have hle : (dyadicGrid m (k - 1) : ℝ) ≤ dyadicGrid m k :=
    NNReal.coe_le_coe.mpr (dyadicGrid_mono m (Nat.sub_le k 1))
  rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
    fun s hs ↦ hT i _ ω (Real.lt_toNNReal_iff_coe_lt.mpr (hTle.trans_lt hs.1)), integral_zero, mul_zero]

/-- At a Lebesgue point `x > 0`, the previous-cell averages converge to the value. -/
theorem tendsto_avg_of_hasDerivAt {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) {x : ℝ} (hx : 0 < x)
    (hd : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (g x) x) :
    Tendsto (fun m : ℕ ↦ if cellIdx m x.toNNReal = 0 then 0 else
      2 ^ m * ∫ s in (dyadicGrid m (cellIdx m x.toNNReal - 1) : ℝ)..(dyadicGrid m (cellIdx m x.toNNReal) : ℝ), g s)
      atTop (𝓝 (g x)) := by
  set F : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, g s
  rw [hasDerivAt_iff_isLittleO] at hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hd.def hc)
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos hδ) hx) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m0, fun m hm ↦ ?_⟩
  have hxs : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx
  obtain ⟨h1, h2⟩ := cellIdx_spec m hxs
  set k := cellIdx m x.toNNReal
  set h : ℝ := 1 / 2 ^ m with hh
  have hpos : 0 < h := by positivity
  have hhle : h < min (δ / 2) x := by
    have : h = (1 / 2 : ℝ) ^ m := by rw [hh, one_div_pow]
    rw [this]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hm0
  have h1' : (dyadicGrid m k : ℝ) < x := by
    have := Real.lt_toNNReal_iff_coe_lt.mp h1; exact this
  have h2' : x ≤ (dyadicGrid m k : ℝ) + h := by
    have : (x.toNNReal : ℝ) ≤ dyadicGrid m (k + 1) := NNReal.coe_le_coe.mpr h2
    rw [Real.coe_toNNReal _ hx.le, coe_dyadicGrid] at this
    rw [coe_dyadicGrid, hh]
    push_cast at this
    rw [add_div] at this
    linarith
  have hk : k ≠ 0 := by
    intro hk0
    rw [hk0, coe_dyadicGrid] at h2'
    simp only [Nat.cast_zero, zero_div, zero_add] at h2'
    linarith [min_le_right (δ / 2) x]
  simp only [hk, ↓reduceIte]
  set y1 : ℝ := (dyadicGrid m k : ℝ)
  have hy0 : (dyadicGrid m (k - 1) : ℝ) = y1 - h := coe_dyadicGrid_pred m k hk
  rw [hy0]
  have hr1 := hball (y := y1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (δ / 2) x])
  have hr0 := hball (y := y1 - h) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (δ / 2) x])
  simp only [Real.norm_eq_abs, smul_eq_mul] at hr1 hr0
  have hint : ∫ s in y1 - h..y1, g s = F y1 - F (y1 - h) :=
    (intervalIntegral.integral_interval_sub_left (hg 0 y1) (hg 0 (y1 - h))).symm
  rw [hint, Real.dist_eq]
  have h2m : (2 : ℝ) ^ m * h = 1 := by rw [hh]; field_simp
  have hkey : (2 : ℝ) ^ m * (F y1 - F (y1 - h)) - g x =
      2 ^ m * ((F y1 - F x - (y1 - x) * g x) - (F (y1 - h) - F x - (y1 - h - x) * g x)) := by
    linear_combination (g x) * h2m
  rw [hkey, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
  have hb1 : |y1 - x| ≤ h := by rw [abs_le]; constructor <;> linarith
  have hb0 : |y1 - h - x| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith
  calc (2 : ℝ) ^ m * |F y1 - F x - (y1 - x) * g x - (F (y1 - h) - F x - (y1 - h - x) * g x)|
      ≤ 2 ^ m * (ε / 4 * |y1 - x| + ε / 4 * |y1 - h - x|) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add hr1 hr0)
    _ ≤ 2 ^ m * (ε / 4 * h + ε / 4 * (2 * h)) := by gcongr
    _ = 3 * ε / 4 * (2 ^ m * h) := by ring
    _ < ε := by rw [h2m]; linarith

theorem tendsto_en_avg [Fintype κ] [IsFiniteMeasure P] {f : κ → ℝ≥0 → Ω → ℝ}
    (hprog : ∀ i, IsStronglyProgressive ℱ (f i)) {M : ℝ} (hM : ∀ i s ω, |f i s ω| ≤ M) {T : ℝ≥0}
    (hT : ∀ i s ω, T < s → f i s ω = 0) :
    Tendsto (fun m ↦ en P (Set.Ici 0) (f - stepProc m (avgCoeff m f))) atTop (𝓝 0) := by
  have hm := measurable_uncurry_toNNReal hprog
  have hsimple := fun m ↦ isSimple_avgCoeff hprog hM hT m
  have hstep : ∀ m i, Measurable fun p : ℝ × Ω ↦ stepProc m (avgCoeff m f) i p.1.toNNReal p.2 := fun m i ↦
    measurable_stepProc_uncurry (fun k i ↦ ((hsimple m).1.1 k i).mono (ℱ.le _) le_rfl) i
  set G : ℕ → ℝ × Ω → ℝ≥0∞ := fun m p ↦
    ENNReal.ofReal (∑ i, (f - stepProc m (avgCoeff m f)) i p.1.toNNReal p.2 ^ 2)
  have hG : ∀ m, Measurable (G m) := fun m ↦
    (Finset.measurable_sum _ fun i _ ↦ ((hm i).sub (hstep m i)).pow_const 2).ennreal_ofReal
  have habs : ∀ m k i ω, |avgCoeff m f k i ω| ≤ M := fun m k i ω ↦ abs_avgCoeff_le hM m k i ω
  set C : ℝ := Fintype.card κ * (2 * M) ^ 2
  set B : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) (T + 2)).indicator fun _ ↦ ENNReal.ofReal C
  have hGB : ∀ m ω, ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), G m (s, ω) ≤ B s := by
    intro m ω
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    by_cases hsT : s ≤ T + 2
    · simp only [B, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hs, hsT⟩)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ i, (f - stepProc m (avgCoeff m f)) i s.toNNReal ω ^ 2 ≤ ∑ _i : κ, (2 * M) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            simp only [Pi.sub_apply]
            have h1 := hM i s.toNNReal ω
            have h2 : |stepProc m (avgCoeff m f) i s.toNNReal ω| ≤ M := habs m _ i ω
            exact (abs_sub _ _).trans (by linarith)
        _ = C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · have hs' : T + 2 < s.toNNReal := by
        rw [Real.lt_toNNReal_iff_coe_lt]; push_cast; linarith
      have : ∀ i, f i s.toNNReal ω - stepProc m (avgCoeff m f) i s.toNNReal ω = 0 := fun i ↦ by
        simp only [stepProc_avgCoeff_eq_zero hT m i hs' ω,
          hT i _ ω (lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num)) hs'), sub_zero]
      simp [G, this]
  have hBfin : ∫⁻ s, B s ≠ ∞ := by
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hinner : ∀ m ω, ∫⁻ s in Set.Ici (0 : ℝ), G m (s, ω) ≤ ∫⁻ s, B s := fun m ω ↦
    (lintegral_mono_ae (hGB m ω)).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hlimω : ∀ ω, Tendsto (fun m ↦ ∫⁻ s in Set.Ici (0 : ℝ), G m (s, ω)) atTop (𝓝 0) := by
    intro ω
    have hgm : ∀ i, Measurable fun s : ℝ ↦ f i s.toNNReal ω := fun i ↦
      (hm i).comp (measurable_id.prodMk measurable_const)
    have hloc : ∀ i, LocallyIntegrable (fun s : ℝ ↦ f i s.toNNReal ω) volume := fun i ↦
      (memLp_top_of_bound (hgm i).aestronglyMeasurable M
        (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hM i _ ω)).locallyIntegrable le_top
    have hder : ∀ᵐ s ∂volume, s ≠ 0 ∧ ∀ i, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, f i t.toNNReal ω)
        (f i s.toNNReal ω) s := by
      have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
        rw [ae_iff]; simp
      have hall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ i, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, f i t.toNNReal ω)
          (f i s.toNNReal ω) s :=
        ae_all_iff.mpr fun i ↦ (LocallyIntegrable.ae_hasDerivAt_integral (hloc i)).mono fun s hs ↦ hs 0
      filter_upwards [h0, hall] with s h1 h2 using ⟨h1, h2⟩
    have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ici (0 : ℝ)))
      (F := fun m s ↦ G m (s, ω)) (f := fun _ ↦ 0) B (fun m ↦ (hG m).comp (measurable_id.prodMk measurable_const))
      (fun m ↦ hGB m ω) (ne_top_of_le_ne_top hBfin (lintegral_mono' Measure.restrict_le_self le_rfl)) ?_
    · simpa only [lintegral_zero] using this
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hder] with s hs hd
    have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hd.1)
    have hconv : ∀ i, Tendsto (fun m ↦ stepProc m (avgCoeff m f) i s.toNNReal ω) atTop (𝓝 (f i s.toNNReal ω)) :=
      fun i ↦ tendsto_avg_of_hasDerivAt (g := fun t ↦ f i t.toNNReal ω)
        (fun a b ↦ intervalIntegrable_iff.mpr (((hloc i).integrableOn_isCompact isCompact_uIcc).mono_set
          Set.uIoc_subset_uIcc)) hspos (hd.2 i)
    have hsum : Tendsto (fun m ↦ ∑ i, (f - stepProc m (avgCoeff m f)) i s.toNNReal ω ^ 2) atTop
        (𝓝 (∑ i : κ, (f i s.toNNReal ω - f i s.toNNReal ω) ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦ (tendsto_const_nhds.sub (hconv i)).pow 2
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hsum
    simpa [G] using (ENNReal.tendsto_ofReal hsum)
  have hen : ∀ m, en P (Set.Ici 0) (f - stepProc m (avgCoeff m f)) = ∫⁻ ω, (∫⁻ s in Set.Ici (0 : ℝ), G m (s, ω)) ∂P := by
    intro m
    rw [en, tpm, lintegral_prod_symm' _ (hG m)]
  simp only [hen]
  have := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun m ω ↦ ∫⁻ s in Set.Ici (0 : ℝ), G m (s, ω))
    (f := fun _ ↦ 0) (fun _ ↦ ∫⁻ s, B s) (fun m ↦ (hG m).lintegral_prod_left')
    (fun m ↦ Eventually.of_forall (hinner m)) (by rw [lintegral_const]; exact ENNReal.mul_ne_top hBfin (measure_ne_top _ _)) (Eventually.of_forall hlimω)
  simpa only [lintegral_zero] using this

/-- Simple integrands are dense among `H²` integrands. -/
theorem exists_simple_approx [Fintype κ] [IsFiniteMeasure P] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hf : IsH2 ℱ P f T)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m N ξ, IsSimple ℱ m N ξ ∧ eLpNorm (vecOf (f - stepProc m ξ)) 2 (tpm P (Set.Ici 0)) < ε := by
  have hε2 : 0 < (ε / 2) ^ 2 := ENNReal.pow_pos (ENNReal.half_pos hε.ne') 2
  have hmf := measurable_uncurry_toNNReal hf.prog
  have hsqrt : ∀ g : κ → ℝ≥0 → Ω → ℝ, Measurable (vecOf g) → en P (Set.Ici 0) g < (ε / 2) ^ 2 →
      eLpNorm (vecOf g) 2 (tpm P (Set.Ici 0)) < ε / 2 := by
    intro g hg h
    rw [en_eq_sq hg.aestronglyMeasurable] at h
    exact lt_of_not_ge fun h' ↦ (pow_le_pow_left₀ bot_le h' 2).not_gt h
  obtain ⟨M, hM⟩ := ((tendsto_en_clip hf).eventually (gt_mem_nhds hε2)).exists
  have hprogM : ∀ i, IsStronglyProgressive ℱ (clipF (M : ℝ) f i) := fun i ↦ isStronglyProgressive_clip (hf.prog i) _
  have hbdM : ∀ i s ω, |clipF (M : ℝ) f i s ω| ≤ M := fun i s ω ↦ by
    simp only [clipF]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (min_le_left _ _)⟩
  have hTM : ∀ i s ω, T < s → clipF (M : ℝ) f i s ω = 0 := fun i s ω hs ↦ by
    simp [clipF, hf.vanish i s ω hs]
  obtain ⟨m, hm⟩ := ((tendsto_en_avg (P := P) hprogM hbdM hTM).eventually (gt_mem_nhds hε2)).exists
  refine ⟨m, _, _, isSimple_avgCoeff hprogM hbdM hTM m, ?_⟩
  have hsimple := isSimple_avgCoeff hprogM hbdM hTM m
  have hmeasM : ∀ i, Measurable fun p : ℝ × Ω ↦ clipF (M : ℝ) f i p.1.toNNReal p.2 :=
    measurable_uncurry_toNNReal hprogM
  have hstep : ∀ i, Measurable fun p : ℝ × Ω ↦ stepProc m (avgCoeff m (clipF (M : ℝ) f)) i p.1.toNNReal p.2 :=
    measurable_stepProc_uncurry (fun k i ↦ (hsimple.1.1 k i).mono (ℱ.le _) le_rfl)
  have h1 := hsqrt _ (measurable_vecOf fun i ↦ (hmf i).sub (hmeasM i)) hM
  have h2 := hsqrt _ (measurable_vecOf fun i ↦ (hmeasM i).sub (hstep i)) hm
  calc eLpNorm (vecOf (f - stepProc m (avgCoeff m (clipF (M : ℝ) f)))) 2 (tpm P (Set.Ici 0))
      ≤ eLpNorm (vecOf (f - clipF (M : ℝ) f)) 2 (tpm P (Set.Ici 0)) +
        eLpNorm (vecOf (clipF (M : ℝ) f - stepProc m (avgCoeff m (clipF (M : ℝ) f)))) 2 (tpm P (Set.Ici 0)) :=
        eLpNorm_vecOf_sub_le
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
    _ = ε := ENNReal.add_halves ε

end QD.ItoIntegralExists
