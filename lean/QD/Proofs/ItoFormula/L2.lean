module

public import QD.Proofs.ItoFormula.Discrete
public import QD.Proofs.ItoFormula.Riemann
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Second moments along refining grids

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

Along the uniform grids `QD.ItoFormula.grid s₀ t m`, for a family satisfying `QD.ItoFormula.DiscreteHyp` with continuous paths:

* `QD.ItoFormula.DiscreteHyp.tendsto_sum_fourth`: `E[∑ₖ (ΔMₖ)⁴] → 0` (the largest squared increment goes to `0` boundedly, and
  the discrete quadratic variation is bounded in `L²`);
* `QD.ItoFormula.DiscreteHyp.tendsto_sum_Z_sq`: `∑ₖ E[Zₖ²] → 0` for `Z = ΔMᵃΔMᵃ' - Δβᵃᵃ'`;
* `QD.ItoFormula.DiscreteHyp.tendsto_integral_sq_quad`: the second moment of `∑ₖ ∑ gₖ Zₖ` goes to `0` for bounded adapted `g`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Dominated convergence with a constant bound. -/
lemma tendsto_integral_zero [IsFiniteMeasure P] {F : ℕ → Ω → ℝ} (hF : ∀ m, AEStronglyMeasurable (F m) P) (C : ℝ)
    (hb : ∀ m, ∀ᵐ ω ∂P, |F m ω| ≤ C) (hl : ∀ᵐ ω ∂P, Tendsto (fun m => F m ω) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ ω, F m ω ∂P) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (fun _ => C) hF (integrable_const C)
    (fun m => (hb m).mono fun ω h => by rwa [Real.norm_eq_abs]) hl
  simpa using this

/-- A nonnegative sequence that is eventually below every `ε > 0` tends to `0`. -/
lemma tendsto_zero_of_eventually_le {u : ℕ → ℝ} (h0 : ∀ m, 0 ≤ u m) (h : ∀ ε > 0, ∀ᶠ m in atTop, u m ≤ ε) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  exact ⟨N, fun m hm => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]; linarith [hN m hm]⟩

variable {𝒢 : Filtration ℝ≥0 mΩ} {A : Type*} {M : A → ℝ≥0 → Ω → ℝ} {β : A → A → ℝ≥0 → Ω → ℝ} {K : ℝ}
  {s₀ t : ℝ≥0}

namespace DiscreteHyp

variable (h : DiscreteHyp P 𝒢 M β K)
include h

lemma tendsto_sum_fourth [IsProbabilityMeasure P] (hst : s₀ ≤ t) (a : A)
    (hmono : ∀ᵐ ω ∂P, Monotone fun u => β a a u ω) (hK : 0 ≤ K)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => M a u ω) (Icc s₀ t)) :
    Tendsto (fun m : ℕ => ∫ ω, ∑ k ∈ range (m + 1), (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) ^ 4 ∂P)
      atTop (𝓝 0) := by
  set x : ℕ → ℕ → Ω → ℝ := fun m k ω => (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) ^ 2 with hx
  have hxa (m k : ℕ) : AEStronglyMeasurable (x m k) P := ((h.aesm a _).sub (h.aesm a _)).pow 2
  have hxb (m k : ℕ) : IsBdd P (x m k) := ((h.isBdd a _).sub (h.isBdd a _)).sq
  have hne (m : ℕ) : (range (m + 1)).Nonempty := nonempty_range_add_one
  let Y : ℕ → Ω → ℝ := fun m ω => (range (m + 1)).sup' (hne m) fun k => x m k ω
  let Y' : ℕ → Ω → ℝ := fun m ω => (range (m + 1)).sup' (hne m) fun k => (hxa m k).mk _ ω
  have hY'm (m : ℕ) : Measurable (Y' m) := by
    have := Finset.measurable_sup' (hne m) fun k _ => (hxa m k).stronglyMeasurable_mk.measurable
    convert this using 1
    funext ω
    simp only [Y', Finset.sup'_apply]
  have hYY' (m : ℕ) : Y m =ᵐ[P] Y' m := by
    have : ∀ᵐ ω ∂P, ∀ k, x m k ω = (hxa m k).mk _ ω := ae_all_iff.2 fun k => (hxa m k).ae_eq_mk
    filter_upwards [this] with ω hω
    simp only [Y, Y', hω]
  have hYa (m : ℕ) : AEStronglyMeasurable (Y m) P :=
    (hY'm m).aestronglyMeasurable.congr (hYY' m).symm
  have hbd : ∀ᵐ ω ∂P, ∀ m k, 0 ≤ x m k ω ∧ x m k ω ≤ 4 * K ^ 2 := by
    filter_upwards [h.bdd] with ω h1 m k
    refine ⟨sq_nonneg _, ?_⟩
    have hd : |M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [h1 a (grid s₀ t m (k + 1)), h1 a (grid s₀ t m k)])
    simp only [hx]
    rw [← sq_abs]
    calc _ ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = 4 * K ^ 2 := by ring
  have hY0 : ∀ᵐ ω ∂P, ∀ m, 0 ≤ Y m ω ∧ Y m ω ≤ 4 * K ^ 2 := by
    filter_upwards [hbd] with ω hω m
    exact ⟨(hω m 0).1.trans (Finset.le_sup' (fun k => x m k ω) (mem_range.2 (Nat.succ_pos m))),
      Finset.sup'_le _ _ fun k _ => (hω m k).2⟩
  -- the largest squared increment goes to zero
  have hYlim : Tendsto (fun m => ∫ ω, Y m ω ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_zero (fun m => (hYa m).pow 2) ((4 * K ^ 2) ^ 2) (fun m => ?_) ?_
    · filter_upwards [hY0] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hω m).1 (hω m).2 2
    · filter_upwards [hc, hY0] with ω hω hY
      refine tendsto_zero_of_eventually_le (fun m => sq_nonneg _) fun ε hε => ?_
      filter_upwards [eventually_dist_grid_le hst hω (Real.sqrt_pos.2 (Real.sqrt_pos.2 hε))] with m hm
      have hYm : Y m ω ≤ Real.sqrt ε := by
        refine Finset.sup'_le _ _ fun k _ => ?_
        have := hm k
        rw [Real.dist_eq] at this
        simp only [hx]
        rw [← sq_abs]
        calc _ ≤ Real.sqrt (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = Real.sqrt ε := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc Y m ω ^ 2 ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (hY m).1 hYm 2
        _ = ε := Real.sq_sqrt hε.le
  -- the discrete quadratic variation is bounded in `L²`
  set C0 := 16 * K ^ 3 + 16 * K ^ 2
  have hC0 : 0 ≤ C0 := by positivity
  have hS2 (m : ℕ) : ∫ ω, (∑ k ∈ range (m + 1), x m k ω) ^ 2 ∂P ≤ C0 :=
    h.integral_sq_sum_sq_le (grid_mono m) a hmono hK (m + 1)
  have hSi (m : ℕ) : Integrable (fun ω => (∑ k ∈ range (m + 1), x m k ω) ^ 2) P :=
    (IsBdd.sum _ fun k _ => hxb m k).integrable_sq (aesm_finset_sum _ fun k _ => hxa m k)
  have hYi (m : ℕ) : Integrable (fun ω => Y m ω ^ 2) P :=
    IsBdd.integrable_sq ⟨4 * K ^ 2, hY0.mono fun ω hω => by rw [abs_of_nonneg (hω m).1]; exact (hω m).2⟩ (hYa m)
  have hFi (m : ℕ) : Integrable (fun ω => ∑ k ∈ range (m + 1), (M a (grid s₀ t m (k + 1)) ω -
      M a (grid s₀ t m k) ω) ^ 4) P := by
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hxb m k).sq.integrable ((hxa m k).pow 2)).congr (ae_of_all _ fun ω => by simp only [hx]; ring)
  refine tendsto_zero_of_eventually_le
    (fun m => integral_nonneg fun ω => Finset.sum_nonneg fun k _ => by positivity) fun ε hε => ?_
  set lam := C0 / ε + 1
  have hlam : 0 < lam := by positivity
  filter_upwards [(tendsto_order.1 hYlim).2 (ε / lam) (by positivity)] with m hm
  calc ∫ ω, ∑ k ∈ range (m + 1), (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) ^ 4 ∂P
      ≤ ∫ ω, (lam * Y m ω ^ 2 + (∑ k ∈ range (m + 1), x m k ω) ^ 2 / lam) / 2 ∂P := by
        refine integral_mono_ae (hFi m) ((((hYi m).const_mul lam).add ((hSi m).div_const lam)).div_const 2) ?_
        filter_upwards [hbd, hY0] with ω hω hY
        have h1 : ∑ k ∈ range (m + 1), (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) ^ 4 ≤
            Y m ω * ∑ k ∈ range (m + 1), x m k ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hle : x m k ω ≤ Y m ω := Finset.le_sup' (fun k => x m k ω) hk
          have : (M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) ^ 4 = x m k ω * x m k ω := by
            simp only [hx]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hle (hω m k).1
        have h2 : Y m ω * ∑ k ∈ range (m + 1), x m k ω ≤
            (lam * Y m ω ^ 2 + (∑ k ∈ range (m + 1), x m k ω) ^ 2 / lam) / 2 := by
          set S := ∑ k ∈ range (m + 1), x m k ω
          have key : 2 * lam * (Y m ω * S) ≤ lam ^ 2 * Y m ω ^ 2 + S ^ 2 := by
            nlinarith [sq_nonneg (lam * Y m ω - S)]
          rw [show (lam * Y m ω ^ 2 + S ^ 2 / lam) / 2 = (lam ^ 2 * Y m ω ^ 2 + S ^ 2) / (2 * lam) by
            field_simp, le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
    _ = (lam * ∫ ω, Y m ω ^ 2 ∂P + (∫ ω, (∑ k ∈ range (m + 1), x m k ω) ^ 2 ∂P) / lam) / 2 := by
        rw [integral_div, integral_add ((hYi m).const_mul lam) ((hSi m).div_const lam), integral_const_mul,
          integral_div]
    _ ≤ (lam * (ε / lam) + C0 / lam) / 2 := by
        gcongr
        exact hS2 m
    _ ≤ ε := by
        have : C0 / lam ≤ ε := by
          rw [div_le_iff₀ hlam]
          calc C0 = ε * (C0 / ε) := by field_simp
            _ ≤ ε * lam := by gcongr; linarith
        rw [mul_div_cancel₀ _ hlam.ne']
        linarith

lemma tendsto_sum_Z_sq [IsProbabilityMeasure P] (hst : s₀ ≤ t) (hmono : ∀ᵐ ω ∂P, ∀ a, Monotone fun u => β a a u ω)
    (hK : 0 ≤ K) (hcM : ∀ᵐ ω ∂P, ∀ a, ContinuousOn (fun u => M a u ω) (Icc s₀ t))
    (hcβ : ∀ᵐ ω ∂P, ∀ a a', ContinuousOn (fun u => β a a' u ω) (Icc s₀ t)) (C : ℝ)
    (hvar : ∀ᵐ ω ∂P, ∀ a a' (m : ℕ), ∑ k ∈ range (m + 1),
      |β a a' (grid s₀ t m (k + 1)) ω - β a a' (grid s₀ t m k) ω| ≤ C) (a a' : A) :
    Tendsto (fun m : ℕ => ∑ k ∈ range (m + 1), ∫ ω, ((M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) *
      (M a' (grid s₀ t m (k + 1)) ω - M a' (grid s₀ t m k) ω) -
      (β a a' (grid s₀ t m (k + 1)) ω - β a a' (grid s₀ t m k) ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  set dβ : ℕ → ℕ → Ω → ℝ := fun m k ω => β a a' (grid s₀ t m (k + 1)) ω - β a a' (grid s₀ t m k) ω with hdβ
  have hdβa (m k : ℕ) : AEStronglyMeasurable (dβ m k) P := (h.aesmβ a a' _).sub (h.aesmβ a a' _)
  have hdβb (m k : ℕ) : IsBdd P (dβ m k) := (h.isBddβ a a' _).sub (h.isBddβ a a' _)
  have hdM (b : A) (m k : ℕ) : AEStronglyMeasurable (fun ω => M b (grid s₀ t m (k + 1)) ω -
      M b (grid s₀ t m k) ω) P := (h.aesm b _).sub (h.aesm b _)
  have hdMb (b : A) (m k : ℕ) : IsBdd P (fun ω => M b (grid s₀ t m (k + 1)) ω - M b (grid s₀ t m k) ω) :=
    (h.isBdd b _).sub (h.isBdd b _)
  -- the squared bracket increments
  have hβlim : Tendsto (fun m : ℕ => ∫ ω, ∑ k ∈ range (m + 1), dβ m k ω ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_zero (fun m => aesm_finset_sum _ fun k _ => (hdβa m k).pow 2) (2 * K * C)
      (fun m => ?_) ?_
    · filter_upwards [h.bddβ, hvar] with ω hb hv
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      calc ∑ k ∈ range (m + 1), dβ m k ω ^ 2 ≤ ∑ k ∈ range (m + 1), 2 * K * |dβ m k ω| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hd : |dβ m k ω| ≤ 2 * K :=
              (abs_sub _ _).trans (by linarith [hb a a' (grid s₀ t m (k + 1)), hb a a' (grid s₀ t m k)])
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ = 2 * K * ∑ k ∈ range (m + 1), |dβ m k ω| := by rw [Finset.mul_sum]
        _ ≤ 2 * K * C := by gcongr; exact hv a a' m
    · filter_upwards [hcβ, hvar] with ω hω hv
      have hC : 0 ≤ C := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans (hv a a' 0)
      refine tendsto_zero_of_eventually_le (fun m => Finset.sum_nonneg fun k _ => sq_nonneg _) fun ε hε => ?_
      filter_upwards [eventually_dist_grid_le hst (hω a a') (show 0 < ε / (C + 1) by positivity)] with m hm
      calc ∑ k ∈ range (m + 1), dβ m k ω ^ 2 ≤ ∑ k ∈ range (m + 1), ε / (C + 1) * |dβ m k ω| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have := hm k
            rw [Real.dist_eq] at this
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = ε / (C + 1) * ∑ k ∈ range (m + 1), |dβ m k ω| := by rw [Finset.mul_sum]
        _ ≤ ε / (C + 1) * C := by gcongr; exact hv a a' m
        _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
  have h4a := h.tendsto_sum_fourth hst a (hmono.mono fun ω h => h a) hK (hcM.mono fun ω h => h a)
  have h4b := h.tendsto_sum_fourth hst a' (hmono.mono fun ω h => h a') hK (hcM.mono fun ω h => h a')
  have hup := (h4a.add h4b).add (hβlim.const_mul 2)
  simp only [add_zero, mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun m => Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _) fun m => ?_
  have hZi (k : ℕ) : Integrable (fun ω => ((M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) *
      (M a' (grid s₀ t m (k + 1)) ω - M a' (grid s₀ t m k) ω) - dβ m k ω) ^ 2) P :=
    (((hdMb a m k).mul (hdMb a' m k)).sub (hdβb m k)).integrable_sq (((hdM a m k).mul (hdM a' m k)).sub (hdβa m k))
  have h4i (b : A) : Integrable (fun ω => ∑ k ∈ range (m + 1), (M b (grid s₀ t m (k + 1)) ω -
      M b (grid s₀ t m k) ω) ^ 4) P := by
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hdMb b m k).sq.sq.integrable (((hdM b m k).pow 2).pow 2)).congr (ae_of_all _ fun ω => by ring)
  have hβi : Integrable (fun ω => ∑ k ∈ range (m + 1), dβ m k ω ^ 2) P :=
    integrable_finsetSum _ fun k _ => (hdβb m k).integrable_sq (hdβa m k)
  refine le_trans (le_of_eq (integral_finsetSum _ fun k _ => hZi k).symm) ?_
  refine le_trans (integral_mono_ae (integrable_finsetSum _ fun k _ => hZi k)
    (((h4i a).add (h4i a')).add (hβi.const_mul 2)) (ae_of_all _ fun ω => ?_)) (le_of_eq ?_)
  swap
  · rw [integral_add' ((h4i a).add (h4i a')) (hβi.const_mul 2), integral_add' (h4i a) (h4i a'), integral_const_mul]
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  set p := M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω
  set q := M a' (grid s₀ t m (k + 1)) ω - M a' (grid s₀ t m k) ω
  set r := dβ m k ω
  nlinarith [sq_nonneg (p * q + r), sq_nonneg (p ^ 2 - q ^ 2)]

variable [Fintype A]

lemma tendsto_integral_sq_quad [IsProbabilityMeasure P] (hst : s₀ ≤ t)
    (hmono : ∀ᵐ ω ∂P, ∀ a, Monotone fun u => β a a u ω)
    (hK : 0 ≤ K) (hcM : ∀ᵐ ω ∂P, ∀ a, ContinuousOn (fun u => M a u ω) (Icc s₀ t))
    (hcβ : ∀ᵐ ω ∂P, ∀ a a', ContinuousOn (fun u => β a a' u ω) (Icc s₀ t)) (C : ℝ)
    (hvar : ∀ᵐ ω ∂P, ∀ a a' (m : ℕ), ∑ k ∈ range (m + 1),
      |β a a' (grid s₀ t m (k + 1)) ω - β a a' (grid s₀ t m k) ω| ≤ C)
    (g : ℕ → ℕ → A → A → Ω → ℝ) (hgm : ∀ m k a b, (@AEStronglyMeasurable _ _ _ (𝒢 (grid s₀ t m k))) (g m k a b) P) (Cg : ℝ)
    (hgb : ∀ᵐ ω ∂P, ∀ m k a b, |g m k a b ω| ≤ Cg) :
    Tendsto (fun m : ℕ => ∫ ω, (∑ k ∈ range (m + 1), ∑ a, ∑ b, g m k a b ω *
      ((M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) * (M b (grid s₀ t m (k + 1)) ω - M b (grid s₀ t m k) ω) -
        (β a b (grid s₀ t m (k + 1)) ω - β a b (grid s₀ t m k) ω))) ^ 2 ∂P) atTop (𝓝 0) := by
  have hZ := fun a b => h.tendsto_sum_Z_sq hst hmono hK hcM hcβ C hvar a b
  have hsum : Tendsto (fun m : ℕ => (Fintype.card A : ℝ) ^ 2 * Cg ^ 2 * ∑ a, ∑ b, ∑ k ∈ range (m + 1),
      ∫ ω, ((M a (grid s₀ t m (k + 1)) ω - M a (grid s₀ t m k) ω) *
        (M b (grid s₀ t m (k + 1)) ω - M b (grid s₀ t m k) ω) -
        (β a b (grid s₀ t m (k + 1)) ω - β a b (grid s₀ t m k) ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (univ : Finset A) fun a _ =>
      tendsto_finsetSum (univ : Finset A) fun b _ => hZ a b).const_mul ((Fintype.card A : ℝ) ^ 2 * Cg ^ 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun m => integral_nonneg fun ω => sq_nonneg _) fun m => ?_
  refine (h.integral_sq_quadTransform_le (grid_mono m) (g m) (hgm m) (hgb.mono fun ω hω => hω m) (m + 1)).trans
    (le_of_eq ?_)
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end DiscreteHyp

end QD.ItoFormula
