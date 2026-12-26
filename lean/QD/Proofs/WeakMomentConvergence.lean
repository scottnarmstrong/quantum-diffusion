module

public import QD.Statements.Background.WeakMomentConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weak convergence with a bounded higher moment: the proof

Truncating `‖x‖ ^ q` at the levels `k` and using monotone convergence, the eventual bound on the `q`-th moments of `μ_a`
passes to the weak limit `ν`. Truncating `f` to `[-M, M]` with `M = K (1 + R ^ p)`, `R ≥ 1`, changes it by at most
`2 K R ^ (p - q) ‖x‖ ^ q`, so the integrals of `f` and of its truncation differ by at most `2 K R ^ (p - q) C`, uniformly
over all measures with `q`-th moment at most `C`. The truncation is bounded and continuous.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace QD.WeakMomentConvergence

/-- Truncating `t` to `[-M, M]` moves it by at most `|t|`, and not at all if `|t| ≤ M`. -/
lemma abs_sub_clamp_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |t - max (-M) (min t M)| ≤ |t| := by
  rcases le_total t M with h | h <;> rcases le_total (-M) t with h' | h' <;>
    rcases abs_cases t with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h', abs_le,
      show -M ≤ M by linarith] <;>
    constructor <;> linarith

/-- The error made by truncating a number of growth `a ^ p` at the level `K (1 + R ^ p)` is controlled by `a ^ q`. -/
lemma abs_sub_clamp_le_rpow {p q K R a t : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hK : 0 ≤ K) (hR : 1 ≤ R) (ha : 0 ≤ a)
    (ht : |t| ≤ K * (1 + a ^ p)) :
    |t - max (-(K * (1 + R ^ p))) (min t (K * (1 + R ^ p)))| ≤ 2 * K * R ^ (p - q) * a ^ q := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hM : 0 ≤ K * (1 + R ^ p) := by positivity
  by_cases h : |t| ≤ K * (1 + R ^ p)
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]
    positivity
  have hRa : R ≤ a := by
    by_contra hc
    push Not at h hc
    have : a ^ p ≤ R ^ p := Real.rpow_le_rpow ha hc.le hp
    exact absurd (ht.trans (by gcongr)) h.not_ge
  have ha0 : 0 < a := hR0.trans_le hRa
  have h1 : 1 ≤ a ^ p := Real.one_le_rpow (hR.trans hRa) hp
  have h2 : a ^ p ≤ R ^ (p - q) * a ^ q := by
    calc a ^ p = a ^ (p - q) * a ^ q := by rw [← Real.rpow_add ha0, sub_add_cancel]
      _ ≤ R ^ (p - q) * a ^ q := by
        gcongr ?_ * _
        exact Real.rpow_le_rpow_of_nonpos hR0 hRa (by linarith)
  calc _ ≤ |t| := abs_sub_clamp_le hM t
    _ ≤ K * (1 + a ^ p) := ht
    _ ≤ 2 * K * a ^ p := by nlinarith [mul_le_mul_of_nonneg_left h1 hK]
    _ ≤ 2 * K * (R ^ (p - q) * a ^ q) := by gcongr
    _ = 2 * K * R ^ (p - q) * a ^ q := by ring

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A bound on the `q`-th moments passes to weak limits. -/
lemma lintegral_rpow_le_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (hμ : Tendsto μ l (𝓝 ν)) {q : ℝ} (hq : 0 ≤ q) {C : ℝ≥0∞}
    (hC : ∀ᶠ a in l, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂(μ a : Measure E) ≤ C) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂(ν : Measure E) ≤ C := by
  have hcont : Continuous fun x : E => ‖x‖ ^ q := continuous_norm.rpow_const fun _ => Or.inr hq
  let g : ℕ → BoundedContinuousFunction E ℝ := fun k => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (‖x‖ ^ q) k) (hcont.min continuous_const) k fun x => by
      rw [Real.norm_of_nonneg (le_min (by positivity) k.cast_nonneg)]
      exact min_le_right _ _
  have hg0 : ∀ k x, 0 ≤ g k x := fun k x => le_min (Real.rpow_nonneg (norm_nonneg x) q) k.cast_nonneg
  have hof : ∀ (ρ : ProbabilityMeasure E) k,
      ENNReal.ofReal (∫ x, g k x ∂(ρ : Measure E)) = ∫⁻ x, ENNReal.ofReal (g k x) ∂(ρ : Measure E) :=
    fun ρ k => ofReal_integral_eq_lintegral_ofReal ((g k).integrable _) (ae_of_all _ (hg0 k))
  have hbound : ∀ k, ∫⁻ x, ENNReal.ofReal (g k x) ∂(ν : Measure E) ≤ C := fun k => by
    rw [← hof]
    refine le_of_tendsto (ENNReal.tendsto_ofReal
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ (g k))) ?_
    filter_upwards [hC] with a ha
    rw [hof]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ha
  have hsup : ∀ x : E, ENNReal.ofReal (‖x‖ ^ q) = ⨆ k, ENNReal.ofReal (g k x) := fun x => by
    refine le_antisymm (le_iSup_of_le ⌈‖x‖ ^ q⌉₊ ?_) (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _))
  have hmono : Monotone fun k x => ENNReal.ofReal (g k x) := fun k m hkm x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hkm))
  rw [lintegral_congr hsup, lintegral_iSup (fun k => (g k).continuous.measurable.ennreal_ofReal) hmono]
  exact iSup_le hbound

/-- Under a `q`-th moment bound, a function of growth `‖x‖ ^ p`, `p < q`, is integrable, and truncating it at the level
`K (1 + R ^ p)` changes its integral by at most `2 K R ^ (p - q) C`. -/
lemma integrable_and_abs_integral_sub_le (ρ : Measure E) [IsProbabilityMeasure ρ] {p q C K : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hmom : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂ρ ≤ ENNReal.ofReal C)
    {f : E → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ K * (1 + ‖x‖ ^ p)) :
    Integrable f ρ ∧ ∀ R, 1 ≤ R →
      |∫ x, f x ∂ρ - ∫ x, max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))) ∂ρ| ≤ 2 * K * R ^ (p - q) * C := by
  have hq : 0 ≤ q := hp.trans hpq.le
  have hcont : Continuous fun x : E => ‖x‖ ^ q := continuous_norm.rpow_const fun _ => Or.inr hq
  have h0 : ∀ x : E, 0 ≤ ‖x‖ ^ q := fun x => Real.rpow_nonneg (norm_nonneg x) q
  have hint : Integrable (fun x : E => ‖x‖ ^ q) ρ :=
    ⟨hcont.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (hmom.trans_lt ENNReal.ofReal_lt_top)⟩
  have hle : ∫ x, ‖x‖ ^ q ∂ρ ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC hmom
  have hpow : ∀ x : E, ‖x‖ ^ p ≤ 1 + ‖x‖ ^ q := fun x => by
    rcases le_total ‖x‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg x) h hp).trans (le_add_of_nonneg_right (h0 x))
    · exact (Real.rpow_le_rpow_of_exponent_le h hpq.le).trans (le_add_of_nonneg_left zero_le_one)
  have hfi : Integrable f ρ := by
    have hdom : Integrable (fun x : E => K * (1 + (1 + ‖x‖ ^ q))) ρ :=
      ((integrable_const (1 : ℝ)).add ((integrable_const (1 : ℝ)).add hint)).const_mul K
    refine hdom.mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (hfb x).trans ?_
    gcongr
    exact hpow x
  refine ⟨hfi, fun R hR => ?_⟩
  set M := K * (1 + R ^ p) with hMdef
  have hM : 0 ≤ M := by
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  have hclamp : Integrable (fun x => max (-M) (min (f x) M)) ρ := by
    refine Integrable.of_bound (continuous_const.max (hf.min continuous_const)).measurable.aestronglyMeasurable M
      (ae_of_all _ fun x => ?_)
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [← integral_sub hfi hclamp, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul (2 * K * R ^ (p - q))) (ae_of_all _ fun x => ?_)).trans ?_
  · exact abs_sub_clamp_le_rpow hp hpq hK hR (norm_nonneg x) (hfb x)
  · rw [integral_const_mul]
    have : 0 ≤ R := zero_le_one.trans hR
    gcongr

/-- Weak convergence and a bounded `q`-th moment give convergence of the integrals of continuous functions of growth
`‖x‖ ^ p`, `p < q`. -/
theorem proof : QD.WeakMomentConvergence.Stmt := by
  intro E _ _ _ ι l _ μ ν hμ p q C hp hpq hC f K hf hfb
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hfb 0))
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg _) p))
  set D := max C 0 with hDdef
  have hD : 0 ≤ D := le_max_right _ _
  have hCD : ∀ᶠ a in l, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂(μ a : Measure E) ≤ ENNReal.ofReal D :=
    hC.mono fun a ha => ha.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hν := integrable_and_abs_integral_sub_le (ν : Measure E) hp hpq hD hK
    (lintegral_rpow_le_of_tendsto hμ (hp.trans hpq.le) hCD) hf hfb
  refine ⟨hν.1, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have htail : Tendsto (fun R : ℝ => 2 * K * R ^ (p - q) * D) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero, zero_mul] using
      ((tendsto_rpow_neg_atTop (sub_pos.2 hpq)).const_mul (2 * K)).mul_const D
  obtain ⟨R, hRε, hR⟩ := ((htail.eventually_lt_const (div_pos hε three_pos)).and (eventually_ge_atTop 1)).exists
  have hM : 0 ≤ K * (1 + R ^ p) := by
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  let F : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))))
    (continuous_const.max (hf.min continuous_const)) (K * (1 + R ^ p))
    fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hF := Metric.tendsto_nhds.1 (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F) (ε / 3)
    (div_pos hε three_pos)
  filter_upwards [hF, hCD] with a ha hmom
  have h1 := (integrable_and_abs_integral_sub_le (μ a : Measure E) hp hpq hD hK hmom hf hfb).2 R hR
  have h2 := hν.2 R hR
  change dist (∫ x, max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))) ∂(μ a : Measure E))
    (∫ x, max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))) ∂(ν : Measure E)) < ε / 3 at ha
  rw [← Real.dist_eq] at h1 h2
  rw [dist_comm] at h2
  refine (dist_triangle4 _ (∫ x, max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))) ∂(μ a : Measure E))
    (∫ x, max (-(K * (1 + R ^ p))) (min (f x) (K * (1 + R ^ p))) ∂(ν : Measure E)) _).trans_lt ?_
  linarith

end QD.WeakMomentConvergence
