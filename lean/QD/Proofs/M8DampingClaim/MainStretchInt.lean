module

public import QD.Proofs.M8DampingClaim.FarCut
public import QD.Lib.Approx
public import QD.Lib.BranchRegularity.Branch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QD.Lib.M8Stretch.ItoSetup

/-!
# Main part of (13.21): the drifts are integrable on the live interval for every `ω`

Lemma 7.12 asks the drift entries of `X` to be interval integrable on `[s_in, t]`, `t ≤ σ`, and Lemma 7.13 the norm of the
cut residual drift on `[s_in, σ]`, **for every `ω`**. Instead of modifying the process on a null set, both are obtained pathwise:
the integrand is a measurable function of the state `(t, H'_t, g_t)` (`ItoMeas`), the state is continuous on `[s_in, σ]` for every
`ω` (`ItoSetup.continuousOn_state`), and the integrand is bounded there, the bounds coming from the coefficient data
`FarCoeffData` that the good set provides at every live time (`norm_pairDrift_le`: `‖drift‖ ≤ 60K^{17} + 9K^{13}`;
`far_cut_drift_le` for the cut drift).

**Names.** `intervalIntegrable_comp_state` (generic), `norm_pairDrift_le`, `pi_norm_le_of_norm_le`,
`measurable_cutDriftAt`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

open QD.Lib.M8Stretch

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **A bounded measurable function of a state continuous on `[a, b]` is interval integrable on `[a, b]`.** -/
lemma intervalIntegrable_comp_state {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Φ : ℝ≥0 × InState Λ M → E} (hΦ : Measurable Φ) {st : ℝ≥0 → InState Λ M}
    {a b : ℝ≥0} (hab : a ≤ b) (hc : ContinuousOn st (Icc a b)) {B : ℝ}
    (hB : ∀ u, a ≤ u → u ≤ b → ‖Φ (u, st u)‖ ≤ B) :
    IntervalIntegrable (fun r : ℝ => Φ (r.toNNReal, st r.toNNReal)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.2 hab)]
  have hmap : MapsTo (fun r : ℝ => r.toNNReal) (Icc (a : ℝ) b) (Icc a b) := fun r hr =>
    ⟨(Real.le_toNNReal_iff_coe_le (a.2.trans hr.1)).2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hf : ContinuousOn (fun r : ℝ => (r.toNNReal, st r.toNNReal)) (Icc (a : ℝ) b) :=
    continuous_real_toNNReal.continuousOn.prodMk (hc.comp continuous_real_toNNReal.continuousOn hmap)
  have hm := (hΦ.comp_aemeasurable (hf.aemeasurable (μ := volume) measurableSet_Icc)).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable B ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
  obtain ⟨h1, h2⟩ := hmap (Ioc_subset_Icc_self hr)
  exact hB _ h1 h2

/-- The entries as a plain function have sup norm at most the operator norm. -/
lemma pi_norm_le_of_norm_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {B : ℝ} (h : ‖A‖ ≤ B) :
    ‖Matrix.of.symm A‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans h
  refine (pi_norm_le_iff_of_nonneg hB).2 fun x => (pi_norm_le_iff_of_nonneg hB).2 fun y => ?_
  exact (QD.Lib.Walk.norm_entry_le_norm A x y).trans h

variable {S : Matrix Λ Λ ℝ} {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : ℝ}

/-- **The drift of `X = 𝒳(G, G^*)` over all roots is bounded**: `‖drift‖ ≤ 60K^{17} + 9K^{13}`. -/
lemma norm_pairDrift_le (d : FarCoeffData S s G K) :
    ‖M3.pairDriftOn S s G Gᴴ Finset.univ‖ ≤ 60 * K ^ 17 + 9 * K ^ 13 := by
  have hK := d.K_nonneg
  have hM := d.one_le_M
  have dc := d.conjTranspose
  have h1 : ‖twoRes (M3.resolventDriftOn S s G Finset.univ) Gᴴ‖ ≤ 30 * K ^ 16 * K :=
    (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans
      (mul_le_mul d.drift_le dc.norm_G (norm_nonneg _) (by positivity))
  have h2 : ‖twoRes G (M3.resolventDriftOn S s Gᴴ Finset.univ)‖ ≤ K * (30 * K ^ 16) :=
    (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul d.norm_G dc.drift_le (norm_nonneg _) hK)
  have h3 : ‖∑ b : Root Λ, ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
      twoRes (resolventNoise S s G ι) (resolventNoise S s Gᴴ ι)‖ ≤ K * (3 * K ^ 6 * (3 * K ^ 6)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun ι _ =>
      (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans
        (mul_le_mul (d.noise_le ι) (dc.noise_le ι) (norm_nonneg _) (by positivity))).trans ?_
    exact d.sum_roots_dirs_le (by positivity)
  unfold M3.pairDriftOn
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans ?_)
  nlinarith [h1, h2]

/-- The norm of the cut residual drift of Lemma 7.13 is a measurable function of the state. -/
lemma measurable_cutDriftAt (S : Matrix Λ Λ ℝ) (z : ℂ) (η : ℝ) (χ : (Fin 3 → ℝ) → ℝ) (n' : ℝ) (i : Fin 3) :
    Measurable fun p : ℝ≥0 × InState Λ M => matOpNorm (cutCoeff (heightLength (1 - p.1) η) χ n' i
      (M3.residualDrift S p.1 (resAt S z p) (resAt S z p)ᴴ Finset.univ)) := by
  have hR : MeasM fun p : ℝ≥0 × InState Λ M =>
      M3.residualDrift S p.1 (resAt S z p) (resAt S z p)ᴴ Finset.univ := by
    refine (QD.Lib.DriftMeas.measM_pairDriftOn S measurable_time_fst (measM_resAt S z) (measM_resAt_conj S z) _).sub ?_
    exact QD.Lib.DriftMeas.measM_sum _ fun b _ =>
      ((measM_twoRes (measM_resAt S z) (measM_resAt_conj S z)).mul (measM_const _)).mul
        (measM_twoRes (measM_resAt S z) (measM_resAt_conj S z))
  have hc : Measurable fun p : ℝ≥0 × InState Λ M => (((heightLength (1 - p.1) η ^ 202)⁻¹ : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.measurable.comp (Measurable.inv (Measurable.pow_const ?_ 202))
    exact ((measurable_const.sub measurable_time_fst).add measurable_const).pow_const _
  have hD := measM_siteDisplace hR (Pi.single i 200)
  have hcut : MeasM fun p : ℝ≥0 × InState Λ M => cutCoeff (heightLength (1 - p.1) η) χ n' i
      (M3.residualDrift S p.1 (resAt S z p) (resAt S z p)ᴴ Finset.univ) :=
    MeasM.smul hc (hD.sub fun x y => measurable_const.mul (hD x y))
  exact QD.Lib.BranchRegularity.continuous_matOpNorm.measurable.comp (measurable_ofSymm hcut)

end QD.M8DampingClaim
