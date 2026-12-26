module

public import QD.Proofs.M12Mass.Shift
public import QD.Proofs.M12Mass.Sample
public import QD.Defs.M11.Inputs
public import QD.Lib.BrownianIncrementLaw
public import QD.Lib.InputShift
public import QD.Lib.LatticeNoise

/-!
# Lemma 17.5: from the samples to the Gaussian average at one conductance field

proof of Lemma 17.5: the estimate holds outside an event of small probability, and on that event the mass is
bounded while the boundary trace has bounded second moment (Proposition 15.3), so Cauchy-Schwarz bounds the difference of the
means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M12Mass

open QD.Lib.BrownianIncrementLaw QD.Lib.LatticeNoise

variable {M : ℕ}

/-- The average of the normalized boundary traces over the sites of `T`, as a function of the inputs. -/
noncomputable def avgField {Λ : Finset Site} (T : Finset Λ) (E : ℝ) (ω : Input M) : ℝ :=
  (∑ y ∈ T, bT E (noiseMatrix (inputShift y.1 ω).1 (inputShift y.1 ω).2) / vStarReal E) / T.card

lemma measurable_avgField {Λ : Finset Site} (T : Finset Λ) (E : ℝ) : Measurable (avgField (M := M) T E) := by
  unfold avgField
  refine (Finset.measurable_fun_sum _ fun y _ => (?_ : Measurable _).div_const _).div_const _
  exact (measurable_bT E).comp (measurable_noiseMatrix.comp (QD.Lib.InputShift.measurable_inputShift y.1))

/-- The square of the average is at most the average of the squares. -/
lemma sq_avgField_le {Λ : Finset Site} {T : Finset Λ} (hT : T.Nonempty) (E : ℝ) (ω : Input M) :
    avgField T E ω ^ 2 ≤
      (∑ y ∈ T, bT E (shiftMat y.1 (noiseMatrix ω.1 ω.2)) ^ 2) / T.card / vStarReal E ^ 2 := by
  have hN : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 hT)
  have e : avgField T E ω = (∑ y ∈ T, bT E (shiftMat y.1 (noiseMatrix ω.1 ω.2))) / T.card / vStarReal E := by
    unfold avgField
    simp only [noise_inputShift]
    rw [← Finset.sum_div, div_div, div_div, mul_comm]
  rw [e, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun y => bT E (shiftMat y.1 (noiseMatrix ω.1 ω.2)))
  refine (mul_le_mul_of_nonneg_right h hN.le).trans_eq ?_
  ring

/-- The mass is between `0` and `2` when the clipping radius is at most one. -/
lemma abs_auxMass_le (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (x : Site) (h0 : 0 ≤ massClipRadius M)
    (h1 : massClipRadius M ≤ 1) : |auxMass sol E J ω x| ≤ 2 := by
  unfold auxMass clipTo
  refine abs_le.2 ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) ?_⟩
  exact (min_le_left _ _).trans (by linarith)

/-- **The difference of the two Gaussian means at one field**, from the estimate outside a small event. -/
lemma field_average {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) {sol : UpperSolMap M} {E J K Kb Cm : ℝ}
    (hJ : 2 ≤ J) (hK : 0 ≤ K) (hKb : 0 ≤ Kb) (hCm : 0 ≤ Cm) (hρ0 : 0 ≤ massClipRadius M) (hρ1 : massClipRadius M ≤ 1)
    {Λ : Finset Site} {T : Finset Λ} (hT : T.Nonempty) (hv : 0 < vStarReal E)
    (hint : Integrable (fun w => auxMass sol E J (c, w) 0) (stdGauss (LatticeDirection M)))
    {bad : Set Ω} (hbad : P bad ≤ ENNReal.ofReal (Kb * J ^ (-(1 / 2 : ℝ))))
    (hpt : ∀ᵐ ω ∂P, ω ∉ bad →
      |auxMass sol E J (c, fun ι => W ι (timeOf J).toNNReal ω / √((timeOf J).toNNReal : ℝ)) 0 -
        avgField T E (c, fun ι => W ι 1 ω)| ≤ K * J ^ (-(1 / 4 : ℝ)))
    (hmom : ∀ x : Site, ∫⁻ ω, ENNReal.ofReal (bT E (shiftMat x (latticeBM c W 1 ω)) ^ 2) ∂P ≤ ENNReal.ofReal Cm) :
    Integrable (fun w => avgField T E (c, w)) (stdGauss (LatticeDirection M)) ∧
    |(∫ w, auxMass sol E J (c, w) 0 ∂(stdGauss (LatticeDirection M))) -
        ∫ w, avgField T E (c, w) ∂(stdGauss (LatticeDirection M))| ≤
      (K + 3 * Kb + Cm / vStarReal E ^ 2) * J ^ (-(1 / 4 : ℝ)) := by
  have : IsProbabilityMeasure P := hW.1
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set wJ : Ω → LatticeDirection M → ℝ := fun ω ι => W ι (timeOf J).toNNReal ω / √((timeOf J).toNNReal : ℝ) with hwJ
  set w1 : Ω → LatticeDirection M → ℝ := fun ω ι => W ι 1 ω with hw1
  have hs : (timeOf J).toNNReal ≠ 0 := by
    have k : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    exact (Real.toNNReal_pos.2 (sub_pos.2 k)).ne'
  have lawJ : HasLaw wJ (stdGauss (LatticeDirection M)) P := hasLaw_std_val hW hs
  have law1 : HasLaw w1 (stdGauss (LatticeDirection M)) P := by
    refine (hasLaw_std_val hW (s := 1) one_ne_zero).congr (Filter.Eventually.of_forall fun ω => funext fun ι => ?_)
    simp only [hw1, NNReal.coe_one, Real.sqrt_one, div_one]
  have hmA : Measurable fun w : LatticeDirection M → ℝ => avgField T E (c, w) :=
    (measurable_avgField T E).comp measurable_prodMk_left
  set F : Ω → ℝ := fun ω => auxMass sol E J (c, wJ ω) 0 with hF
  set A : Ω → ℝ := fun ω => avgField T E (c, w1 ω) with hA
  have hmw1 : Measurable w1 := measurable_pi_iff.2 fun ι => measurable_W hW ι 1
  have hAm : Measurable A := hmA.comp hmw1
  have hFint : Integrable F P := by
    have k : Integrable (fun w => auxMass sol E J (c, w) 0) (P.map wJ) := by rwa [lawJ.map_eq]
    exact k.comp_aemeasurable lawJ.aemeasurable
  have hN : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 hT)
  have hv2 : 0 < vStarReal E ^ 2 := pow_pos hv 2
  have hsq : ∫⁻ ω, ENNReal.ofReal (A ω ^ 2) ∂P ≤ ENNReal.ofReal (Cm / vStarReal E ^ 2) := by
    set f : Site → Ω → ℝ := fun x ω => bT E (shiftMat x (latticeBM c W 1 ω)) ^ 2 with hf
    have hfm : ∀ x : Site, Measurable (f x) := by
      intro x
      have e : f x = fun ω => bT E (noiseMatrix (inputShift x (c, w1 ω)).1 (inputShift x (c, w1 ω)).2) ^ 2 := by
        funext ω
        rw [noise_inputShift]
        rfl
      rw [e]
      exact ((measurable_bT E).comp (measurable_noiseMatrix.comp ((QD.Lib.InputShift.measurable_inputShift x).comp
        (measurable_const.prodMk hmw1)))).pow_const 2
    have h1 : ∀ ω, ENNReal.ofReal (A ω ^ 2) ≤
        (∑ y ∈ T, ENNReal.ofReal (f y.1 ω)) * ENNReal.ofReal (((T.card : ℝ) * vStarReal E ^ 2)⁻¹) := by
      intro ω
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => sq_nonneg _, ← ENNReal.ofReal_mul
        (Finset.sum_nonneg fun y _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((sq_avgField_le hT E (c, w1 ω)).trans_eq ?_)
      rw [div_div, div_eq_mul_inv]
      rfl
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ fun y _ => (hfm y.1).ennreal_ofReal),
      lintegral_finsetSum _ fun y _ => (hfm y.1).ennreal_ofReal]
    refine (mul_le_mul' (Finset.sum_le_sum fun y _ => hmom y.1) le_rfl).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hCm)]
    congr 1
    field_simp
  have hA2 : Integrable (fun ω => A ω ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hAm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)).1 (hsq.trans_lt ENNReal.ofReal_lt_top).ne
  have hA2le : ∫ ω, A ω ^ 2 ∂P ≤ Cm / vStarReal E ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (hAm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hCm hv2.le) hsq
  have hAint : Integrable A P := by
    refine (hA2.add (integrable_const 1)).mono' hAm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have := sq_nonneg (|A ω| - 1)
    rw [sub_sq, sq_abs] at this
    nlinarith [abs_nonneg (A ω)]
  have hAint' : Integrable (fun w => avgField T E (c, w)) (stdGauss (LatticeDirection M)) := by
    rw [← law1.map_eq]
    exact (integrable_map_measure hmA.aestronglyMeasurable law1.aemeasurable).2 hAint
  refine ⟨hAint', ?_⟩
  have eF : ∫ w, auxMass sol E J (c, w) 0 ∂(stdGauss (LatticeDirection M)) = ∫ ω, F ω ∂P :=
    (lawJ.integral_comp hint.aestronglyMeasurable).symm
  have eA : ∫ w, avgField T E (c, w) ∂(stdGauss (LatticeDirection M)) = ∫ ω, A ω ∂P :=
    (law1.integral_comp hAint'.aestronglyMeasurable).symm
  rw [eF, eA, ← integral_sub hFint hAint]
  set q : ℝ := J ^ (-(1 / 4 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hJ0 _
  set h : ℝ := J ^ (-(1 / 2 : ℝ)) with hh
  have hhq : h = q * q := by
    rw [hh, hq, ← Real.rpow_add hJ0]
    norm_num
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  set bad' := toMeasurable P bad with hbad'
  have hbm : MeasurableSet bad' := measurableSet_toMeasurable _ _
  have hPbad : P.real bad' ≤ Kb * h := by
    rw [measureReal_def, hbad', measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKb (Real.rpow_nonneg hJ0.le _)) hbad
  set G : Ω → ℝ := fun ω => K * q + bad'.indicator (fun ω => 2 + q⁻¹ / 2 + q / 2 * A ω ^ 2) ω with hG
  have hinner : Integrable (fun ω => 2 + q⁻¹ / 2 + q / 2 * A ω ^ 2) P := (integrable_const _).add (hA2.const_mul _)
  have hGint : Integrable G P := (integrable_const _).add (hinner.indicator hbm)
  have hle : ∀ᵐ ω ∂P, ‖F ω - A ω‖ ≤ G ω := by
    filter_upwards [hpt] with ω hω
    rw [Real.norm_eq_abs]
    by_cases hb : ω ∈ bad'
    · rw [hG]
      dsimp only
      rw [Set.indicator_of_mem hb]
      have h1 : |F ω| ≤ 2 := abs_auxMass_le sol E J _ 0 hρ0 hρ1
      have h2 : |A ω| ≤ q⁻¹ / 2 + q / 2 * A ω ^ 2 := by
        have k : 0 ≤ (q * |A ω| - 1) ^ 2 / (2 * q) := div_nonneg (sq_nonneg _) (by linarith)
        have e : (q * |A ω| - 1) ^ 2 / (2 * q) = q⁻¹ / 2 + q / 2 * A ω ^ 2 - |A ω| := by
          rw [← sq_abs (A ω)]
          field_simp
          ring
        linarith
      have h3 := abs_sub (F ω) (A ω)
      have h4 : 0 ≤ K * q := mul_nonneg hK hq0.le
      linarith
    · have k : ω ∉ bad := fun k => hb (subset_toMeasurable _ _ k)
      rw [hG]
      dsimp only
      rw [Set.indicator_of_notMem hb, add_zero]
      exact hω k
  have key := norm_integral_le_of_norm_le hGint hle
  rw [Real.norm_eq_abs] at key
  refine key.trans ?_
  have eG : ∫ ω, G ω ∂P = K * q + ((2 + q⁻¹ / 2) * P.real bad' + q / 2 * ∫ ω in bad', A ω ^ 2 ∂P) := by
    rw [hG, integral_add (integrable_const _) (hinner.indicator hbm), integral_const, probReal_univ, one_smul,
      integral_indicator hbm, integral_add (integrable_const _) (hA2.const_mul _).integrableOn, setIntegral_const,
      smul_eq_mul, integral_const_mul, mul_comm (P.real bad')]
  have hset : ∫ ω in bad', A ω ^ 2 ∂P ≤ Cm / vStarReal E ^ 2 :=
    (setIntegral_le_integral hA2 (Filter.Eventually.of_forall fun ω => sq_nonneg _)).trans hA2le
  rw [eG]
  have h1 : (2 + q⁻¹ / 2) * P.real bad' ≤ (2 + q⁻¹ / 2) * (Kb * h) :=
    mul_le_mul_of_nonneg_left hPbad (by positivity)
  have h2 : (2 + q⁻¹ / 2) * (Kb * h) ≤ 3 * Kb * q := by
    have e : (2 + q⁻¹ / 2) * (Kb * h) = Kb * q * (2 * q + 1 / 2) := by
      rw [hhq]
      field_simp
    rw [e]
    have : Kb * q * (2 * q + 1 / 2) ≤ Kb * q * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hKb hq0.le)
    linarith
  have h3 : q / 2 * ∫ ω in bad', A ω ^ 2 ∂P ≤ q * (Cm / vStarReal E ^ 2) := by
    have k0 : 0 ≤ Cm / vStarReal E ^ 2 := div_nonneg hCm hv2.le
    exact mul_le_mul (by linarith) hset (setIntegral_nonneg hbm fun ω _ => sq_nonneg _) hq0.le
  have e : (K + 3 * Kb + Cm / vStarReal E ^ 2) * q = K * q + 3 * Kb * q + q * (Cm / vStarReal E ^ 2) := by ring
  rw [e]
  linarith

end QD.M12Mass
