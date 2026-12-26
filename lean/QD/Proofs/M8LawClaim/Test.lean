module

public import QD.Proofs.M8LawClaim.Step

/-!
# The characteristic function of the compensated increments under the conditioned law

`E'[1_A e^{i θ·(X_t - X_s)}] = P'(A) e^{-|θ|²(t - s)/2}` for dyadic `s ≤ t` and `A ∈ ℱ_s`, where `X = W - ∫ B`. The
proof is
the martingale central limit argument on the dyadic grids: the conditional variance is the Gaussian one up to the square
increments of the martingale `P[F | ℱ]`, which are summable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {F : Set Ω}

lemma sum_Ico_disc_sq_le (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (n K0 K1 : ℕ) (J : Finset ι) (θ : ι → ℝ) :
    ∑ k ∈ Finset.Ico K0 K1, ∫ ω, (∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) ^ 2 ∂(P[|F]) ≤
      (mesh T n : ℝ) * (∑ i ∈ J, θ i ^ 2) * (2 * Real.log (P F).toReal⁻¹) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  set q : ℝ := ∑ i ∈ J, θ i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∀ k, ∫ ω, (∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) ^ 2 ∂(P[|F]) ≤
      q * ∑ i ∈ J, ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F]) := by
    intro k
    have h2 : MemLp (fun ω => ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) 2 (P[|F]) :=
      memLp_finsetSum _ fun i _ => (memLp_disc hW hF0 n k i).const_mul _
    have h3 : ∀ i ∈ J, Integrable (fun ω => disc P ℱ W T F n i k ω ^ 2) (P[|F]) :=
      fun i _ => (memLp_disc hW hF0 n k i).integrable_sq
    rw [← integral_finsetSum _ h3, ← integral_const_mul]
    exact integral_mono h2.integrable_sq ((integrable_finsetSum _ h3).const_mul _)
      fun ω => Finset.sum_mul_sq_le_sq_mul_sq J θ fun i => disc P ℱ W T F n i k ω
  have h4 : ∀ k, 0 ≤ ∑ i ∈ J, ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F]) := fun k =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have h5 : ∑ k ∈ Finset.Ico K0 K1, ∑ i ∈ J, ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F]) ≤
      (mesh T n : ℝ) * (2 * Real.log (P F).toReal⁻¹) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => h4 k)
      (sum_integral_disc_sq_le hW hT hF hF0 n K1 J)
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h5 hq0).trans_eq ?_
  ring

/-- The exponential of the discrete compensated increments has, up to a vanishing error, the Gaussian expectation. -/
lemma norm_grid_sub_le (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (n K0 K1 : ℕ) (hK : K0 ≤ K1) (J : Finset ι) (θ : ι → ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ (gridTime T n K0)] A)
    {v V : ℝ} (hv : v = (mesh T n : ℝ) * ∑ i ∈ J, θ i ^ 2) (hv0 : 0 < v) (hV : V = ((K1 - K0 : ℕ) : ℝ) * v)
    (hV0 : 0 < V) :
    ‖(∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ k ∈ Finset.Ico K0 K1,
        (∑ i ∈ J, θ i * incr W T n k i ω - ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) : ℝ) : ℂ)) ∂(P[|F])) *
          (Real.exp (V / 2) : ℂ) - ((P[|F]).real A : ℂ)‖ ≤
      Real.exp (V / 2) * (Real.exp (v / 2) * (V * v / 4 +
        (P F).toReal⁻¹ * ((gaussFour + 1) * √(v * V)) / 4 +
        33 * Real.log (P F).toReal⁻¹ * v + 32 * (P F).toReal⁻¹ * gaussThree * V * √v)) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have hFm : MeasurableSet F := ℱ.le _ _ hF
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  set Y : ℕ → Ω → ℝ := fun k ω =>
    ∑ i ∈ J, θ i * incr W T n k i ω - ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω with hY
  set Z : ℕ → Ω → ℂ := fun K ω =>
    A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ k ∈ Finset.Ico K0 K, Y k ω : ℝ) : ℂ)) with hZ
  set u : ℕ → ℂ := fun K => (∫ ω, Z K ω ∂(P[|F])) * (Real.exp (((K - K0 : ℕ) : ℝ) * v / 2) : ℂ) with hu
  set N : ℕ := K1 - K0 with hN
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    rw [hV] at hV0
    exact h (pos_of_mul_pos_left hV0 hv0.le)
  set l : ℝ := v * √(N : ℝ) with hl
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hl0 : 0 < l := mul_pos hv0 hsN
  have hlV : l = √(v * V) := by
    rw [hV, show v * ((N : ℝ) * v) = v ^ 2 * N by ring, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0.le]
  have hZm : ∀ K, K0 ≤ K → Measurable[ℱ (gridTime T n K)] (Z K) := by
    intro K hK0
    refine (measurable_const.indicator (ℱ.mono (gridTime_mono n hK0) _ hA)).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul I))
    refine Finset.measurable_sum _ fun k hk => ?_
    have hk' := Finset.mem_Ico.1 hk
    refine (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _).sub
      (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _)
    · exact (measurable_incr_adapted hW n k i).mono (ℱ.mono (gridTime_mono n hk'.2)) le_rfl
    · exact (measurable_disc n k i).mono (ℱ.mono (gridTime_mono n hk'.2.le)) le_rfl
  have hZ1 : ∀ K ω, ‖Z K ω‖ ≤ 1 := by
    intro K ω
    simp only [hZ, norm_mul]
    rw [mul_comm I, norm_exp_ofReal_mul_I, mul_one]
    by_cases h : ω ∈ A <;> simp [h]
  set e : ℕ → ℝ := fun k => (v / 2) ^ 2 * Real.exp (v / 2) + Real.exp (v / 2) *
    ((P F).toReal⁻¹ * (v ^ 2 * gaussFour / l +
        l * ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P) / 4 +
      (33 / 2) * ∫ ω, (∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) ^ 2 ∂(P[|F]) +
      32 * ((P F).toReal⁻¹ * (v * √v * gaussThree))) with he
  have hstep : ∀ K ∈ Finset.Ico K0 K1, ‖u (K + 1) - u K‖ ≤ Real.exp (V / 2) * e K := by
    intro K hKm
    have hKm' := Finset.mem_Ico.1 hKm
    have hZint : ∀ K', K0 ≤ K' → Integrable (Z K') (P[|F]) := fun K' h =>
      Integrable.of_bound ((hZm K' h).mono (ℱ.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ (hZ1 K'))
    have hsucc : ∀ ω, Z (K + 1) ω = Z K ω * cexp (I * ((Y K ω : ℝ) : ℂ)) := by
      intro ω
      simp only [hZ]
      rw [Finset.sum_Ico_succ_top hKm'.1, ofReal_add, mul_add, Complex.exp_add, mul_assoc]
    have hcast : ((K + 1 - K0 : ℕ) : ℝ) * v / 2 = ((K - K0 : ℕ) : ℝ) * v / 2 + v / 2 := by
      rw [Nat.succ_sub hKm'.1]
      push_cast
      ring
    have hdiff : u (K + 1) - u K = (Real.exp (((K - K0 : ℕ) : ℝ) * v / 2) : ℂ) *
        ∫ ω, Z K ω * ((Real.exp (v / 2) : ℂ) * cexp (I * ((Y K ω : ℝ) : ℂ)) - 1) ∂(P[|F]) := by
      have h1 : Integrable (fun ω => (Real.exp (v / 2) : ℂ) * Z (K + 1) ω) (P[|F]) :=
        (hZint _ (hKm'.1.trans K.le_succ)).const_mul _
      have h2 : (fun ω => Z K ω * ((Real.exp (v / 2) : ℂ) * cexp (I * ((Y K ω : ℝ) : ℂ)) - 1)) =
          fun ω => (Real.exp (v / 2) : ℂ) * Z (K + 1) ω - Z K ω := by
        funext ω
        rw [hsucc]
        ring
      rw [h2, integral_sub h1 (hZint K hKm'.1), integral_const_mul]
      simp only [hu]
      rw [hcast, Real.exp_add]
      push_cast
      ring
    rw [hdiff, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (norm_step_le hW hF hF0 n K J θ (hZm K hKm'.1) (hZ1 K) hv hl0)
      (norm_nonneg _) (Real.exp_pos _).le
    have h1 : ((K - K0 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hKm'.2.le K0
    rw [hV]
    gcongr
  have htel : u K1 - u K0 = ∑ K ∈ Finset.Ico K0 K1, (u (K + 1) - u K) := (Finset.sum_Ico_sub u hK).symm
  have hu0 : u K0 = ((P[|F]).real A : ℂ) := by
    simp only [hu, hZ, Finset.Ico_self, Finset.sum_empty, ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, ofReal_one]
    rw [integral_indicator_const (1 : ℂ) hAm, Complex.real_smul, mul_one]
  have hu1 : u K1 = (∫ ω, Z K1 ω ∂(P[|F])) * (Real.exp (V / 2) : ℂ) := by
    simp only [hu, ← hN, hV]
  have hsum : ∑ K ∈ Finset.Ico K0 K1, e K ≤ Real.exp (v / 2) * (V * v / 4 +
      (P F).toReal⁻¹ * ((gaussFour + 1) * √(v * V)) / 4 +
      33 * Real.log (P F).toReal⁻¹ * v + 32 * (P F).toReal⁻¹ * gaussThree * V * √v) := by
    set d : ℕ → ℝ := fun k => ∫ ω, (probMart P ℱ T F n (k + 1) ω - probMart P ℱ T F n k ω) ^ 2 ∂P with hd
    set a : ℕ → ℝ := fun k => ∫ ω, (∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) ^ 2 ∂(P[|F]) with ha
    have hdsum : ∑ k ∈ Finset.Ico K0 K1, d k ≤ 1 := sum_probMart_incr_sq_le hFm n hK
    have hasum : ∑ k ∈ Finset.Ico K0 K1, a k ≤ v * (2 * Real.log (P F).toReal⁻¹) := by
      rw [hv]
      exact sum_Ico_disc_sq_le hW hT hF hF0 n K0 K1 J θ
    set p : ℝ := (P F).toReal⁻¹ with hp
    have hp0 : 0 ≤ p := inv_nonneg.2 ENNReal.toReal_nonneg
    have he' : ∀ k, e k = Real.exp (v / 2) * ((v / 2) ^ 2 + p * (v ^ 2 * gaussFour / l) / 4 +
        32 * (p * (v * √v * gaussThree))) + (Real.exp (v / 2) * p * l / 4) * d k +
          (Real.exp (v / 2) * (33 / 2)) * a k := by
      intro k
      simp only [he]
      ring
    simp only [he']
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, ← hN, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (Real.exp (v / 2) * p * l / 4) * ∑ k ∈ Finset.Ico K0 K1, d k ≤ Real.exp (v / 2) * p * l / 4 :=
      mul_le_of_le_one_right (by positivity) hdsum
    have h2 := mul_le_mul_of_nonneg_left hasum
      (show (0 : ℝ) ≤ Real.exp (v / 2) * (33 / 2) by positivity)
    refine (add_le_add (add_le_add le_rfl h1) h2).trans_eq ?_
    have h3 : (N : ℝ) * (v ^ 2 * gaussFour / l) = gaussFour * l := by
      have hs : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
      have hv' : v ≠ 0 := hv0.ne'
      have hsN' := hsN.ne'
      rw [hl]
      field_simp
      rw [hs]
      ring
    rw [← hlV, hV]
    linear_combination (Real.exp (v / 2) * p / 4) * h3
  have hfinal : ‖u K1 - u K0‖ ≤ Real.exp (V / 2) * ∑ K ∈ Finset.Ico K0 K1, e K := by
    rw [htel, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hstep)
  rw [hu0, hu1] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)

/-- Square convergence on a finite measure space gives convergence of the `L¹` norms. -/
lemma tendsto_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (h : Tendsto (fun n => ∫ a, f n a ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, |f n a| ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set m : ℝ := μ.real Set.univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set l : ℝ := ε / (m + 1) with hl
  have hl0 : 0 < l := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε * l) (mul_pos hε hl0)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have i1 : Integrable (fun a => f n a ^ 2 / l) μ := (hf n).integrable_sq.div_const _
  have i2 : Integrable (fun a => (f n a ^ 2 / l + l) / 2) μ := (i1.add (integrable_const _)).div_const _
  have h2 : ∫ a, |f n a| ∂μ ≤ ∫ a, (f n a ^ 2 / l + l) / 2 ∂μ := by
    refine integral_mono ((hf n).integrable one_le_two).abs i2 fun a => ?_
    have h3 := two_mul_le_add_sq (|f n a|) l
    rw [sq_abs] at h3
    have e : (f n a ^ 2 / l + l) / 2 = (f n a ^ 2 + l ^ 2) / (2 * l) := by
      field_simp
    change |f n a| ≤ (f n a ^ 2 / l + l) / 2
    rw [e, le_div_iff₀ (mul_pos two_pos hl0)]
    linarith
  rw [integral_div, integral_add i1 (integrable_const _), integral_div, integral_const, smul_eq_mul, ← hm] at h2
  have h4 : (∫ a, f n a ^ 2 ∂μ) / l < ε := (div_lt_iff₀ hl0).2 h1
  have h5 : m * l ≤ ε := by
    rw [hl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The test identity for two points of a dyadic grid. -/
lemma test_dyadic (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    {B : ι → ℝ → Ω → ℝ} (hBm : ∀ i, Measurable fun p : Ω × ℝ => B i p.2 p.1)
    (hB0 : ∀ i s ω, s ∉ Set.Ioc (0 : ℝ) T → B i s ω = 0)
    (hB2 : ∀ i, MemLp (fun p : Ω × ℝ => B i p.2 p.1) 2 (timeProd P T F))
    (hBlim : ∀ i, Tendsto (fun n => ∫ p, (stepf P ℱ W T F n i p.2 p.1 - B i p.2 p.1) ^ 2 ∂(timeProd P T F))
      atTop (𝓝 0))
    (n0 k0 k1 : ℕ) (hk : k0 ≤ k1) (J : Finset ι) (θ : ι → ℝ) {A : Set Ω}
    (hA : MeasurableSet[ℱ (gridTime T n0 k0)] A) :
    ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ i ∈ J,
        θ i * (compPath W B i (gridTime T n0 k1) ω - compPath W B i (gridTime T n0 k0) ω) : ℝ) : ℂ)) ∂(P[|F]) =
      ((P[|F]).real A : ℂ) *
        (Real.exp (-((∑ i ∈ J, θ i ^ 2) * ((gridTime T n0 k1 : ℝ) - gridTime T n0 k0) / 2)) : ℂ) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have : IsFiniteMeasure (timeProd P T F) := by
    unfold timeProd
    infer_instance
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  set s := gridTime T n0 k0 with hs
  set t := gridTime T n0 k1 with ht
  set q : ℝ := ∑ i ∈ J, θ i ^ 2 with hq
  set V : ℝ := q * ((t : ℝ) - s) with hV
  have hst : s ≤ t := gridTime_mono n0 hk
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hV0 : 0 ≤ V := mul_nonneg hq0 (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  rcases hV0.eq_or_lt with hV00 | hVpos
  · have h0 : ∀ ω, ∑ i ∈ J, θ i * (compPath W B i t ω - compPath W B i s ω) = 0 := by
      intro ω
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.1 (hV00.symm : q * ((t : ℝ) - s) = 0) with h | h
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (θ i)).1 h i hi
        rw [pow_eq_zero_iff two_ne_zero] at h1
        rw [h1, zero_mul]
      · have h1 : t = s := NNReal.coe_injective (sub_eq_zero.1 h)
        rw [h1, sub_self, mul_zero]
    simp only [h0, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [integral_indicator_const (1 : ℂ) hAm, Complex.real_smul, mul_one, ← hV00]
    simp
  have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h => by
    rw [hV, ← h, zero_mul] at hVpos
    exact lt_irrefl _ hVpos
  set p : ℝ := (P F).toReal⁻¹ with hp
  set Φ : ℕ → ℂ := fun d => ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * ((∑ k ∈ Finset.Ico (2 ^ d * k0)
      (2 ^ d * k1), (∑ i ∈ J, θ i * incr W T (n0 + d) k i ω - ∑ i ∈ J, θ i * disc P ℱ W T F (n0 + d) i k ω) : ℝ) : ℂ))
      ∂(P[|F]) with hΦ
  set v : ℕ → ℝ := fun d => (mesh T (n0 + d) : ℝ) * q with hv
  have hvpos : ∀ d, 0 < v d := fun d => mul_pos (NNReal.coe_pos.2 (mesh_pos hT _)) hqpos
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have e : v = fun d => ((mesh T n0 : ℝ) * q) * (1 / 2) ^ d := by
      funext d
      have h : (mesh T n0 : ℝ) = 2 ^ d * (mesh T (n0 + d) : ℝ) := by
        rw [mesh_refine (T := T) n0 d]
        push_cast
        ring
      simp only [hv, h, div_pow, one_pow]
      field_simp
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      ((mesh T n0 : ℝ) * q)
  have hNv : ∀ d, ((2 ^ d * k1 - 2 ^ d * k0 : ℕ) : ℝ) * v d = V := by
    intro d
    have h1 : (s : ℝ) = (2 ^ d * k0 : ℕ) * (mesh T (n0 + d) : ℝ) := by
      rw [← coe_gridTime, gridTime_refine]
    have h2 : (t : ℝ) = (2 ^ d * k1 : ℕ) * (mesh T (n0 + d) : ℝ) := by
      rw [← coe_gridTime, gridTime_refine]
    rw [Nat.cast_sub (Nat.mul_le_mul_left _ hk), hV, h1, h2]
    simp only [hv]
    ring
  -- the grid sums have the Gaussian limit
  have hlim1 : Tendsto (fun d => Φ d * (Real.exp (V / 2) : ℂ)) atTop (𝓝 ((P[|F]).real A : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set R : ℝ → ℝ := fun x => Real.exp (V / 2) * (Real.exp (x / 2) * (V * x / 4 +
      p * ((gaussFour + 1) * √(x * V)) / 4 + 33 * Real.log p * x + 32 * p * gaussThree * V * √x)) with hR
    have hRc : Continuous R := by
      rw [hR]
      fun_prop
    have hR0 : R 0 = 0 := by simp [hR]
    have h := (hRc.tendsto 0).comp hvlim
    rw [hR0] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) h
    have hA' : MeasurableSet[ℱ (gridTime T (n0 + d) (2 ^ d * k0))] A := by
      rw [gridTime_refine]
      exact hA
    exact norm_grid_sub_le hW hT hF hF0 (n0 + d) _ _ (Nat.mul_le_mul_left _ hk) J θ hA' rfl (hvpos d)
      (hNv d).symm hVpos
  -- the grid sums approximate the compensated increment
  set S : Ω → ℝ := fun ω => ∑ i ∈ J, θ i * (compPath W B i t ω - compPath W B i s ω) with hS
  set Ψ : ℂ := ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (S ω : ℂ)) ∂(P[|F]) with hΨ
  set D : ℕ → Ω × ℝ → ℝ := fun d z => ∑ i ∈ J, |θ i| *
    |stepf P ℱ W T F (n0 + d) i z.2 z.1 - B i z.2 z.1| with hD
  have hDi : ∀ d i, MemLp (fun z : Ω × ℝ => stepf P ℱ W T F (n0 + d) i z.2 z.1 - B i z.2 z.1) 2 (timeProd P T F) :=
    fun d i => (memLp_stepf hW hF0 _ i).sub (hB2 i)
  have hDint : ∀ d, Integrable (D d) (timeProd P T F) := fun d =>
    integrable_finsetSum _ fun i _ => (((hDi d i).integrable one_le_two).abs).const_mul _
  have hDlim : Tendsto (fun d => ∫ z, D d z ∂(timeProd P T F)) atTop (𝓝 0) := by
    have h1 : ∀ i, Tendsto (fun d => ∫ z, |stepf P ℱ W T F (n0 + d) i z.2 z.1 - B i z.2 z.1|
        ∂(timeProd P T F)) atTop (𝓝 0) := by
      intro i
      refine tendsto_integral_abs (fun d => hDi d i) ?_
      exact (hBlim i).comp (tendsto_atTop_mono (fun d => Nat.le_add_left d n0) tendsto_id)
    have h2 := tendsto_finsetSum J fun i _ => (h1 i).const_mul (|θ i|)
    simp only [mul_zero, Finset.sum_const_zero] at h2
    refine h2.congr fun d => ?_
    have hint : ∀ i ∈ J, Integrable (fun z => |θ i| *
        |stepf P ℱ W T F (n0 + d) i z.2 z.1 - B i z.2 z.1|) (timeProd P T F) :=
      fun i _ => (((hDi d i).integrable one_le_two).abs).const_mul _
    simp only [hD]
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have hsec : ∀ᵐ ω ∂(P[|F]), ∀ i ∈ J, IntegrableOn (fun u => B i u ω) (Set.Ioc (0 : ℝ) T) := by
    refine (ae_ball_iff J.countable_toSet).2 fun i _ => ?_
    have h := (hB2 i).integrable one_le_two
    unfold timeProd at h
    exact h.prod_right_ae
  have hclose : ∀ d, ‖Φ d - Ψ‖ ≤ ∫ z, D d z ∂(timeProd P T F) := by
    intro d
    set n := n0 + d with hn
    set K0 := 2 ^ d * k0 with hK0
    set K1 := 2 ^ d * k1 with hK1
    have hKle : K0 ≤ K1 := Nat.mul_le_mul_left _ hk
    have hs' : gridTime T n K0 = s := gridTime_refine n0 d k0
    have ht' : gridTime T n K1 = t := gridTime_refine n0 d k1
    set G : Ω → ℝ := fun ω => ∑ k ∈ Finset.Ico K0 K1,
      (∑ i ∈ J, θ i * incr W T n k i ω - ∑ i ∈ J, θ i * disc P ℱ W T F n i k ω) with hG
    have hGm : Measurable G := by
      refine Finset.measurable_sum _ fun k _ => ?_
      refine (Finset.measurable_sum _ fun i _ => (measurable_incr hW n k i).const_mul _).sub
        (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _)
      exact (measurable_disc n k i).mono (ℱ.le _) le_rfl
    have hXm : ∀ i r, AEStronglyMeasurable (compPath W B i r) (P[|F]) := by
      intro i r
      refine ((measurable_eval hW i r).aestronglyMeasurable).sub ?_
      have h1 : StronglyMeasurable fun ω => ∫ u in Set.Ioc (0 : ℝ) r, B i u.toNNReal ω := by
        have h2 : StronglyMeasurable fun z : Ω × ℝ => B i z.2.toNNReal z.1 :=
          ((hBm i).comp (measurable_fst.prodMk (measurable_coe_nnreal_real.comp
            (measurable_real_toNNReal.comp measurable_snd)))).stronglyMeasurable
        exact h2.integral_prod_right'
      refine h1.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)
      exact (intervalIntegral.integral_of_le r.coe_nonneg).symm
    have hSm : AEStronglyMeasurable S (P[|F]) := by
      have h := Finset.aestronglyMeasurable_sum J
        fun i _ => ((hXm i t).sub (hXm i s)).const_mul (θ i)
      refine h.congr (ae_of_all _ fun ω => ?_)
      simp only [hS, Finset.sum_apply, Pi.sub_apply]
    have hkey : ∀ᵐ ω ∂(P[|F]), |G ω - S ω| ≤ ∫ u in Set.Ioc (0 : ℝ) T, D d (ω, u) := by
      filter_upwards [hsec] with ω hω
      have hBi : ∀ i ∈ J, ∀ a b : ℝ, IntegrableOn (fun u => B i u ω) (Set.Ioc a b) := by
        intro i hi a b
        have h1 : Integrable ((Set.Ioc (0 : ℝ) T).indicator fun u => B i u ω) :=
          (integrable_indicator_iff measurableSet_Ioc).2 (hω i hi)
        have e : ((Set.Ioc (0 : ℝ) T).indicator fun u => B i u ω) = fun u => B i u ω := by
          funext u
          by_cases h : u ∈ Set.Ioc (0 : ℝ) T
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, hB0 i u ω h]
        rw [e] at h1
        exact h1.integrableOn
      have hstepint : ∀ i, Integrable fun u => stepf P ℱ W T F n i u ω := by
        intro i
        refine integrable_finsetSum _ fun k _ => ?_
        exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
      have htime : ∀ i ∈ J, ∀ r : ℝ≥0, timeIntegral (fun u => B i u ω) 0 r = ∫ u in Set.Ioc (0 : ℝ) r, B i u ω := by
        intro i _ r
        rw [timeIntegral, NNReal.coe_zero, intervalIntegral.integral_of_le r.coe_nonneg]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        simp only [Real.coe_toNNReal u hu.1.le]
      have hsplit : ∀ i ∈ J, compPath W B i t ω - compPath W B i s ω =
          (W i t ω - W i s ω) - ∫ u in Set.Ioc (s : ℝ) t, B i u ω := by
        intro i hi
        have h1 := setIntegral_union (μ := volume) (f := fun u => B i u ω)
          (Set.Ioc_disjoint_Ioc_of_le (le_refl (s : ℝ))) measurableSet_Ioc (hBi i hi 0 s) (hBi i hi s t)
        rw [Set.Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.2 hst)] at h1
        simp only [compPath]
        rw [htime i hi, htime i hi, h1]
        ring
      have hgrid : ∀ i, ∫ u in Set.Ioc (s : ℝ) t, stepf P ℱ W T F n i u ω =
          ∑ k ∈ Finset.Ico K0 K1, disc P ℱ W T F n i k ω := by
        intro i
        have hδ : (mesh T n : ℝ) ≠ 0 := (NNReal.coe_pos.2 (mesh_pos hT n)).ne'
        have hg : ∀ m : ℕ, ∀ u ∈ Set.Ioc ((m : ℝ) * (mesh T n : ℝ)) ((m + 1 : ℕ) * (mesh T n : ℝ)),
            stepf P ℱ W T F n i u ω = disc P ℱ W T F n i m ω / (mesh T n : ℝ) := by
          intro m u hu
          refine stepf_apply n m i ?_ ω
          rwa [coe_gridTime, coe_gridTime]
        have h := (setIntegral_grid (mesh T n).coe_nonneg hg hKle).2
        rw [← coe_gridTime, ← coe_gridTime, hs', ht'] at h
        rw [h]
        exact Finset.sum_congr rfl fun k _ => mul_div_cancel₀ _ hδ
      have hincr : ∀ i, ∑ k ∈ Finset.Ico K0 K1, incr W T n k i ω = W i t ω - W i s ω := by
        intro i
        have h := Finset.sum_Ico_sub (fun k => W i (gridTime T n k) ω) hKle
        rw [hs', ht'] at h
        exact h
      have hGS : G ω - S ω = ∑ i ∈ J, θ i * ∫ u in Set.Ioc (s : ℝ) t, (B i u ω - stepf P ℱ W T F n i u ω) := by
        have h1 : G ω = ∑ i ∈ J, θ i * ((W i t ω - W i s ω) - ∑ k ∈ Finset.Ico K0 K1, disc P ℱ W T F n i k ω) := by
          simp only [hG]
          rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.Ico K0 K1),
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, hincr i]
          ring
        rw [h1]
        simp only [hS]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsplit i hi, integral_sub (hBi i hi s t) (hstepint i).integrableOn, hgrid i]
        ring
      have hfi : ∀ i ∈ J, IntegrableOn (fun u => |θ i| * |stepf P ℱ W T F n i u ω - B i u ω|) (Set.Ioc (0 : ℝ) T) :=
        fun i hi => (((hstepint i).integrableOn.sub (hBi i hi 0 T)).abs).const_mul _
      rw [hGS]
      simp only [hD, ← hn]
      rw [integral_finsetSum _ hfi]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine abs_integral_le_integral_abs.trans ?_
      set f : ℝ → ℝ := fun u => |stepf P ℱ W T F n i u ω - B i u ω| with hf
      have e : ∫ u in Set.Ioc (s : ℝ) t, |B i u ω - stepf P ℱ W T F n i u ω| = ∫ u in Set.Ioc (s : ℝ) t, f u :=
        integral_congr_ae (ae_of_all _ fun u => abs_sub_comm _ _)
      have hf0 : f = (Set.Ioc (0 : ℝ) T).indicator f := by
        funext u
        by_cases h : u ∈ Set.Ioc (0 : ℝ) T
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]
          simp only [hf, stepf_eq_zero n i h, hB0 i u ω h, sub_self, abs_zero]
      have hfint : Integrable f := by
        rw [hf0, integrable_indicator_iff measurableSet_Ioc]
        exact ((hstepint i).integrableOn.sub (hBi i hi 0 T)).abs
      rw [e, ← integral_indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := T)), ← hf0]
      exact setIntegral_le_integral hfint (ae_of_all _ fun u => abs_nonneg _)
    have hbd : ∀ z : Ω → ℝ, AEStronglyMeasurable z (P[|F]) →
        Integrable (fun ω => A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (z ω : ℂ))) (P[|F]) := by
      intro z hz
      refine Integrable.of_bound ((aestronglyMeasurable_const.indicator hAm).mul
        (Complex.continuous_exp.comp_aestronglyMeasurable
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hz).const_mul I))) 1 (ae_of_all _ fun ω => ?_)
      rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
      by_cases h : ω ∈ A <;> simp [h]
    have hDm : Integrable (fun ω => ∫ u in Set.Ioc (0 : ℝ) T, D d (ω, u)) (P[|F]) := by
      have h := hDint d
      unfold timeProd at h
      exact h.integral_prod_left
    have hΦd : Φ d = ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G ω : ℂ)) ∂(P[|F]) := rfl
    have hDD : ∫ z, D d z ∂(timeProd P T F) = ∫ ω, (∫ u in Set.Ioc (0 : ℝ) T, D d (ω, u)) ∂(P[|F]) := by
      have h := hDint d
      unfold timeProd at h ⊢
      exact integral_prod _ h
    rw [hΦd, hΨ, ← integral_sub (hbd G hGm.aestronglyMeasurable) (hbd S hSm), hDD]
    refine norm_integral_le_of_norm_le hDm ?_
    filter_upwards [hkey] with ω hω
    refine le_trans ?_ hω
    have e : A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G ω : ℂ)) -
        A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (S ω : ℂ)) =
        A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (S ω : ℂ)) * (cexp (I * ((G ω - S ω : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast
      ring
    rw [e, norm_mul, norm_mul, mul_comm I (S ω : ℂ), norm_exp_ofReal_mul_I, mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by by_cases h : ω ∈ A <;> simp [h])).trans ?_
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hlim2 : Tendsto Φ atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hclose hDlim
  have h := tendsto_nhds_unique (hlim2.mul_const (Real.exp (V / 2) : ℂ)) hlim1
  change Ψ = _
  rw [← h, mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, mul_one]

end QD.M8LawClaim
