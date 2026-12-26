module

public import QD.Statements.M8.M8LawClaim
public import QD.Statements.Background.FollmerDrift
public import QD.Proofs.M8LawClaim.Test
public import QD.Proofs.M8LawClaim.Law
public import QD.Lib.Direction
public import QD.Lib.Lattice
public import QD.Lib.RangeOne
public import QD.Lib.TimeIntegral
public import QD.Lib.Walk

/-!
# Claim `M8LawClaim`: the conditioned law as a drifted Brownian path

For an arbitrary event `F` of `ℱ_{s_fin}` the drift is built directly: it is the `L²` limit of the dyadic drifts
`E'[ΔW_k | ℱ_{t_k}] / δ`, its energy is at most `2 log (1/P F)`, and the compensated family is a Brownian family for the
same
filtration under `P[·|F]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Matrix NNReal ENNReal Topology

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {F : Set Ω}

/-- The test identity at all times, by right continuity from the dyadic times. -/
lemma charTest_compPath (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    {B : ι → ℝ → Ω → ℝ} (hBm : ∀ i, Measurable fun p : Ω × ℝ => B i p.2 p.1)
    (hB0 : ∀ i s ω, s ∉ Set.Ioc (0 : ℝ) T → B i s ω = 0)
    (hB2 : ∀ i, MemLp (fun p : Ω × ℝ => B i p.2 p.1) 2 (timeProd P T F))
    (hBlim : ∀ i, Tendsto (fun n => ∫ p, (stepf P ℱ W T F n i p.2 p.1 - B i p.2 p.1) ^ 2 ∂(timeProd P T F))
      atTop (𝓝 0))
    (hXm : ∀ i t, Measurable[ℱ t] (compPath W B i t))
    (hXc : ∀ i, ∀ᵐ ω ∂(P[|F]), Continuous fun t => compPath W B i t ω) :
    CharTest (P[|F]) ℱ (compPath W B) := by
  intro s t hst J θ A hA
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  set k : ℝ≥0 → ℕ → ℕ := fun u m => ⌈u / mesh T m⌉₊ with hk
  set a : ℝ≥0 → ℕ → ℝ≥0 := fun u m => gridTime T m (k u m) with ha
  have hge : ∀ u m, u ≤ a u m := fun u m => (div_le_iff₀ (mesh_pos hT m)).1 (Nat.le_ceil _)
  have hle : ∀ u m, a u m ≤ u + mesh T m := by
    intro u m
    have h1 : (k u m : ℝ≥0) ≤ u / mesh T m + 1 := (Nat.ceil_lt_add_one zero_le).le
    refine (mul_le_mul_of_nonneg_right h1 zero_le).trans_eq ?_
    rw [add_mul, div_mul_cancel₀ _ (mesh_pos hT m).ne', one_mul]
  have hmesh : Tendsto (fun m => mesh T m) atTop (𝓝 0) := by
    have e : (fun m => mesh T m) = fun m => T * (1 / 2) ^ m := by
      funext m
      rw [mesh, div_pow, one_pow, mul_one_div]
    rw [e]
    have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by
      rw [div_lt_one two_pos]
      exact one_lt_two)).const_mul T
    rwa [mul_zero] at h
  have hlim : ∀ u, Tendsto (a u) atTop (𝓝 u) := by
    intro u
    have h : Tendsto (fun m => u + mesh T m) atTop (𝓝 u) := by
      have h1 := hmesh.const_add u
      rwa [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (hge u) (hle u)
  set q : ℝ := ∑ i ∈ J, θ i ^ 2 with hq
  set G : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun u v ω => ∑ i ∈ J, θ i * (compPath W B i v ω - compPath W B i u ω) with hG
  have htest : ∀ m, ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G (a s m) (a t m) ω : ℂ)) ∂(P[|F]) =
      ((P[|F]).real A : ℂ) * (Real.exp (-(q * ((a t m : ℝ) - a s m) / 2)) : ℂ) := by
    intro m
    have hk' : k s m ≤ k t m := Nat.ceil_mono (by gcongr)
    exact test_dyadic hW hT hF hF0 hBm hB0 hB2 hBlim m (k s m) (k t m) hk' J θ (ℱ.mono (hge s m) _ hA)
  have hR : Tendsto (fun m => ((P[|F]).real A : ℂ) * (Real.exp (-(q * ((a t m : ℝ) - a s m) / 2)) : ℂ)) atTop
      (𝓝 (((P[|F]).real A : ℂ) * (Real.exp (-(q * ((t : ℝ) - s) / 2)) : ℂ))) := by
    have h1 : Tendsto (fun m => (a t m : ℝ) - a s m) atTop (𝓝 ((t : ℝ) - s)) :=
      (NNReal.tendsto_coe.2 (hlim t)).sub (NNReal.tendsto_coe.2 (hlim s))
    have h2 : Continuous fun x : ℝ => ((P[|F]).real A : ℂ) * (Real.exp (-(q * x / 2)) : ℂ) := by fun_prop
    exact (h2.tendsto _).comp h1
  have hGm : ∀ u v, Measurable (G u v) := fun u v => Finset.measurable_sum _ fun i _ =>
    Measurable.const_mul (((hXm i v).mono (ℱ.le _) le_rfl).sub ((hXm i u).mono (ℱ.le _) le_rfl)) _
  have hL : Tendsto (fun m => ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G (a s m) (a t m) ω : ℂ))
      ∂(P[|F])) atTop (𝓝 (∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G s t ω : ℂ)) ∂(P[|F]))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun m => ?_) (integrable_const _)
      (fun m => ae_of_all _ fun ω => ?_) ?_
    · exact ((measurable_const.indicator hAm).mul (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp (hGm _ _)).const_mul I))).aestronglyMeasurable
    · rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
      by_cases h : ω ∈ A <;> simp [h]
    · filter_upwards [(ae_ball_iff J.countable_toSet).2 fun i _ => hXc i] with ω hω
      have h1 : Tendsto (fun m => G (a s m) (a t m) ω) atTop (𝓝 (G s t ω)) := by
        refine tendsto_finsetSum J fun i hi => Tendsto.const_mul _ ?_
        exact (((hω i hi).tendsto t).comp (hlim t)).sub (((hω i hi).tendsto s).comp (hlim s))
      have h2 : Continuous fun x : ℝ => A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (x : ℂ)) := by fun_prop
      exact (h2.tendsto _).comp h1
  have h := tendsto_nhds_unique hL (hR.congr fun m => (htest m).symm)
  have e : (fun ω => A.indicator (fun _ => (1 : ℂ)) ω * cexp (I * (G s t ω : ℂ))) =
      A.indicator fun ω => cexp (I * (G s t ω : ℂ)) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [e, integral_indicator hAm] at h
  exact h

/-- **The drift of a conditioned Brownian family**, for an arbitrary event known at time `T`. -/
theorem exists_drift_brownian (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F)
    (hF0 : P F ≠ 0) :
    ∃ B : ι → ℝ → Ω → ℝ,
      (∀ i (u : ℝ≥0), Measurable[ℱ u] (B i u)) ∧
      (∀ i, Measurable fun p : Ω × ℝ => B i p.2 p.1) ∧
      (∀ i, ∀ᵐ ω ∂(P[|F]), Integrable fun u => B i u ω) ∧
      IsBrownianFamily (P[|F]) ℱ (compPath W B) ∧
      (∀ i (s : ℝ≥0) ω, compPath W B i s ω = W i s ω - ∫ u in (0 : ℝ)..s, B i u ω) ∧
      (∀ i, MemLp (fun p : Ω × ℝ => B i p.2 p.1) 2 (timeProd P T F)) ∧
      ∀ J : Finset ι, ∑ i ∈ J, ∫ p, B i p.2 p.1 ^ 2 ∂(timeProd P T F) ≤ 2 * Real.log (P F).toReal⁻¹ := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  obtain ⟨B, hBp, hBm, hB0, hB2, hBlim, hBen⟩ := exists_drift hW hT hF hF0
  have htime : ∀ i (s : ℝ≥0) ω, compPath W B i s ω = W i s ω - ∫ u in (0 : ℝ)..s, B i u ω := by
    intro i s ω
    unfold compPath timeIntegral
    rw [NNReal.coe_zero]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le s.coe_nonneg] at hu
    simp only [Real.coe_toNNReal u hu.1]
  have hXm : ∀ i t, Measurable[ℱ t] (compPath W B i t) := fun i t =>
    (hW.2.2.2.1 i t).sub (QD.Lib.TimeIntegral.stronglyAdapted_timeIntegral (hBp i) t).measurable
  have hint : ∀ i, ∀ᵐ ω ∂(P[|F]), Integrable fun u => B i u ω := by
    intro i
    have : IsFiniteMeasure (timeProd P T F) := by
      unfold timeProd
      infer_instance
    have h := (hB2 i).integrable one_le_two
    unfold timeProd at h
    filter_upwards [h.prod_right_ae] with ω hω
    have h1 : Integrable ((Set.Ioc (0 : ℝ) T).indicator fun u => B i u ω) :=
      (integrable_indicator_iff measurableSet_Ioc).2 hω
    refine h1.congr (ae_of_all _ fun u => ?_)
    by_cases h : u ∈ Set.Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact (hB0 i u ω h).symm
  have hac : P[|F] ≪ P := cond_absolutelyContinuous
  have hXc : ∀ i, ∀ᵐ ω ∂(P[|F]), Continuous fun t => compPath W B i t ω := by
    intro i
    filter_upwards [hac.ae_le (hW.2.1 i).cont, hint i] with ω h1 h2
    have h3 : Continuous fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, B i u ω :=
      (intervalIntegral.continuous_primitive (fun _ _ => h2.intervalIntegrable) 0).comp NNReal.continuous_coe
    simp only [htime]
    exact h1.sub h3
  have hX0 : ∀ i, ∀ᵐ ω ∂(P[|F]), compPath W B i 0 ω = 0 := by
    intro i
    filter_upwards [hac.ae_le (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    rw [htime, hω, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  have htest := charTest_compPath hW hT hF hF0 hBm hB0 hB2 hBlim hXm hXc
  exact ⟨B, fun i u => ((hBp i).stronglyAdapted u).measurable, hBm, hint,
    isBrownianFamily_of_charTest hW htest hXm hX0 hXc, htime, hB2, hBen⟩

section Matrices

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared Hilbert–Schmidt norm of a combination of the directions is the sum of the squared norms. -/
lemma hsNorm_sum_direction_sq (S : Matrix Λ Λ ℝ) (b : CubeDirection Λ M → ℝ) :
    hsNorm (∑ ι : CubeDirection Λ M, (b ι : ℂ) • direction S ι) ^ 2 =
      ∑ ι : CubeDirection Λ M, b ι ^ 2 * hsNorm (direction S ι) ^ 2 := by
  have key : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.IsHermitian → ((hsNorm Z ^ 2 : ℝ) : ℂ) = (Z * Z).trace := by
    intro Z hZ
    rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [ofReal_sum, ofReal_pow, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hZ.apply j i, Complex.star_def, Complex.mul_conj']
  have hH : (∑ ι : CubeDirection Λ M, (b ι : ℂ) • direction S ι).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def, conj_ofReal]
  apply ofReal_injective
  rw [key _ hH, ofReal_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single ι]
  · rw [ofReal_mul, key _ (QD.Lib.Direction.isHermitian_direction S ι), Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul, ofReal_pow, sq]
  · intro κ _ hκ
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      QD.Lib.Direction.trace_direction_mul_direction S ι κ hκ.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ ι) h

end Matrices

theorem proof : QD.FollmerDrift.Stmt → QD.M8LawClaim.Stmt := by
  classical
  intro _
  refine ⟨4, by norm_num, ?_⟩
  intro n Λ _ c hc hdeg M hM Ω mΩ P ℱ W hW sF hsF _ Θ hΘ F hF hPF S P'
  have := hW.1
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => (hc x j).le
  have hF0 : P F ≠ 0 := (lt_of_le_of_lt zero_le hPF).ne'
  have := cond_isProbabilityMeasure (μ := P) hF0
  obtain ⟨B, hBa, hBm, hBi, hBW, htime, hB2, hBen⟩ := exists_drift_brownian hW hsF hF hF0
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg
  have hS1 : ∀ x y, S x y ≤ 1 := fun x y =>
    (Finset.single_le_sum (fun z _ => hSnn x z) (Finset.mem_univ y)).trans_eq (QD.Lib.Walk.walkMatrix_row_sum x)
  set Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω =>
    ∑ κ : CubeDirection Λ M, (B κ.toLattice u ω : ℂ) • direction S κ with hH
  have hentry : ∀ u ω p q, Hdot u ω p q = ∑ κ : CubeDirection Λ M, (B κ.toLattice u ω : ℂ) * direction S κ p q := by
    intro u ω p q
    simp only [hH, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hall : ∀ᵐ ω ∂P', ∀ κ : CubeDirection Λ M, Integrable fun u => B κ.toLattice u ω :=
    ae_all_iff.2 fun κ => hBi κ.toLattice
  refine ⟨ℱ, compPath W B, Hdot, fun _ _ h => h, hBW, fun u => ?_, fun u ω => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : Measurable[ℱ u] fun ω (p q : Λ × Fin M) =>
        ∑ κ : CubeDirection Λ M, (B κ.toLattice u ω : ℂ) * direction S κ p q := by
      let : MeasurableSpace Ω := ℱ u
      refine Measurable.of_eval fun p => Measurable.of_eval fun q => Finset.measurable_sum _ fun κ _ => ?_
      exact (Complex.measurable_ofReal.comp (hBa κ.toLattice u)).mul_const _
    have e : Hdot u = fun ω => Matrix.of fun p q : Λ × Fin M =>
        ∑ κ : CubeDirection Λ M, (B κ.toLattice u ω : ℂ) * direction S κ p q := by
      funext ω
      ext p q
      exact hentry _ _ _ _
    rw [e]
    exact h
  · unfold Matrix.IsHermitian
    simp only [hH]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S κ).eq, Complex.star_def, conj_ofReal]
  · exact QD.Lib.RangeOne.isRangeOne_sum_direction S _
  · filter_upwards [hall] with ω hω p q
    simp only [hentry]
    have h : Integrable fun u => ∑ κ : CubeDirection Λ M, (B κ.toLattice u ω : ℂ) * direction S κ p q :=
      integrable_finsetSum _ fun κ _ => (hω κ).ofReal.mul_const _
    exact h.intervalIntegrable
  · filter_upwards [hall] with ω hω s _
    ext p q
    have hi : ∀ κ ∈ (Finset.univ : Finset (CubeDirection Λ M)),
        IntervalIntegrable (fun u => (B κ.toLattice u ω : ℂ) * direction S κ p q) volume 0 s :=
      fun κ _ => ((hω κ).ofReal.mul_const _).intervalIntegrable
    have hd : M8.driftIncrement (fun u => Hdot u ω) 0 s p q =
        ∑ κ : CubeDirection Λ M, ((∫ u in (0 : ℝ)..s, B κ.toLattice u ω : ℝ) : ℂ) * direction S κ p q := by
      simp only [M8.driftIncrement, Matrix.of_apply, hentry]
      rw [intervalIntegral.integral_finsetSum hi]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    simp only [Matrix.add_apply, hd, hermitianBM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [htime, ofReal_sub]
    ring
  · have hnorm : ∀ u ω, (M : ℝ) * hsNorm (Hdot u ω) ^ 2 ≤ ∑ κ : CubeDirection Λ M, B κ.toLattice u ω ^ 2 := by
      intro u ω
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      rw [hH, hsNorm_sum_direction_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun κ _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (QD.Lib.Direction.hsNorm_direction_sq S hSnn hS1 κ) hM0.le
      rw [mul_inv_cancel₀ hM0.ne'] at h1
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (sq_nonneg _) h1
    set g : Ω × ℝ → ℝ := fun p => ∑ κ : CubeDirection Λ M, B κ.toLattice p.2 p.1 ^ 2 with hg
    have hgi : Integrable g (timeProd P sF F) := integrable_finsetSum _ fun κ _ => (hB2 _).integrable_sq
    have hg0 : ∀ p, 0 ≤ g p := fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgm : Measurable g := Finset.measurable_sum _ fun κ _ => (hBm _).pow_const 2
    have hgint : ∫ p, g p ∂(timeProd P sF F) ≤ 2 * Real.log (P F).toReal⁻¹ := by
      rw [hg, integral_finsetSum _ fun κ _ => (hB2 _).integrable_sq]
      have h := hBen (Finset.univ.image (CubeDirection.toLattice (Λ := Λ) (M := M)))
      rwa [Finset.sum_image (QD.Lib.toLattice_injective.injOn)] at h
    have hlog : 2 * Real.log (P F).toReal⁻¹ ≤ 4 * Θ := by
      have h1 : Real.exp (-(2 * Θ)) < (P F).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (measure_ne_top _ _)).1 hPF
      have h2 := Real.log_lt_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      rw [Real.log_inv]
      linarith
    calc ∫⁻ ω, (∫⁻ u in Set.Icc (0 : ℝ) sF, ENNReal.ofReal ((M : ℝ) * hsNorm (Hdot u ω) ^ 2)) ∂P'
        ≤ ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) sF, ENNReal.ofReal (g (ω, u))) ∂P' := by
          refine lintegral_mono fun ω => ?_
          rw [← setLIntegral_congr Ioc_ae_eq_Icc]
          exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hnorm u ω)
      _ = ∫⁻ p, ENNReal.ofReal (g p) ∂(timeProd P sF F) :=
          (lintegral_prod _ (ENNReal.measurable_ofReal.comp hgm).aemeasurable).symm
      _ = ENNReal.ofReal (∫ p, g p ∂(timeProd P sF F)) :=
          (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
      _ ≤ ENNReal.ofReal (4 * Θ) := ENNReal.ofReal_le_ofReal (hgint.trans hlog)

end QD.M8LawClaim
