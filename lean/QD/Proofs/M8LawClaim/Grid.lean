module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic drift of a Brownian family conditioned on an event: the discrete energy

`a_{n,k} = E'[ΔW_k | ℱ_{t_k}]` on the dyadic grid of mesh `T/2ⁿ`, under `P' = P[·|F]` with `F ∈ ℱ_T`. The discrete
energy
`∑_k E'|a_{n,k}|² ≤ 2 (T/2ⁿ) log (1/P F)`, by comparing the exponential functional of the drift with its expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {F : Set Ω}

/-- The mesh of the `n`-th dyadic grid. -/
noncomputable def mesh (T : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  T / 2 ^ n

/-- The `k`-th point of the `n`-th dyadic grid. -/
noncomputable def gridTime (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  k * mesh T n

/-- The increment of `W_i` over the `k`-th interval of the `n`-th grid. -/
noncomputable def incr (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n k : ℕ) (i : ι) (ω : Ω) : ℝ :=
  W i (gridTime T n (k + 1)) ω - W i (gridTime T n k) ω

/-- The discrete drift `E'[ΔW_k | ℱ_{t_k}]`, set to `0` after the time `T`. -/
noncomputable def disc (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (F : Set Ω)
    (n : ℕ) (i : ι) (k : ℕ) : Ω → ℝ :=
  if k < 2 ^ n then (condExp (ℱ (gridTime T n k)) (P[|F]) (incr W T n k i)) else 0

lemma mesh_pos (hT : 0 < T) (n : ℕ) : 0 < mesh T n :=
  div_pos hT (pow_pos two_pos n)

lemma gridTime_mono (n : ℕ) : Monotone (gridTime T n) := fun a b h => by
  unfold gridTime
  gcongr

lemma gridTime_succ (n k : ℕ) : gridTime T n (k + 1) = gridTime T n k + mesh T n := by
  unfold gridTime
  push_cast
  ring

lemma gridTime_refine (n d k : ℕ) : gridTime T (n + d) (2 ^ d * k) = gridTime T n k := by
  unfold gridTime mesh
  rw [pow_add]
  push_cast
  field_simp

lemma mesh_refine (n d : ℕ) : mesh T n = 2 ^ d * mesh T (n + d) := by
  unfold mesh
  rw [pow_add]
  field_simp

lemma gridTime_end (n : ℕ) : gridTime T n (2 ^ n) = T := by
  unfold gridTime mesh
  push_cast
  field_simp

lemma le_gridTime_of_le (n : ℕ) {k : ℕ} (h : 2 ^ n ≤ k) : T ≤ gridTime T n k := by
  conv_lhs => rw [← gridTime_end (T := T) n]
  exact gridTime_mono n h

lemma measurable_eval (hW : IsBrownianFamily P ℱ W) (i : ι) (t : ℝ≥0) : Measurable (W i t) :=
  (hW.2.2.2.1 i t).mono (ℱ.le t) le_rfl

lemma measurable_incr (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (i : ι) : Measurable (incr W T n k i) :=
  (measurable_eval hW i _).sub (measurable_eval hW i _)

lemma measurable_incr_adapted (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (i : ι) :
    Measurable[ℱ (gridTime T n (k + 1))] (incr W T n k i) :=
  (hW.2.2.2.1 i _).sub ((hW.2.2.2.1 i _).mono (ℱ.mono (gridTime_mono n k.le_succ)) le_rfl)

/-- The increment over a grid interval is `N(0, mesh)`. -/
lemma hasLaw_incr (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (i : ι) :
    HasLaw (incr W T n k i) (gaussianReal 0 (mesh T n)) P := by
  have h := (hW.2.1 i).toIsPreBrownianReal.hasLaw_sub (gridTime T n (k + 1)) (gridTime T n k)
  have e : nndist (gridTime T n (k + 1)).1 (gridTime T n k).1 = mesh T n := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, gridTime_succ]
    simp
  rw [e] at h
  exact h

/-- The increments of finitely many components are independent. -/
lemma hasLaw_incr_pi (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (J : Finset ι) :
    HasLaw (fun ω (i : J) => incr W T n k i ω) (Measure.pi fun _ : J => gaussianReal 0 (mesh T n)) P := by
  have := hW.1
  have hind : iIndepFun (fun (i : J) ω => incr W T n k i ω) P := by
    have hm : Measurable fun p : ℝ≥0 → ℝ => p (gridTime T n (k + 1)) - p (gridTime T n k) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (hW.2.2.1.precomp (Subtype.val_injective (p := (· ∈ J)))).comp _ fun _ => hm
  refine ⟨(Measurable.of_eval fun i : J => measurable_incr hW n k i.1).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : J => (measurable_incr hW n k i.1).aemeasurable).1 hind]
  congr 1
  exact funext fun i => (hasLaw_incr hW n k i.1).map_eq

/-- The increments after `t_k` are independent of anything known at `t_k`. -/
lemma indepFun_incr (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (J : Finset ι) {β : Type} [MeasurableSpace β] {Y : Ω → β}
    (hY : Measurable[ℱ (gridTime T n k)] Y) : IndepFun Y (fun ω (i : J) => incr W T n k i ω) P := by
  rw [IndepFun_iff_Indep]
  have h := indep_of_indep_of_le_right (hW.2.2.2.2 (gridTime T n k)) hY.comap_le
  refine (indep_of_indep_of_le_left h ?_).symm
  have hm : Measurable fun (p : ι → ℝ≥0 → ℝ) (i : J) => p i.1 (mesh T n) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have e : (fun ω (i : J) => incr W T n k i ω) =
      (fun (p : ι → ℝ≥0 → ℝ) (i : J) => p i.1 (mesh T n)) ∘
        fun ω i u => W i (gridTime T n k + u) ω - W i (gridTime T n k) ω := by
    funext ω i
    simp only [Function.comp_apply, incr, gridTime_succ]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

lemma memLp_incr (hW : IsBrownianFamily P ℱ W) (n k : ℕ) (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (incr W T n k i) p P := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := mesh T n) p hp)
  rw [← (hasLaw_incr (T := T) hW n k i).map_eq] at h
  exact h.comp_of_map (measurable_incr hW n k i).aemeasurable

lemma memLp_cond {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (hF0 : P F ≠ 0) : MemLp f p (P[|F]) :=
  (hf.restrict F).smul_measure (ENNReal.inv_ne_top.2 hF0)

lemma integral_cond (g : Ω → ℝ) : ∫ ω, g ω ∂(P[|F]) = (P F).toReal⁻¹ * ∫ ω in F, g ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

lemma memLp_disc (hW : IsBrownianFamily P ℱ W) (hF0 : P F ≠ 0) (n k : ℕ) (i : ι) :
    MemLp (disc P ℱ W T F n i k) 2 (P[|F]) := by
  unfold disc
  split_ifs
  · exact (memLp_cond (memLp_incr hW n k i 2 ENNReal.ofNat_ne_top) hF0).condExp one_le_two
  · exact MemLp.zero

lemma measurable_disc (n k : ℕ) (i : ι) : Measurable[ℱ (gridTime T n k)] (disc P ℱ W T F n i k) := by
  unfold disc
  split_ifs
  · exact stronglyMeasurable_condExp.measurable
  · exact measurable_const

/-- After `T` the conditioning does not change the increments, so the formula `E'[ΔW_k | ℱ_{t_k}]` holds for every `k`.
-/
lemma disc_ae_eq (hW : IsBrownianFamily P ℱ W) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) (n k : ℕ) (i : ι) :
    disc P ℱ W T F n i k =ᵐ[P[|F]] (condExp (ℱ (gridTime T n k)) (P[|F]) (incr W T n k i)) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  unfold disc
  split_ifs with h
  · exact Filter.EventuallyEq.rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    ((memLp_cond (memLp_incr hW n k i 1 ENNReal.one_ne_top) hF0).integrable le_rfl)
    (fun _ _ _ => integrableOn_zero) (fun G hG _ => ?_) aestronglyMeasurable_zero
  have hGm : MeasurableSet G := ℱ.le _ G hG
  have hFk : MeasurableSet[ℱ (gridTime T n k)] F := ℱ.mono (le_gridTime_of_le n (not_lt.1 h)) F hF
  have hGF : MeasurableSet[ℱ (gridTime T n k)] (G ∩ F) := hG.inter hFk
  have hind : IndepFun ((G ∩ F).indicator fun _ => (1 : ℝ)) (incr W T n k i) P := by
    have h1 := indepFun_incr (T := T) hW n k {i} (Y := (G ∩ F).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hGF)
    exact h1.comp (φ := id) (ψ := fun x : ({i} : Finset ι) → ℝ => x ⟨i, Finset.mem_singleton_self i⟩)
      measurable_id (measurable_pi_apply _)
  have h2 := hind.integral_fun_mul_eq_mul_integral
    ((measurable_const.indicator (ℱ.le _ _ hGF)).aestronglyMeasurable)
    (measurable_incr hW n k i).aestronglyMeasurable
  have h3 : ∫ ω, incr W T n k i ω ∂P = 0 := by
    rw [(hasLaw_incr (T := T) hW n k i).integral_eq, integral_id_gaussianReal]
  rw [h3, mul_zero] at h2
  have e : (fun ω => (G ∩ F).indicator (fun _ => (1 : ℝ)) ω * incr W T n k i ω) =
      (G ∩ F).indicator (incr W T n k i) := by
    funext ω
    by_cases h : ω ∈ G ∩ F <;> simp [h]
  rw [e, integral_indicator (ℱ.le _ _ hGF)] at h2
  rw [← integral_indicator hGm, integral_cond, ← integral_indicator hGm, integral_cond,
    setIntegral_indicator hGm, setIntegral_indicator hGm, Set.inter_comm, h2]
  simp

/-- `E'[X ΔW_k] = E'[X a_k]` for `X` known at `t_k`. -/
lemma integral_mul_incr (hW : IsBrownianFamily P ℱ W) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) (n k : ℕ) (i : ι)
    {X : Ω → ℝ} (hX : Measurable[ℱ (gridTime T n k)] X) (hX2 : MemLp X 2 (P[|F])) :
    ∫ ω, X ω * incr W T n k i ω ∂(P[|F]) = ∫ ω, X ω * disc P ℱ W T F n i k ω ∂(P[|F]) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have hin : MemLp (incr W T n k i) 2 (P[|F]) := memLp_cond (memLp_incr hW n k i 2 ENNReal.ofNat_ne_top) hF0
  have h1 : Integrable (X * incr W T n k i) (P[|F]) := hX2.integrable_mul hin
  have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (gridTime T n k)) (μ := P[|F]) hX.stronglyMeasurable h1
    (hin.integrable one_le_two)
  have h3 : ∫ ω, X ω * incr W T n k i ω ∂(P[|F]) =
      ∫ ω, (condExp (ℱ (gridTime T n k)) (P[|F]) (X * incr W T n k i)) ω ∂(P[|F]) := by
    rw [integral_condExp (ℱ.le _)]
    rfl
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [h2, disc_ae_eq hW hF hF0 n k i] with ω h4 h5
  rw [h4, Pi.mul_apply, h5]

/-- The exponential functional of the discrete drift has expectation at most `1` under `P`. -/
lemma lintegral_exp_le (hW : IsBrownianFamily P ℱ W) (n : ℕ) (hT : 0 < T) (J : Finset ι) (c : ℕ → J → Ω → ℝ)
    (hc : ∀ k i, Measurable[ℱ (gridTime T n k)] (c k i)) (K : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range K, ∑ i : J,
      (c k i ω * incr W T n k i ω - (mesh T n : ℝ) * c k i ω ^ 2 / 2))) ∂P ≤ 1 := by
  have := hW.1
  have hv : mesh T n ≠ 0 := (mesh_pos hT n).ne'
  induction K with
  | zero => simp
  | succ K ih =>
    set G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range K, ∑ i : J,
      (c k i ω * incr W T n k i ω - (mesh T n : ℝ) * c k i ω ^ 2 / 2))) with hG
    have hGm : Measurable[ℱ (gridTime T n K)] G := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      refine Finset.measurable_sum _ fun k hk => Finset.measurable_sum _ fun i _ => ?_
      have hk' := Finset.mem_range.1 hk
      have h1 : Measurable[ℱ (gridTime T n K)] (c k i) :=
        (hc k i).mono (ℱ.mono (gridTime_mono n hk'.le)) le_rfl
      have h2 : Measurable[ℱ (gridTime T n K)] (incr W T n k i) :=
        (measurable_incr_adapted hW n k i).mono (ℱ.mono (gridTime_mono n hk')) le_rfl
      exact (h1.mul h2).sub ((measurable_const.mul (h1.pow_const 2)).div_const 2)
    set Y : Ω → ℝ≥0∞ × (J → ℝ) := fun ω => (G ω, fun i => c K i ω) with hY
    have hcK : Measurable[ℱ (gridTime T n K)] fun ω (i : J) => c K i ω := by
      let : MeasurableSpace Ω := ℱ (gridTime T n K)
      exact Measurable.of_eval fun i => hc K i
    have hYm : Measurable[ℱ (gridTime T n K)] Y := hGm.prodMk hcK
    set x : Ω → J → ℝ := fun ω i => incr W T n K i ω with hx
    have hxm : Measurable x := Measurable.of_eval fun i => measurable_incr hW n K i.1
    have hYm' : Measurable Y := hYm.mono (ℱ.le _) le_rfl
    have hind : IndepFun Y x P := indepFun_incr hW n K J hYm
    set H : (ℝ≥0∞ × (J → ℝ)) × (J → ℝ) → ℝ≥0∞ := fun q =>
      q.1.1 * ∏ i : J, ENNReal.ofReal (Real.exp (q.1.2 i * q.2 i - (mesh T n : ℝ) * q.1.2 i ^ 2 / 2)) with hH
    have hHm : Measurable H := by
      refine (measurable_fst.comp measurable_fst).mul (Finset.measurable_prod _ fun i _ => ?_)
      have h1 : Measurable fun q : (ℝ≥0∞ × (J → ℝ)) × (J → ℝ) => q.1.2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      have h2 : Measurable fun q : (ℝ≥0∞ × (J → ℝ)) × (J → ℝ) => q.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((h1.mul h2).sub ((measurable_const.mul (h1.pow_const 2)).div_const 2)))
    have hone : ∀ a : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (a * y - (mesh T n : ℝ) * a ^ 2 / 2))
        ∂(gaussianReal 0 (mesh T n)) = 1 := by
      intro a
      have hint : Integrable (fun y => Real.exp (a * y - (mesh T n : ℝ) * a ^ 2 / 2)) (gaussianReal 0 (mesh T n)) := by
        simp_rw [Real.exp_sub]
        exact (integrable_exp_mul_gaussianReal a).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := mesh T n)) a
      simp only [mgf, id_eq, zero_mul, zero_add] at hm
      simp_rw [Real.exp_sub]
      rw [integral_div, hm, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]
    have hstep : ∀ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (K + 1), ∑ i : J,
        (c k i ω * incr W T n k i ω - (mesh T n : ℝ) * c k i ω ^ 2 / 2))) = H (Y ω, x ω) := by
      intro ω
      rw [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine congrArg (G ω * ·) ?_
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    have hmap : P.map (fun ω => (Y ω, x ω)) = (P.map Y).prod (Measure.pi fun _ : J => gaussianReal 0 (mesh T n)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hYm'.aemeasurable hxm.aemeasurable).1 hind,
        (hasLaw_incr_pi hW n K J).map_eq]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (K + 1), ∑ i : J,
          (c k i ω * incr W T n k i ω - (mesh T n : ℝ) * c k i ω ^ 2 / 2))) ∂P
        = ∫⁻ q, H q ∂(P.map fun ω => (Y ω, x ω)) := by
          rw [lintegral_map hHm (hYm'.prodMk hxm)]
          exact lintegral_congr hstep
      _ = ∫⁻ y, ∫⁻ z, H (y, z) ∂(Measure.pi fun _ : J => gaussianReal 0 (mesh T n)) ∂(P.map Y) := by
          rw [hmap, lintegral_prod _ hHm.aemeasurable]
      _ = ∫⁻ y, y.1 ∂(P.map Y) := by
          refine lintegral_congr fun y => ?_
          have hint : ∀ i : J, Integrable (fun z => Real.exp (y.2 i * z - (mesh T n : ℝ) * y.2 i ^ 2 / 2))
              (gaussianReal 0 (mesh T n)) := by
            intro i
            simp_rw [Real.exp_sub]
            exact (integrable_exp_mul_gaussianReal _).div_const _
          have h1 : ∀ i : J, ∫ z, Real.exp (y.2 i * z - (mesh T n : ℝ) * y.2 i ^ 2 / 2)
              ∂(gaussianReal 0 (mesh T n)) = 1 := by
            intro i
            have h2 := hone (y.2 i)
            rw [← ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ fun _ => (Real.exp_pos _).le),
              ENNReal.ofReal_eq_one] at h2
            exact h2
          have h3 : ∫⁻ z : J → ℝ, ∏ i : J, ENNReal.ofReal (Real.exp (y.2 i * z i - (mesh T n : ℝ) * y.2 i ^ 2 / 2))
              ∂(Measure.pi fun _ : J => gaussianReal 0 (mesh T n)) = 1 := by
            have h4 := Integrable.fintype_prod (μ := fun _ : J => gaussianReal 0 (mesh T n)) hint
            simp_rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
            rw [← ofReal_integral_eq_lintegral_ofReal h4
              (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
              integral_fintype_prod_eq_prod (μ := fun _ : J => gaussianReal 0 (mesh T n))
                (fun (i : J) (z : ℝ) => Real.exp (y.2 i * z - (mesh T n : ℝ) * y.2 i ^ 2 / 2))]
            simp [h1]
          simp only [hH]
          rw [lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => by fun_prop), h3, mul_one]
      _ = ∫⁻ ω, G ω ∂P := by
          rw [lintegral_map measurable_fst hYm']
      _ ≤ 1 := ih

/-- The discrete energy: `∑_{k<K} ∑_{i ∈ J} E'[a_{n,k}²] ≤ 2 (T/2ⁿ) log (1/P F)`. -/
lemma sum_integral_disc_sq_le (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (n K : ℕ) (J : Finset ι) :
    ∑ k ∈ Finset.range K, ∑ i ∈ J, ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F]) ≤
      (mesh T n : ℝ) * (2 * Real.log (P F).toReal⁻¹) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  set δ : ℝ := (mesh T n : ℝ) with hδ
  have hδ0 : 0 < δ := NNReal.coe_pos.2 (mesh_pos hT n)
  set p : ℝ := (P F).toReal with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hF0 (measure_ne_top _ _)
  set c : ℕ → J → Ω → ℝ := fun k i ω => disc P ℱ W T F n i k ω / δ with hc
  have hcm : ∀ k i, Measurable[ℱ (gridTime T n k)] (c k i) := fun k i => (measurable_disc n k i.1).div_const _
  have hc2 : ∀ k i, MemLp (c k i) 2 (P[|F]) := fun k i => by
    simp only [hc, div_eq_inv_mul]
    exact (memLp_disc hW hF0 n k i.1).const_mul _
  set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range K, ∑ i : J,
    (c k i ω * incr W T n k i ω - δ * c k i ω ^ 2 / 2) with hS
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable (c k i) := (hcm k i).mono (ℱ.le _) le_rfl
    exact (h1.mul (measurable_incr hW n k i.1)).sub ((measurable_const.mul (h1.pow_const 2)).div_const 2)
  have hZ := lintegral_exp_le hW n hT J c hcm K
  have hZm : Measurable fun ω => Real.exp (S ω) := Real.measurable_exp.comp hSm
  have hZi : Integrable (fun ω => Real.exp (S ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hZm.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top ENNReal.one_ne_top hZ)
  have hZ1 : ∫ ω, Real.exp (S ω) ∂P ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hZm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hZF : ∫ ω, Real.exp (S ω) ∂(P[|F]) ≤ p⁻¹ := by
    rw [integral_cond, ← hp]
    refine (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hZi
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).trans hZ1) (inv_nonneg.2 hp0.le)).trans_eq (mul_one _)
  have hZi' : Integrable (fun ω => Real.exp (S ω)) (P[|F]) :=
    memLp_one_iff_integrable.1 (memLp_cond (memLp_one_iff_integrable.2 hZi) hF0)
  have hci : ∀ k (i : J), Integrable (fun ω => c k i ω * incr W T n k i ω) (P[|F]) := fun k i =>
    (hc2 k i).integrable_mul (memLp_cond (memLp_incr hW n k i.1 2 ENNReal.ofNat_ne_top) hF0)
  have hcs : ∀ k (i : J), Integrable (fun ω => δ * c k i ω ^ 2 / 2) (P[|F]) := fun k i =>
    ((hc2 k i).integrable_sq.const_mul δ).div_const 2
  have ht : ∀ k (i : J), Integrable (fun ω => c k i ω * incr W T n k i ω - δ * c k i ω ^ 2 / 2) (P[|F]) :=
    fun k i => (hci k i).sub (hcs k i)
  have hSi : Integrable S (P[|F]) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => ht k i
  have hSle : ∫ ω, S ω ∂(P[|F]) ≤ Real.log p⁻¹ := by
    have h1 : ∀ ω, S ω ≤ p * Real.exp (S ω) - 1 - Real.log p := by
      intro ω
      have h2 := Real.log_le_sub_one_of_pos (mul_pos hp0 (Real.exp_pos (S ω)))
      rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
      linarith
    have h3 : Integrable (fun ω => p * Real.exp (S ω) - 1) (P[|F]) :=
      (hZi'.const_mul p).sub (integrable_const _)
    have h4 := integral_mono (g := fun ω => p * Real.exp (S ω) - 1 - Real.log p) hSi
      (h3.sub (integrable_const _)) h1
    rw [integral_sub h3 (integrable_const _), integral_sub (hZi'.const_mul p) (integrable_const _),
      integral_const_mul] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    have h5 : p * ∫ ω, Real.exp (S ω) ∂(P[|F]) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hZF hp0.le).trans_eq (mul_inv_cancel₀ hp0.ne')
    rw [Real.log_inv]
    linarith
  have hterm : ∀ k (i : J), ∫ ω, (c k i ω * incr W T n k i ω - δ * c k i ω ^ 2 / 2) ∂(P[|F]) =
      (∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F])) / (2 * δ) := by
    intro k i
    rw [integral_sub (hci k i) (hcs k i), integral_mul_incr hW hF hF0 n k i.1 (hcm k i) (hc2 k i)]
    have e1 : (fun ω => c k i ω * disc P ℱ W T F n i k ω) = fun ω => disc P ℱ W T F n i k ω ^ 2 / δ := by
      funext ω
      simp only [hc]
      ring
    have e2 : (fun ω => δ * c k i ω ^ 2 / 2) = fun ω => disc P ℱ W T F n i k ω ^ 2 / (2 * δ) := by
      funext ω
      simp only [hc]
      field_simp
    rw [e1, e2, integral_div, integral_div]
    field_simp
    ring
  have hsum : ∫ ω, S ω ∂(P[|F]) =
      (∑ k ∈ Finset.range K, ∑ i ∈ J, ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F])) / (2 * δ) := by
    simp only [hS]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => ht k i, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ => ht k i, Finset.sum_div,
      ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun i _ => hterm k i
  rw [hsum, div_le_iff₀ (mul_pos two_pos hδ0)] at hSle
  linarith

end QD.M8LawClaim
