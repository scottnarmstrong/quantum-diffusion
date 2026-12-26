module

public import QD.Proofs.M8LawClaim.Grid
public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# The limit of the dyadic drifts

The step functions `a_{n,k} / δ_n` form a martingale on `(Ω × (0, T], P' ⊗ ds)`, bounded in `L²` by the discrete energy;
their `L²` limit, chosen progressive, is the drift.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace QD.M8LawClaim

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {F : Set Ω}

/-- The drift of the `n`-th grid as a step function of time. -/
noncomputable def stepf (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (F : Set Ω)
    (n : ℕ) (i : ι) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (Set.Ioc (gridTime T n k : ℝ) (gridTime T n (k + 1))).indicator
    (fun _ => disc P ℱ W T F n i k ω / (mesh T n : ℝ)) s

lemma coe_gridTime (n k : ℕ) : (gridTime T n k : ℝ) = k * (mesh T n : ℝ) := by
  simp [gridTime]

lemma disc_eq_zero {n k : ℕ} (h : 2 ^ n ≤ k) (i : ι) (ω : Ω) : disc P ℱ W T F n i k ω = 0 := by
  simp [disc, not_lt.2 h]

lemma stepf_apply (n m : ℕ) (i : ι) {s : ℝ} (hs : s ∈ Set.Ioc (gridTime T n m : ℝ) (gridTime T n (m + 1))) (ω : Ω) :
    stepf P ℱ W T F n i s ω = disc P ℱ W T F n i m ω / (mesh T n : ℝ) := by
  have h0 : ∀ k, k ≠ m → (Set.Ioc (gridTime T n k : ℝ) (gridTime T n (k + 1))).indicator
      (fun _ => disc P ℱ W T F n i k ω / (mesh T n : ℝ)) s = 0 := by
    intro k hk
    refine Set.indicator_of_notMem (fun h => ?_) _
    rcases Nat.lt_or_ge k m with h' | h'
    · have h1 : (gridTime T n (k + 1) : ℝ) ≤ gridTime T n m := by exact_mod_cast gridTime_mono n h'
      exact absurd (h.2.trans h1) (not_le.2 hs.1)
    · have h1 : (gridTime T n (m + 1) : ℝ) ≤ gridTime T n k := by
        exact_mod_cast gridTime_mono n (Nat.lt_of_le_of_ne h' hk.symm)
      exact absurd (hs.2.trans h1) (not_le.2 h.1)
  unfold stepf
  rcases Nat.lt_or_ge m (2 ^ n) with hm | hm
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 hm) fun k _ hk => h0 k hk,
      Set.indicator_of_mem hs]
  · rw [disc_eq_zero hm, zero_div]
    refine Finset.sum_eq_zero fun k hk => h0 k ?_
    exact ((Finset.mem_range.1 hk).trans_le hm).ne

lemma stepf_eq_zero (n : ℕ) (i : ι) {s : ℝ} (hs : s ∉ Set.Ioc (0 : ℝ) T) (ω : Ω) :
    stepf P ℱ W T F n i s ω = 0 := by
  refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun h => hs ?_) _
  refine ⟨(gridTime T n k).coe_nonneg.trans_lt h.1, h.2.trans ?_⟩
  have h1 := gridTime_mono (T := T) n (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
  rw [gridTime_end] at h1
  exact_mod_cast h1

/-- The integral of a function which is constant on the intervals of a uniform grid. -/
lemma setIntegral_grid {g : ℝ → ℝ} {v : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ m : ℕ, ∀ s ∈ Set.Ioc (m * δ) ((m + 1 : ℕ) * δ), g s = v m) {a b : ℕ} (hab : a ≤ b) :
    IntegrableOn g (Set.Ioc (a * δ) (b * δ)) ∧
      ∫ s in Set.Ioc (a * δ) (b * δ), g s = ∑ m ∈ Finset.Ico a b, δ * v m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : (a : ℝ) * δ ≤ b * δ := by gcongr
    have h2 : (b : ℝ) * δ ≤ (b + 1 : ℕ) * δ := by
      gcongr
      exact b.le_succ
    have hc : Set.EqOn g (fun _ => v b) (Set.Ioc (b * δ) ((b + 1 : ℕ) * δ)) := fun s hs => hg b s hs
    have hi : IntegrableOn g (Set.Ioc (b * δ) ((b + 1 : ℕ) * δ)) :=
      (integrableOn_const (measure_Ioc_lt_top.ne)).congr_fun hc.symm measurableSet_Ioc
    have hd : Disjoint (Set.Ioc ((a : ℝ) * δ) (b * δ)) (Set.Ioc (b * δ) ((b + 1 : ℕ) * δ)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2]
    refine ⟨ih.1.union hi, ?_⟩
    rw [setIntegral_union hd measurableSet_Ioc ih.1 hi, ih.2, Finset.sum_Ico_succ_top hab,
      setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, Real.volume_real_Ioc_of_le h2, smul_eq_mul]
    push_cast
    ring

lemma sum_range_mul_split (f : ℕ → ℝ) (a b : ℕ) :
    ∑ m ∈ Finset.range (b * a), f m = ∑ k ∈ Finset.range a, ∑ j ∈ Finset.range b, f (b * k + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma setIntegral_horizon {g : ℝ → ℝ} {v : ℕ → ℝ} (n : ℕ)
    (hg : ∀ m : ℕ, ∀ s ∈ Set.Ioc (gridTime T n m : ℝ) (gridTime T n (m + 1)), g s = v m) :
    ∫ s in Set.Ioc (0 : ℝ) T, g s = ∑ m ∈ Finset.range (2 ^ n), (mesh T n : ℝ) * v m := by
  have hg' : ∀ m : ℕ, ∀ s ∈ Set.Ioc ((m : ℝ) * (mesh T n : ℝ)) ((m + 1 : ℕ) * (mesh T n : ℝ)), g s = v m := by
    intro m s hs
    refine hg m s ?_
    rwa [coe_gridTime, coe_gridTime]
  have h := (setIntegral_grid (mesh T n).coe_nonneg hg' (Nat.zero_le (2 ^ n))).2
  rw [Finset.range_eq_Ico]
  have e : ((2 ^ n : ℕ) : ℝ) * (mesh T n : ℝ) = T := by
    rw [← coe_gridTime, gridTime_end]
  convert h using 3
  rw [Nat.cast_zero, zero_mul, e]

lemma setIntegral_stepf_sq (hT : 0 < T) (n : ℕ) (i : ι) (ω : Ω) :
    ∫ s in Set.Ioc (0 : ℝ) T, stepf P ℱ W T F n i s ω ^ 2 =
      ∑ k ∈ Finset.range (2 ^ n), disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) := by
  have hδ : (0 : ℝ) < mesh T n := mesh_pos hT n
  rw [setIntegral_horizon n (v := fun m => (disc P ℱ W T F n i m ω / (mesh T n : ℝ)) ^ 2)
    fun m s hs => by rw [stepf_apply n m i hs]]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- The pathwise expansion of the squared distance of two dyadic drifts. -/
lemma setIntegral_stepf_sub_sq (hT : 0 < T) (n d : ℕ) (i : ι) (ω : Ω) :
    ∫ s in Set.Ioc (0 : ℝ) T, (stepf P ℱ W T F (n + d) i s ω - stepf P ℱ W T F n i s ω) ^ 2 =
      (∑ m ∈ Finset.range (2 ^ (n + d)), disc P ℱ W T F (n + d) i m ω ^ 2 / (mesh T (n + d) : ℝ)) +
        ∑ k ∈ Finset.range (2 ^ n), (disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) -
          2 / (mesh T n : ℝ) * (disc P ℱ W T F n i k ω *
            ∑ j ∈ Finset.range (2 ^ d), disc P ℱ W T F (n + d) i (2 ^ d * k + j) ω)) := by
  have hδ' : (0 : ℝ) < mesh T (n + d) := mesh_pos hT (n + d)
  have hδ : (mesh T n : ℝ) = 2 ^ d * (mesh T (n + d) : ℝ) := by
    rw [mesh_refine (T := T) n d]
    push_cast
    ring
  have hv : ∀ m : ℕ, ∀ s ∈ Set.Ioc (gridTime T (n + d) m : ℝ) (gridTime T (n + d) (m + 1)),
      (stepf P ℱ W T F (n + d) i s ω - stepf P ℱ W T F n i s ω) ^ 2 =
        (disc P ℱ W T F (n + d) i m ω / (mesh T (n + d) : ℝ) -
          disc P ℱ W T F n i (m / 2 ^ d) ω / (mesh T n : ℝ)) ^ 2 := by
    intro m s hs
    have h1 : gridTime T n (m / 2 ^ d) ≤ gridTime T (n + d) m := by
      rw [← gridTime_refine (T := T) n d]
      exact gridTime_mono _ (Nat.mul_div_le m (2 ^ d))
    have h2 : gridTime T (n + d) (m + 1) ≤ gridTime T n (m / 2 ^ d + 1) := by
      rw [← gridTime_refine (T := T) n d]
      exact gridTime_mono _ (Nat.lt_mul_div_succ m (pow_pos two_pos d))
    have hs' : s ∈ Set.Ioc (gridTime T n (m / 2 ^ d) : ℝ) (gridTime T n (m / 2 ^ d + 1)) :=
      ⟨(NNReal.coe_le_coe.2 h1).trans_lt hs.1, hs.2.trans (NNReal.coe_le_coe.2 h2)⟩
    rw [stepf_apply (n + d) m i hs, stepf_apply n _ i hs']
  rw [setIntegral_horizon (n + d) (v := fun m => (disc P ℱ W T F (n + d) i m ω / (mesh T (n + d) : ℝ) -
      disc P ℱ W T F n i (m / 2 ^ d) ω / (mesh T n : ℝ)) ^ 2) hv]
  have e : 2 ^ (n + d) = 2 ^ d * 2 ^ n := by rw [pow_add, mul_comm]
  rw [e, sum_range_mul_split, sum_range_mul_split (fun m => disc P ℱ W T F (n + d) i m ω ^ 2 / _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdiv : ∀ j ∈ Finset.range (2 ^ d), (2 ^ d * k + j) / 2 ^ d = k := fun j hj => by
    rw [Nat.mul_add_div (pow_pos two_pos d), Nat.div_eq_of_lt (Finset.mem_range.1 hj), add_zero]
  have h3 : ∀ j ∈ Finset.range (2 ^ d), (mesh T (n + d) : ℝ) *
      (disc P ℱ W T F (n + d) i (2 ^ d * k + j) ω / (mesh T (n + d) : ℝ) -
        disc P ℱ W T F n i ((2 ^ d * k + j) / 2 ^ d) ω / (mesh T n : ℝ)) ^ 2 =
      disc P ℱ W T F (n + d) i (2 ^ d * k + j) ω ^ 2 / (mesh T (n + d) : ℝ) +
        ((mesh T (n + d) : ℝ) * disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) ^ 2 -
          2 / (mesh T n : ℝ) * (disc P ℱ W T F n i k ω * disc P ℱ W T F (n + d) i (2 ^ d * k + j) ω)) := by
    intro j hj
    rw [hdiv j hj]
    have hδ0 : (mesh T n : ℝ) ≠ 0 := by
      rw [hδ]
      positivity
    have hδ0' : (mesh T (n + d) : ℝ) ≠ 0 := hδ'.ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [hδ]
  push_cast
  field_simp

/-- The martingale property of the discrete drift under refinement. -/
lemma disc_refine (hW : IsBrownianFamily P ℱ W) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) (n d k : ℕ) (i : ι) :
    (condExp (ℱ (gridTime T n k)) (P[|F]) (∑ j ∈ Finset.range (2 ^ d), disc P ℱ W T F (n + d) i (2 ^ d * k + j)))
      =ᵐ[P[|F]] disc P ℱ W T F n i k := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have hint : ∀ (m l : ℕ), Integrable (incr W T m l i) (P[|F]) := fun m l =>
    (memLp_cond (memLp_incr hW m l i 1 ENNReal.one_ne_top) hF0).integrable le_rfl
  have hstep : ∀ j ∈ Finset.range (2 ^ d),
      (condExp (ℱ (gridTime T n k)) (P[|F]) (disc P ℱ W T F (n + d) i (2 ^ d * k + j)))
        =ᵐ[P[|F]] (condExp (ℱ (gridTime T n k)) (P[|F]) (incr W T (n + d) (2 ^ d * k + j) i)) := by
    intro j _
    have hle : ℱ (gridTime T n k) ≤ ℱ (gridTime T (n + d) (2 ^ d * k + j)) := by
      rw [← gridTime_refine (T := T) n d]
      exact ℱ.mono (gridTime_mono _ (Nat.le_add_right _ _))
    exact (condExp_congr_ae (disc_ae_eq hW hF hF0 _ _ _)).trans (condExp_condExp_of_le hle (ℱ.le _))
  have hsum : ∑ j ∈ Finset.range (2 ^ d), incr W T (n + d) (2 ^ d * k + j) i = incr W T n k i := by
    funext ω
    rw [Finset.sum_apply]
    have h := Finset.sum_range_sub (fun j => W i (gridTime T (n + d) (2 ^ d * k + j)) ω) (2 ^ d)
    simp only [add_zero] at h
    rw [show 2 ^ d * k + 2 ^ d = 2 ^ d * (k + 1) by ring, gridTime_refine, gridTime_refine] at h
    exact h
  have h1 := condExp_finsetSum (s := Finset.range (2 ^ d)) (μ := P[|F])
    (f := fun j => disc P ℱ W T F (n + d) i (2 ^ d * k + j))
    (fun j _ => (memLp_disc hW hF0 _ _ _).integrable one_le_two) (ℱ (gridTime T n k))
  have h2 := condExp_finsetSum (s := Finset.range (2 ^ d)) (μ := P[|F])
    (f := fun j => incr W T (n + d) (2 ^ d * k + j) i) (fun j _ => hint _ _) (ℱ (gridTime T n k))
  rw [hsum] at h2
  refine h1.trans (EventuallyEq.trans ?_ (h2.symm.trans (disc_ae_eq hW hF hF0 n k i).symm))
  have h3 : ∀ᵐ ω ∂(P[|F]), ∀ j ∈ Finset.range (2 ^ d),
      (condExp (ℱ (gridTime T n k)) (P[|F]) (disc P ℱ W T F (n + d) i (2 ^ d * k + j))) ω =
        (condExp (ℱ (gridTime T n k)) (P[|F]) (incr W T (n + d) (2 ^ d * k + j) i)) ω :=
    (ae_ball_iff (Finset.range (2 ^ d)).countable_toSet).2 hstep
  filter_upwards [h3] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

/-- The product of the conditioned law and the time measure of `(0, T]`. -/
noncomputable def timeProd (P : Measure Ω) (T : ℝ≥0) (F : Set Ω) : Measure (Ω × ℝ) :=
  (P[|F]).prod (volume.restrict (Set.Ioc (0 : ℝ) T))

lemma measurable_stepf (n : ℕ) (i : ι) : Measurable fun p : Ω × ℝ => stepf P ℱ W T F n i p.2 p.1 := by
  refine Finset.measurable_sum _ fun k _ => ?_
  have h1 : Measurable (disc P ℱ W T F n i k) := (measurable_disc n k i).mono (ℱ.le _) le_rfl
  exact Measurable.ite (measurable_snd measurableSet_Ioc) ((h1.comp measurable_fst).div_const _) measurable_const

lemma memLp_stepf (hW : IsBrownianFamily P ℱ W) (hF0 : P F ≠ 0) (n : ℕ) (i : ι) :
    MemLp (fun p : Ω × ℝ => stepf P ℱ W T F n i p.2 p.1) 2 (timeProd P T F) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  refine memLp_finsetSum _ fun k _ => ?_
  have h1 : MemLp (fun p : Ω × ℝ => disc P ℱ W T F n i k p.1 / (mesh T n : ℝ)) 2 (timeProd P T F) := by
    simp only [div_eq_inv_mul]
    exact ((memLp_disc hW hF0 n k i).const_mul _).comp_fst _
  exact h1.indicator (measurable_snd (measurableSet_Ioc (a := (gridTime T n k : ℝ)) (b := gridTime T n (k + 1))))

/-- The discrete energy of the `n`-th grid. -/
noncomputable def energy (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (F : Set Ω)
    (n : ℕ) (i : ι) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F])) / (mesh T n : ℝ)

lemma integrable_disc_sq (hW : IsBrownianFamily P ℱ W) (hF0 : P F ≠ 0) (n k : ℕ) (i : ι) :
    Integrable (fun ω => disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ)) (P[|F]) :=
  ((memLp_disc hW hF0 n k i).integrable_sq).div_const _

lemma integral_sum_disc_sq (hW : IsBrownianFamily P ℱ W) (hF0 : P F ≠ 0) (n : ℕ) (i : ι) :
    ∫ ω, ∑ k ∈ Finset.range (2 ^ n), disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) ∂(P[|F]) =
      energy P ℱ W T F n i := by
  rw [integral_finsetSum _ fun k _ => integrable_disc_sq hW hF0 n k i]
  exact Finset.sum_congr rfl fun k _ => integral_div _ _

lemma integral_stepf_sq (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF0 : P F ≠ 0) (n : ℕ) (i : ι) :
    ∫ p, stepf P ℱ W T F n i p.2 p.1 ^ 2 ∂(timeProd P T F) = energy P ℱ W T F n i := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have h := (memLp_stepf (T := T) hW hF0 n i).integrable_sq
  unfold timeProd at h ⊢
  rw [integral_prod _ h, ← integral_sum_disc_sq hW hF0 n i]
  exact integral_congr_ae (ae_of_all _ fun ω => setIntegral_stepf_sq hT n i ω)

lemma integral_stepf_sub_sq (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (n d : ℕ) (i : ι) :
    ∫ p, (stepf P ℱ W T F (n + d) i p.2 p.1 - stepf P ℱ W T F n i p.2 p.1) ^ 2 ∂(timeProd P T F) =
      energy P ℱ W T F (n + d) i - energy P ℱ W T F n i := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have h := ((memLp_stepf (T := T) hW hF0 (n + d) i).sub (memLp_stepf (T := T) hW hF0 n i)).integrable_sq
  simp only [Pi.sub_apply] at h
  unfold timeProd at h ⊢
  rw [integral_prod _ h]
  simp only [setIntegral_stepf_sub_sq hT n d i]
  set S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range (2 ^ d), disc P ℱ W T F (n + d) i (2 ^ d * k + j) ω with hS
  have hS2 : ∀ k, MemLp (S k) 2 (P[|F]) := fun k => memLp_finsetSum _ fun j _ => memLp_disc hW hF0 _ _ _
  have hprod : ∀ k, Integrable (fun ω => disc P ℱ W T F n i k ω * S k ω) (P[|F]) := fun k =>
    (memLp_disc hW hF0 n k i).integrable_mul (hS2 k)
  have hkey : ∀ k, ∫ ω, disc P ℱ W T F n i k ω * S k ω ∂(P[|F]) = ∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F]) := by
    intro k
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (gridTime T n k)) (μ := P[|F])
      (f := disc P ℱ W T F n i k) (g := S k) (measurable_disc n k i).stronglyMeasurable (hprod k)
      ((hS2 k).integrable one_le_two)
    have h2 := disc_refine hW hF hF0 n d k i
    have e : (∑ j ∈ Finset.range (2 ^ d), disc P ℱ W T F (n + d) i (2 ^ d * k + j)) = S k := by
      funext ω
      simp only [hS, Finset.sum_apply]
    rw [e] at h2
    have h3 : ∫ ω, disc P ℱ W T F n i k ω * S k ω ∂(P[|F]) =
        ∫ ω, (condExp (ℱ (gridTime T n k)) (P[|F]) (disc P ℱ W T F n i k * S k)) ω ∂(P[|F]) := by
      rw [integral_condExp (ℱ.le _)]
      rfl
    rw [h3]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with ω h4 h5
    rw [h4, Pi.mul_apply, h5, sq]
  have hA : Integrable (fun ω => ∑ m ∈ Finset.range (2 ^ (n + d)),
      disc P ℱ W T F (n + d) i m ω ^ 2 / (mesh T (n + d) : ℝ)) (P[|F]) :=
    integrable_finsetSum _ fun m _ => integrable_disc_sq hW hF0 _ _ _
  have hB : ∀ k, Integrable (fun ω => disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) -
      2 / (mesh T n : ℝ) * (disc P ℱ W T F n i k ω * S k ω)) (P[|F]) := fun k =>
    (integrable_disc_sq hW hF0 n k i).sub ((hprod k).const_mul _)
  have hC : ∀ k, ∫ ω, (disc P ℱ W T F n i k ω ^ 2 / (mesh T n : ℝ) -
      2 / (mesh T n : ℝ) * (disc P ℱ W T F n i k ω * S k ω)) ∂(P[|F]) =
      -((∫ ω, disc P ℱ W T F n i k ω ^ 2 ∂(P[|F])) / (mesh T n : ℝ)) := by
    intro k
    rw [integral_sub (integrable_disc_sq hW hF0 n k i) ((hprod k).const_mul _), integral_div, integral_const_mul,
      hkey k]
    ring
  rw [integral_add hA (integrable_finsetSum _ fun k _ => hB k), integral_sum_disc_sq hW hF0,
    integral_finsetSum _ fun k _ => hB k, Finset.sum_congr rfl fun k _ => hC k, Finset.sum_neg_distrib,
    ← sub_eq_add_neg]
  rfl

lemma sum_energy_le (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (n : ℕ) (J : Finset ι) :
    ∑ i ∈ J, energy P ℱ W T F n i ≤ 2 * Real.log (P F).toReal⁻¹ := by
  have hδ : (0 : ℝ) < mesh T n := mesh_pos hT n
  have h := sum_integral_disc_sq_le hW hT hF hF0 n (2 ^ n) J
  rw [Finset.sum_comm, ← div_le_iff₀' hδ] at h
  simp only [energy, ← Finset.sum_div]
  exact h

/-- The norm in `L²` of the class of a real function. -/
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with a ha
  rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The `L²` limit of the dyadic drifts of one component, as a limit superior along a subsequence. -/
lemma exists_limit (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0)
    (i : ι) : ∃ ns : ℕ → ℕ, ∃ B : ℝ → Ω → ℝ,
      (∀ s ω, B s ω = limsup (fun j => stepf P ℱ W T F (ns j) i s ω) atTop) ∧
      MemLp (fun p : Ω × ℝ => B p.2 p.1) 2 (timeProd P T F) ∧
      Tendsto (fun n => ∫ p, (stepf P ℱ W T F n i p.2 p.1 - B p.2 p.1) ^ 2 ∂(timeProd P T F)) atTop (𝓝 0) ∧
      Tendsto (fun n => energy P ℱ W T F n i) atTop (𝓝 (∫ p, B p.2 p.1 ^ 2 ∂(timeProd P T F))) := by
  have := hW.1
  have := cond_isProbabilityMeasure (μ := P) hF0
  have : IsFiniteMeasure (timeProd P T F) := by
    unfold timeProd
    infer_instance
  set u : ℕ → Lp ℝ 2 (timeProd P T F) := fun n => (memLp_stepf (T := T) hW hF0 n i).toLp _ with hu
  have hdist : ∀ n d, dist (u (n + d)) (u n) ^ 2 = energy P ℱ W T F (n + d) i - energy P ℱ W T F n i := by
    intro n d
    rw [dist_eq_norm, hu]
    simp only [← MemLp.toLp_sub]
    rw [norm_toLp_sq]
    exact integral_stepf_sub_sq hW hT hF hF0 n d i
  have hmono : Monotone fun n => energy P ℱ W T F n i := by
    intro n m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact sub_nonneg.1 (hdist n d ▸ sq_nonneg _)
  have hbdd : BddAbove (Set.range fun n => energy P ℱ W T F n i) := by
    refine ⟨2 * Real.log (P F).toReal⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using sum_energy_le hW hT hF hF0 n {i}
  have hconv := tendsto_atTop_ciSup hmono hbdd
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hconv (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hdist]
    have h1 := (abs_lt.1 (hN N le_rfl)).1
    have h2 := le_ciSup hbdd (N + d)
    linarith
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  set B : ℝ → Ω → ℝ := fun s ω => limsup (fun j => stepf P ℱ W T F (ns j) i s ω) atTop with hB
  have hae : (fun p : Ω × ℝ => B p.2 p.1) =ᵐ[timeProd P T F] g := by
    have h1 : ∀ᵐ p ∂(timeProd P T F), ∀ n, u n p = stepf P ℱ W T F n i p.2 p.1 :=
      ae_all_iff.2 fun n => (memLp_stepf (T := T) hW hF0 n i).coeFn_toLp
    filter_upwards [hns, h1] with p hp hp1
    simp only [hp1] at hp
    exact hp.limsup_eq
  have hBm : MemLp (fun p : Ω × ℝ => B p.2 p.1) 2 (timeProd P T F) := (memLp_congr_ae hae).2 (Lp.memLp g)
  have hg' : hBm.toLp _ = g := Lp.ext (hBm.coeFn_toLp.trans hae)
  refine ⟨ns, B, fun _ _ => rfl, hBm, ?_, ?_⟩
  · have h1 := (tendsto_iff_dist_tendsto_zero.1 hg).pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun n => ?_
    rw [← hg', dist_eq_norm, hu]
    simp only [← MemLp.toLp_sub]
    rw [norm_toLp_sq]
    rfl
  · have h1 := (hg.norm).pow 2
    rw [← hg', norm_toLp_sq] at h1
    refine h1.congr fun n => ?_
    rw [hu, norm_toLp_sq]
    exact integral_stepf_sq hW hT hF0 n i

/-- A limit superior of the step drifts is progressive. -/
lemma isStronglyProgressive_limsup (ns : ℕ → ℕ) (i : ι) :
    IsStronglyProgressive ℱ fun (s : ℝ≥0) ω => limsup (fun j => stepf P ℱ W T F (ns j) i s ω) atTop := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine Measurable.stronglyMeasurable (Measurable.limsup fun j => ?_)
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h : gridTime T (ns j) k < t
  · have h1 : Measurable (disc P ℱ W T F (ns j) i k) := (measurable_disc (ns j) k i).mono (ℱ.mono h.le) le_rfl
    refine Measurable.ite ?_ ((h1.comp measurable_snd).div_const _) measurable_const
    exact (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)) measurableSet_Ioc
  · refine Eq.subst (motive := fun g : Set.Iic t × Ω → ℝ => Measurable g) (funext fun p => ?_)
      (measurable_const (a := (0 : ℝ)))
    refine (Set.indicator_of_notMem (fun hp => h ?_) _).symm
    exact (NNReal.coe_lt_coe.1 hp.1).trans_le p.1.2

/-- **The drift.** -/
theorem exists_drift (hW : IsBrownianFamily P ℱ W) (hT : 0 < T) (hF : MeasurableSet[ℱ T] F) (hF0 : P F ≠ 0) :
    ∃ B : ι → ℝ → Ω → ℝ,
      (∀ i, IsStronglyProgressive ℱ fun (s : ℝ≥0) ω => B i s ω) ∧
      (∀ i, Measurable fun p : Ω × ℝ => B i p.2 p.1) ∧
      (∀ i s ω, s ∉ Set.Ioc (0 : ℝ) T → B i s ω = 0) ∧
      (∀ i, MemLp (fun p : Ω × ℝ => B i p.2 p.1) 2 (timeProd P T F)) ∧
      (∀ i, Tendsto (fun n => ∫ p, (stepf P ℱ W T F n i p.2 p.1 - B i p.2 p.1) ^ 2 ∂(timeProd P T F))
        atTop (𝓝 0)) ∧
      ∀ J : Finset ι, ∑ i ∈ J, ∫ p, B i p.2 p.1 ^ 2 ∂(timeProd P T F) ≤ 2 * Real.log (P F).toReal⁻¹ := by
  choose ns B hB hm hlim hen using fun i : ι => exists_limit hW hT hF hF0 i
  have e : ∀ i, B i = fun s ω => limsup (fun j => stepf P ℱ W T F (ns i j) i s ω) atTop := fun i =>
    funext fun s => funext fun ω => hB i s ω
  refine ⟨B, fun i => ?_, fun i => ?_, fun i s ω hs => ?_, hm, hlim, fun J => ?_⟩
  · rw [e i]
    exact isStronglyProgressive_limsup (ns i) i
  · simp only [e i]
    exact Measurable.limsup fun j => measurable_stepf _ _
  · rw [hB i]
    simp only [stepf_eq_zero _ _ hs]
    exact limsup_const 0
  · exact le_of_tendsto' (tendsto_finsetSum J fun i _ => hen i) fun n => sum_energy_le hW hT hF hF0 n J

end QD.M8LawClaim
