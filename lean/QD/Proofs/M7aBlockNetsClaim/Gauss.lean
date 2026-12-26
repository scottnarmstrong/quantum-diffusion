module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian maximal inequality for a linear combination of Brownian increments

`P(A ∩ {∃ s ∈ [s₀, s₁], b < ∑ aᵢ (Wᵢ(s) - Wᵢ(s₀))}) ≤ exp(-b²/(2 v (s₁ - s₀))) P(A)` for `A ∈ ℱ_{s₀}` and `∑ aᵢ² ≤ v`, up to
the constant in the exponent: Doob's inequality for `exp(λ Y)` on dyadic grids and continuity of the paths.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace QD.M7aBlockNetsClaim

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} [Fintype κ]

/-- The linear combination of the increments since `s`. -/
@[expose] def incr (a : κ → ℝ) (W : κ → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ := ∑ i, a i * (W i t ω - W i s ω)

/-- The moment generating function of the increment. -/
lemma integral_exp_incr (hW : IsBrownianFamily P ℱ W) (a : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (l : ℝ) :
    Integrable (fun ω => Real.exp (l * incr a W s t ω)) P ∧
      ∫ ω, Real.exp (l * incr a W s t ω) ∂P = Real.exp (l ^ 2 * ((t : ℝ) - s) * (∑ i, a i ^ 2) / 2) := by
  have := hW.1
  set X : κ → Ω → ℝ := fun i ω => a i * (W i t ω - W i s ω) with hX
  have hm : ∀ i u, Measurable (W i u) := fun i u => (hW.2.2.2.1 i u).mono (ℱ.le _) le_rfl
  have hind : iIndepFun X P :=
    hW.2.2.1.comp (fun i p => a i * (p t - p s))
      fun i => ((measurable_pi_apply t).sub (measurable_pi_apply s)).const_mul _
  have hmgf : ∀ i, mgf (X i) P l = Real.exp (((t : ℝ) - s) * a i ^ 2 * l ^ 2 / 2) := by
    intro i
    have hlaw : HasLaw (W i t - W i s) (gaussianReal 0 (nndist t.1 s.1)) P := (hW.2.1 i).toIsPreBrownianReal.hasLaw_sub t s
    have h1 : mgf (X i) P l = mgf (W i t - W i s) P (a i * l) := by
      rw [hX]
      exact mgf_const_mul (X := W i t - W i s) (a i)
    have hv : ((nndist t.1 s.1 : ℝ≥0) : ℝ) = (t : ℝ) - s := by
      rw [coe_nndist, Real.dist_eq]
      exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
    rw [h1, mgf_gaussianReal hlaw, hv]
    ring_nf
  have hsum : mgf (∑ i, X i) P l = Real.exp (l ^ 2 * ((t : ℝ) - s) * (∑ i, a i ^ 2) / 2) := by
    rw [hind.mgf_sum (fun i => ((hm i t).sub (hm i s)).const_mul _), Finset.prod_congr rfl fun i _ => hmgf i,
      ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : (fun ω => Real.exp (l * incr a W s t ω)) = fun ω => Real.exp (l * (∑ i, X i) ω) := by
    funext ω
    simp only [incr, hX, Finset.sum_apply]
  have hval : ∫ ω, Real.exp (l * incr a W s t ω) ∂P = Real.exp (l ^ 2 * ((t : ℝ) - s) * (∑ i, a i ^ 2) / 2) := by
    rw [e]
    exact hsum
  exact ⟨Integrable.of_integral_ne_zero (hval ▸ (Real.exp_pos _).ne'), hval⟩

/-- Increments after `t` are independent of `ℱ_t`. -/
lemma condExp_exp_incr (hW : IsBrownianFamily P ℱ W) (a : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (l : ℝ) :
    condExp (ℱ s) P (fun ω => Real.exp (l * incr a W s t ω)) =ᵐ[P] fun _ => ∫ ω, Real.exp (l * incr a W s t ω) ∂P := by
  have := hW.1
  have hmeas : Measurable fun ω (i : κ) (u : ℝ≥0) => W i (s + u) ω - W i s ω :=
    Measurable.of_eval fun i => Measurable.of_eval fun u =>
      ((hW.2.2.2.1 i (s + u)).mono (ℱ.le _) le_rfl).sub ((hW.2.2.2.1 i s).mono (ℱ.le _) le_rfl)
  refine condExp_indep_eq hmeas.comap_le (ℱ.le s) ?_ (hW.2.2.2.2 s)
  have hg : Measurable fun p : κ → ℝ≥0 → ℝ => Real.exp (l * ∑ i, a i * p i (t - s)) :=
    Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun i _ =>
      (show Measurable fun p : κ → ℝ≥0 → ℝ => p i (t - s) from
        (measurable_pi_apply (t - s)).comp (measurable_pi_apply i)).const_mul (a i)).const_mul l)
  have h := hg.comp (comap_measurable fun ω (i : κ) (u : ℝ≥0) => W i (s + u) ω - W i s ω)
  have e : ((fun p : κ → ℝ≥0 → ℝ => Real.exp (l * ∑ i, a i * p i (t - s))) ∘
      fun ω (i : κ) (u : ℝ≥0) => W i (s + u) ω - W i s ω) = fun ω => Real.exp (l * incr a W s t ω) := by
    funext ω
    simp only [Function.comp_apply, add_tsub_cancel_of_le hst, incr]
  rw [e] at h
  exact h.stronglyMeasurable

/-- Doob's inequality for the exponential along a monotone sequence of times. -/
lemma grid_ineq (hW : IsBrownianFamily P ℱ W) (a : κ → ℝ) (τ : ℕ → ℝ≥0) (hτ : Monotone τ) {s₀ : ℝ≥0} (h0 : τ 0 = s₀)
    (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) {l : ℝ} (hl : 0 < l) (b : ℝ) :
    P (A ∩ {ω | ∃ k ≤ n, b ≤ incr a W s₀ (τ k) ω}) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * ((τ n : ℝ) - s₀) * (∑ i, a i ^ 2) / 2 - l * b)) * P A := by
  have := hW.1
  have hs : ∀ k, s₀ ≤ τ k := fun k => h0 ▸ hτ (Nat.zero_le k)
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k => ℱ (τ k)
      mono' := fun i j h => ℱ.mono (hτ h)
      le' := fun k => ℱ.le _ }
  let g : ℕ → Ω → ℝ := fun k ω => Real.exp (l * incr a W s₀ (τ k) ω)
  let f : ℕ → Ω → ℝ := fun k => A.indicator (g k)
  have hAk : ∀ k, MeasurableSet[ℱ (τ k)] A := fun k => ℱ.mono (hs k) _ hA
  have hgm : ∀ k, @StronglyMeasurable Ω _ _ (ℱ (τ k)) (g k) := by
    intro k
    have h : Measurable[ℱ (τ k)] fun ω => incr a W s₀ (τ k) ω :=
      Finset.measurable_fun_sum _ fun i _ =>
        ((hW.2.2.2.1 i (τ k)).sub ((hW.2.2.2.1 i s₀).mono (ℱ.mono (hs k)) le_rfl)).const_mul (a i)
    exact (Real.measurable_exp.comp (h.const_mul l)).stronglyMeasurable
  have hfm : StronglyAdapted 𝒢 f := fun k => (hgm k).indicator (hAk k)
  have hgi : ∀ k, Integrable (g k) P := fun k => (integral_exp_incr hW a (hs k) l).1
  have hfi : ∀ k, Integrable (f k) P := fun k => (hgi k).indicator (ℱ.le _ _ (hAk k))
  have hsub : Submartingale f 𝒢 P := by
    refine submartingale_nat hfm hfi fun k => ?_
    have hkk : τ k ≤ τ (k + 1) := hτ (Nat.le_succ k)
    set d : Ω → ℝ := fun ω => Real.exp (l * incr a W (τ k) (τ (k + 1)) ω) with hd
    have e : f (k + 1) = f k * d := by
      funext ω
      have : g (k + 1) ω = g k ω * d ω := by
        simp only [g, hd, ← Real.exp_add, ← mul_add, incr, ← Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring
      by_cases hω : ω ∈ A
      · simp only [f, Pi.mul_apply, Set.indicator_of_mem hω, this]
      · simp only [f, Pi.mul_apply, Set.indicator_of_notMem hω, zero_mul]
    have hdi := integral_exp_incr hW a hkk l
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ (τ k)) (hfm k) (e ▸ hfi (k + 1)) hdi.1
    have h2 := condExp_exp_incr hW a hkk l
    change f k ≤ᵐ[P] condExp (ℱ (τ k)) P (f (k + 1))
    rw [e]
    filter_upwards [h1, h2] with ω q1 q2
    rw [q1, Pi.mul_apply, q2, hdi.2]
    refine le_mul_of_one_le_right (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (Real.one_le_exp ?_)
    have h3 : (0 : ℝ) ≤ (τ (k + 1) : ℝ) - τ k := sub_nonneg.2 (NNReal.coe_le_coe.2 hkk)
    have h4 : (0 : ℝ) ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  have hfn : ∫ ω, f n ω ∂P = P.real A * Real.exp (l ^ 2 * ((τ n : ℝ) - s₀) * (∑ i, a i ^ 2) / 2) := by
    have hi := integral_exp_incr hW a (hs n) l
    rw [integral_indicator (ℱ.le _ _ hA), ← setIntegral_condExp (ℱ.le s₀) (hgi n) hA,
      setIntegral_congr_ae (ℱ.le _ _ hA) ((condExp_exp_incr hW a (hs n) l).mono fun ω h _ => h),
      setIntegral_const, smul_eq_mul, hi.2]
  set c : ℝ≥0 := ⟨Real.exp (l * b), (Real.exp_pos _).le⟩ with hc
  have hD := maximal_ineq (μ := P) hsub (fun k ω => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (ε := c) n
  set E : Set Ω := {ω | (c : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω}
  have hsubset : A ∩ {ω | ∃ k ≤ n, b ≤ incr a W s₀ (τ k) ω} ⊆ E := by
    rintro ω ⟨hω, k, hk, hb⟩
    refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    simp only [f, Set.indicator_of_mem hω]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb hl.le)
  have hle : ∫ ω in E, f n ω ∂P ≤ ∫ ω, f n ω ∂P :=
    setIntegral_le_integral (hfi n) (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  have h5 : (c : ℝ≥0∞) * P E ≤ ENNReal.ofReal (∫ ω, f n ω ∂P) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
    simpa only [ENNReal.smul_def, smul_eq_mul] using hD
  have hcE : (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (l * b)) := (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le).symm
  have h6 : ENNReal.ofReal (∫ ω, f n ω ∂P) =
      ENNReal.ofReal (Real.exp (l * b)) *
        (ENNReal.ofReal (Real.exp (l ^ 2 * ((τ n : ℝ) - s₀) * (∑ i, a i ^ 2) / 2 - l * b)) * P A) := by
    rw [hfn, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel,
      mul_comm (P.real A), ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal]
  rw [hcE, h6] at h5
  exact (measure_mono hsubset).trans
    ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 h5)

/-- The maximal inequality on a time interval. -/
lemma maximal_incr (hW : IsBrownianFamily P ℱ W) (a : κ → ℝ) {s₀ s₁ : ℝ≥0} (h01 : s₀ < s₁) {A : Set Ω}
    (hA : MeasurableSet[ℱ s₀] A) {l : ℝ} (hl : 0 < l) (b : ℝ) :
    P (A ∩ {ω | ∃ s, s₀ ≤ s ∧ s ≤ s₁ ∧ b < incr a W s₀ s ω}) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * ((s₁ : ℝ) - s₀) * (∑ i, a i ^ 2) / 2 - l * b)) * P A := by
  have := hW.1
  set d : ℝ≥0 := s₁ - s₀ with hd
  have hd0 : 0 < d := tsub_pos_of_lt h01
  let τ : ℕ → ℕ → ℝ≥0 := fun N k => s₀ + d * ((k : ℝ≥0) / 2 ^ N)
  let B : ℕ → Set Ω := fun N => A ∩ {ω | ∃ k ≤ 2 ^ N, b ≤ incr a W s₀ (τ N k) ω}
  have hB : ∀ N, P (B N) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * ((s₁ : ℝ) - s₀) * (∑ i, a i ^ 2) / 2 - l * b)) * P A := by
    intro N
    have hτ : Monotone (τ N) := fun i j h => by
      simp only [τ]
      gcongr
    have he : τ N (2 ^ N) = s₁ := by
      have h2 : ((2 ^ N : ℕ) : ℝ≥0) / 2 ^ N = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact div_self (pow_ne_zero _ two_ne_zero)
      simp only [τ, h2, mul_one, hd]
      exact add_tsub_cancel_of_le h01.le
    have h := grid_ineq hW a (τ N) hτ (s₀ := s₀) (by simp [τ]) (2 ^ N) hA hl b
    rwa [he] at h
  have hmono : Monotone B := by
    refine monotone_nat_of_le_succ fun N => ?_
    rintro ω ⟨hω, k, hk, h⟩
    refine ⟨hω, 2 * k, by rw [pow_succ']; omega, ?_⟩
    have e : τ (N + 1) (2 * k) = τ N k := by
      have h2 : (2 : ℝ≥0) * k / (2 * 2 ^ N) = k / 2 ^ N := by
        rw [← NNReal.coe_inj]
        push_cast
        field_simp
      simp only [τ, Nat.cast_mul, Nat.cast_ofNat, pow_succ', h2]
    rwa [e]
  have hc : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => W i t ω := ae_all_iff.2 fun i => (hW.2.1 i).cont
  have hsub : (A ∩ {ω | ∃ s, s₀ ≤ s ∧ s ≤ s₁ ∧ b < incr a W s₀ s ω} : Set Ω) ≤ᵐ[P] (⋃ N, B N : Set Ω) := by
    filter_upwards [hc] with ω hω
    rintro ⟨hωA, s, hs0, hs1, hb⟩
    set r : ℝ≥0 := (s - s₀) / d with hr
    have hr1 : r ≤ 1 := div_le_one_of_le₀ (tsub_le_tsub_right hs1 _) zero_le
    have hs : s₀ + d * r = s := by
      rw [hr, mul_div_cancel₀ _ hd0.ne', add_tsub_cancel_of_le hs0]
    have hlim : Tendsto (fun N : ℕ => τ N ⌊r * 2 ^ N⌋₊) atTop (𝓝 s) := by
      have h1 : Tendsto (fun N : ℕ => (⌊r * 2 ^ N⌋₊ : ℝ≥0) / 2 ^ N) atTop (𝓝 r) := by
        rw [← NNReal.tendsto_coe]
        have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) r.coe_nonneg).comp
          (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
        refine h.congr fun N => ?_
        have e : ⌊(r : ℝ) * 2 ^ N⌋₊ = ⌊r * 2 ^ N⌋₊ := by
          have h := NNReal.coe_mul r (2 ^ N)
          rw [NNReal.coe_pow, NNReal.coe_ofNat] at h
          rw [← h]
          exact Nonneg.nat_floor_coe _
        simp only [Function.comp_apply, e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      have h2 := (h1.const_mul d).const_add s₀
      rwa [hs] at h2
    have hcont : Continuous fun t => incr a W s₀ t ω :=
      continuous_finsetSum _ fun i _ => ((hω i).sub continuous_const).const_mul _
    obtain ⟨N, hN⟩ := (((hcont.tendsto s).comp hlim).eventually_const_lt hb).exists
    refine Set.mem_iUnion.2 ⟨N, hωA, ⌊r * 2 ^ N⌋₊, ?_, hN.le⟩
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left zero_le hr1
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hB

end QD.M7aBlockNetsClaim
