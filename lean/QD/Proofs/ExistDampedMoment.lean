module

public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Proofs.ExistDampedMoment.Linear

/-!
# Proof of the claim `ExistDampedMoment` (the damped moment equation has a unique solution from zero)

§7.6. The martingale part is the Itô integral of the noise; for each sample and entry the linear
equation is then solved by variation of constants.
-/

public section

open MeasureTheory
open scoped NNReal

namespace QD.ExistDampedMoment

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The damping coefficient `-101 h²` on the stopped interval, `0` after it. -/
noncomputable def damping (η : ℝ) (σ : ℝ≥0) (r : ℝ) : ℝ :=
  if r.toNNReal ≤ σ then -(101 * heightLength (1 - (r.toNNReal : ℝ)) η ^ 2) else 0

lemma measurable_damping (η : ℝ) (σ : ℝ≥0) : Measurable (damping η σ) := by
  refine Measurable.ite (measurableSet_le measurable_real_toNNReal measurable_const) ?_ measurable_const
  unfold heightLength
  exact ((((measurable_const.sub measurable_real_toNNReal.coe_nnreal_real).add measurable_const).pow_const
    _).pow_const 2 |>.const_mul 101).neg

lemma norm_damping_le {η : ℝ} {σ : ℝ≥0} (h : 0 < 1 - (σ : ℝ) + η) (r : ℝ) :
    ‖damping η σ r‖ ≤ 101 * heightLength (1 - (σ : ℝ)) η ^ 2 := by
  unfold damping
  split_ifs with hr
  · have hr' : (r.toNNReal : ℝ) ≤ σ := NNReal.coe_le_coe.2 hr
    have h1 : heightLength (1 - (r.toNNReal : ℝ)) η ≤ heightLength (1 - (σ : ℝ)) η :=
      Real.rpow_le_rpow_of_nonpos h (by linarith) (by norm_num)
    have h0 : 0 ≤ heightLength (1 - (r.toNNReal : ℝ)) η := Real.rpow_nonneg (by linarith) _
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num)
  · rw [norm_zero]
    positivity

/-- A progressive process has measurable paths. -/
lemma stronglyMeasurable_path {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoMetricSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → E}
    (h : IsStronglyProgressive ℱ B) (ω : Ω) : StronglyMeasurable fun s => B s ω := by
  have hn : ∀ n : ℕ, StronglyMeasurable fun s : ℝ≥0 => B (min s n) ω := by
    intro n
    let : MeasurableSpace Ω := ℱ n
    have hm : Measurable fun s : ℝ≥0 => ((⟨min s n, min_le_right _ _⟩ : Set.Iic (n : ℝ≥0)), ω) :=
      ((measurable_id.min measurable_const).subtype_mk).prodMk measurable_const
    exact (h n).comp_measurable hm
  refine stronglyMeasurable_of_tendsto Filter.atTop hn (tendsto_pi_nhds.2 fun s => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈s⌉₊] with n hn'
  rw [min_eq_left ((Nat.le_ceil s).trans (Nat.cast_le.2 hn'))]

/-- Entrywise square integrability gives square integrability in the sup norm. -/
lemma intervalIntegrable_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℝ → ι → κ → ℂ} {a b : ℝ}
    (hf : StronglyMeasurable f) (h : ∀ p q, IntervalIntegrable (fun s => ‖f s p q‖ ^ 2) volume a b) :
    IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume a b := by
  have hsum : IntervalIntegrable (fun s => ∑ p, ∑ q, ‖f s p q‖ ^ 2) volume a b := by
    have h' := IntervalIntegrable.sum Finset.univ fun p _ => IntervalIntegrable.sum Finset.univ fun q _ => h p q
    simpa only [Finset.sum_fn] using h'
  refine hsum.mono_fun' (hf.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have h0 : 0 ≤ ∑ p, ∑ q, ‖f s p q‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖f s‖ ≤ √(∑ p, ∑ q, ‖f s p q‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun q => Real.le_sqrt_of_sq_le ?_
    refine (Finset.single_le_sum (f := fun q => ‖f s p q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)).trans ?_
    exact Finset.single_le_sum (f := fun p => ∑ q, ‖f s p q‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  change ‖‖f s‖ ^ 2‖ ≤ ∑ p, ∑ q, ‖f s p q‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt h0)

theorem proof : QD.ItoIntegralExists.Stmt → QD.ExistDampedMoment.Stmt := by
  intro hIto Λ M Ω mΩ P ℱ W' hW' S η i sIn σ G₁ G₂ W h noise drift hσ hpos hprog hint
  have hW : IsBrownianFamily P ℱ W :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  obtain ⟨hex, huniq, -⟩ := hIto Ω mΩ P ℱ (CubeDirection Λ M) W hW (Λ → Λ → ℂ)
  have hK : ∀ ω r, ‖damping η (σ ω) r‖ ≤ 101 * heightLength (1 - (σ ω : ℝ)) η ^ 2 := fun ω =>
    norm_damping_le (hpos ω (σ ω) (hσ ω) le_rfl)
  have hα : ∀ ω, Measurable (damping η (σ ω)) := fun ω => measurable_damping η (σ ω)
  -- the integrand of the time integral
  have hrhs : ∀ (Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (t : ℝ≥0) (ω : Ω) (p q : Λ),
      M3.matTimeIntegral (fun u => if u ≤ σ ω then
        ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Y u ω +
          (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) •
            siteDisplace (Pi.single i 200) (M3.residualDrift S u (G₁ u ω) (G₂ u ω) Finset.univ) else 0) sIn t p q
        = ∫ s in (sIn : ℝ)..(t : ℝ), (damping η (σ ω) s • Y s.toNNReal ω p q + drift s.toNNReal ω p q) := by
    intro Y t ω p q
    refine intervalIntegral.integral_congr fun s _ => ?_
    by_cases hs : s.toNNReal ≤ σ ω
    · simp only [damping, drift, h, ite_eq_left hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    · simp only [damping, drift, ite_eq_right hs, Matrix.zero_apply, zero_smul, add_zero]
  -- the forcing of the equation for `Y - Mart`
  have hforce : ∀ (m : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (ω : Ω) (p q : Λ), (Continuous fun t => m t ω) → ∀ t : ℝ≥0,
      IntervalIntegrable (fun s => drift s.toNNReal ω p q) volume sIn t →
      IntervalIntegrable (fun s => damping η (σ ω) s • m s.toNNReal ω p q + drift s.toNNReal ω p q) volume sIn t := by
    intro m ω p q hm t hd
    have hc : Continuous fun s : ℝ => m s.toNNReal ω p q :=
      ((continuous_apply_apply p q).comp hm).comp continuous_real_toNNReal
    refine IntervalIntegrable.add ?_ hd
    have h1 := intervalIntegrable_coeff (hα ω) (hK ω) (sIn : ℝ) t
    exact ⟨h1.1.smul_continuousOn_of_subset hc.continuousOn measurableSet_Ioc isCompact_uIcc
        (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc),
      h1.2.smul_continuousOn_of_subset hc.continuousOn measurableSet_Ioc isCompact_uIcc
        (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc')⟩
  let B : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ) := noise
  refine ⟨?_, fun hdrift Y Y' hY hY' => ?_⟩
  · have hsq : ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0),
        IntervalIntegrable (fun s : ℝ => ‖B ι s.toNNReal ω‖ ^ 2) volume 0 t := by
      filter_upwards [hint] with ω hω ι t
      have hm : StronglyMeasurable fun s : ℝ => B ι s.toNNReal ω :=
        (stronglyMeasurable_path (B := B ι) (hprog ι) ω).comp_measurable
          measurable_real_toNNReal
      exact intervalIntegrable_norm_sq hm fun p q => hω ι t p q
    obtain ⟨Mart, hMart⟩ := hex B hprog hsq
    -- the forcing `α Mart + drift`, and the solution
    let β : Ω → Λ → Λ → ℝ → ℂ := fun ω p q s =>
      damping η (σ ω) s • Mart s.toNNReal ω p q + drift s.toNNReal ω p q
    let Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => Matrix.of fun p q =>
      Mart t ω p q + linSol (damping η (σ ω)) (β ω p q) sIn t
    refine ⟨Y, fun t ω => Matrix.of (Mart t ω), hMart, fun t ω ht => ?_⟩
    ext p q
    rw [Matrix.add_apply, hrhs]
    change Mart t ω p q + linSol (damping η (σ ω)) (β ω p q) sIn t = Mart t ω p q + _
    congr 1
    rw [linSol_eq_integral (hα ω) (hK ω) (NNReal.coe_le_coe.2 ht)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hs
    simp only [Y, β, Matrix.of_apply, smul_add, Real.coe_toNNReal s (sIn.coe_nonneg.trans hs.1)]
    abel
  · obtain ⟨Mart, hMart, hYe⟩ := hY
    obtain ⟨Mart', hMart', hYe'⟩ := hY'
    have heq := huniq B (fun t ω => (Mart t ω : Λ → Λ → ℂ))
      (fun t ω => (Mart' t ω : Λ → Λ → ℂ)) hMart hMart'
    have hc := QD.Lib.Ito.ae_continuous_of_isItoIntegral (E := Λ → Λ → ℂ)
      (B := fun ι t ω => (noise ι t ω : Λ → Λ → ℂ)) (I := fun t ω => (Mart t ω : Λ → Λ → ℂ)) hMart
    filter_upwards [heq, hc, hdrift] with ω hω hcω hdω t ht
    ext p q
    have hct : (sIn : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    have hsol : ∀ (Z N : ℝ≥0 → Ω → Matrix Λ Λ ℂ), (∀ u, N u ω = Mart u ω) →
        (∀ u ω, sIn ≤ u → Z u ω = N u ω + M3.matTimeIntegral (fun u => if u ≤ σ ω then
          ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Z u ω +
            (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) •
              siteDisplace (Pi.single i 200) (M3.residualDrift S u (G₁ u ω) (G₂ u ω) Finset.univ) else 0) sIn u) →
        Z t ω p q - Mart t ω p q = vcSol (damping η (σ ω))
          (fun s => damping η (σ ω) s • Mart s.toNNReal ω p q + drift s.toNNReal ω p q) sIn t := by
      intro Z N hN hZ
      refine eq_vcSol_of_integral_eq (hα ω) (hK ω)
        (w := fun r => Z r.toNNReal ω p q - Mart r.toNNReal ω p q) hct
        (hforce Mart ω p q hcω t (hdω t p q)) (fun r hr => ?_) |>.symm ▸ ?_
      · have hrs : sIn ≤ r.toNNReal := Real.le_toNNReal_iff_coe_le (sIn.coe_nonneg.trans hr) |>.2 hr
        have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (sIn.coe_nonneg.trans hr)
        rw [hZ _ ω hrs, Matrix.add_apply, hrhs, hN, hr0, add_sub_cancel_left]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [smul_sub]
        abel
      · simp only [Real.toNNReal_coe]
    have h1 := hsol Y Mart (fun _ => rfl) hYe
    have h2 := hsol Y' Mart' (fun u => (hω u).symm) hYe'
    exact sub_left_injective (h1.trans h2.symm)

end QD.ExistDampedMoment
