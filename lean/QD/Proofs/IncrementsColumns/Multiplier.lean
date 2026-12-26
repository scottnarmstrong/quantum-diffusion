module

public import QD.Proofs.IncrementsColumns.Column
public import QD.Proofs.IncrementsColumns.CauchyGreen
public import QD.Defs.Observables.Position
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Lemma 20.3: the multiplier bound from the resolvent bound

The Helffer–Sjöstrand formula for `F = χ((· - E)/δ)`, entry by entry, and Minkowski's
inequality in `L²` of the law of `H`. The only input is the second moment of the columns of the resolvent at `w = E' + iη'`
(either sign of `η'`), which is taken as a hypothesis here.
-/

@[expose] public section

open MeasureTheory Filter Topology Set UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal ContDiff Real

namespace QD.IncrementsColumns

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-! ### From a bound of the lower integral to the conclusions of the statement -/

/-- A nonnegative series that agrees a.e. with a measurable one of bounded expectation is summable a.e., integrable, and its
integral obeys the bound. -/
lemma summable_integrable_of_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (s t : α → Site → ℝ) {r Bd : ℝ}
    (hr : 0 < r) (ht : ∀ x, Measurable fun A => t A x) (ht0 : ∀ A x, 0 ≤ t A x) (hst : ∀ᵐ A ∂μ, ∀ x, s A x = t A x)
    (hBd : 0 ≤ Bd) (h : ∫⁻ A, ∑' x, ENNReal.ofReal (r * t A x) ∂μ ≤ ENNReal.ofReal Bd) :
    (∀ᵐ A ∂μ, Summable (s A)) ∧ Integrable (fun A => r * ∑' x, s A x) μ ∧ ∫ A, r * ∑' x, s A x ∂μ ≤ Bd := by
  set G : α → ℝ≥0∞ := fun A => ∑' x, ENNReal.ofReal (r * t A x) with hG
  have hGm : Measurable G := Measurable.tsum fun x => ((ht x).const_mul r).ennreal_ofReal
  have hfin : ∫⁻ A, G A ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hae : ∀ᵐ A ∂μ, Summable (s A) ∧ r * ∑' x, s A x = (G A).toReal := by
    filter_upwards [ae_lt_top hGm hfin, hst] with A hA hsA
    have hsum := ENNReal.summable_toReal hA.ne
    simp only [ENNReal.toReal_ofReal (mul_nonneg hr.le (ht0 A _))] at hsum
    have hs : s A = t A := funext hsA
    rw [hs]
    refine ⟨(summable_mul_left_iff hr.ne').1 hsum, ?_⟩
    rw [hG]
    dsimp only
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (mul_nonneg hr.le (ht0 A _))]
    exact tsum_mul_left.symm
  have heq : (fun A => r * ∑' x, s A x) =ᵐ[μ] fun A => (G A).toReal := hae.mono fun A hA => hA.2
  refine ⟨hae.mono fun A hA => hA.1, (integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hfin).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_toReal hGm.aemeasurable (ae_lt_top hGm hfin)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hBd)

/-! ### Minkowski's inequality for a family with bounded correlations -/

lemma lintegral_sq_lintegral_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (g : X → Y → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hgg : ∀ q q', ∫⁻ A, g A q * g A q' ∂μ ≤ h q * h q') :
    ∫⁻ A, (∫⁻ q, g A q ∂ν) ^ 2 ∂μ ≤ (∫⁻ q, h q ∂ν) ^ 2 := by
  have hgq : ∀ A, Measurable (g A) := fun A => hg.comp measurable_prodMk_left
  have hsq : ∀ (f : Y → ℝ≥0∞), Measurable f → (∫⁻ q, f q ∂ν) ^ 2 = ∫⁻ q, ∫⁻ q', f q * f q' ∂ν ∂ν := by
    intro f hf
    rw [sq, ← lintegral_mul_const _ hf]
    exact lintegral_congr fun q => (lintegral_const_mul _ hf).symm
  have hpair : Measurable fun p : (X × Y) × Y => g p.1.1 p.1.2 * g p.1.1 p.2 :=
    (hg.comp measurable_fst).mul (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h1 : Measurable (Function.uncurry fun A q => ∫⁻ q', g A q * g A q' ∂ν) :=
    hpair.lintegral_prod_right'
  rw [lintegral_congr fun A => hsq (g A) (hgq A), hsq h hh, lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_mono fun q => ?_
  have h2 : Measurable (Function.uncurry fun A q' => g A q * g A q') :=
    hpair.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap h2.aemeasurable]
  exact lintegral_mono fun q' => hgg q q'

/-! ### Joint measurability of the resolvent in the spectral parameter and the matrix -/

lemma measurable_truncRes_uncurry (a b : Site × Fin M) (k : ℕ) :
    Measurable fun p : ℂ × Mat M => truncRes p.1 a b k p.2 := by
  classical
  by_cases hk : a ∈ QD.Lib.LatticeSelfAdjoint.ball M k ∧ b ∈ QD.Lib.LatticeSelfAdjoint.ball M k
  · have hF : Measurable fun p : ℂ × Mat M => trunc p.2 k -
        p.1 • (1 : Matrix (QD.Lib.LatticeSelfAdjoint.ball M k) (QD.Lib.LatticeSelfAdjoint.ball M k) ℂ) :=
      QD.Lib.MeasurableFrame.measurable_matrix fun i j =>
        (QD.Lib.MeasurableFrame.measurable_entry measurable_snd i.1 j.1).sub (measurable_fst.mul_const _)
    have e : (fun p : ℂ × Mat M => truncRes p.1 a b k p.2) =
        fun p => if p.2 ∈ {h : Mat M | QD.Lib.ResolventLimit.Good h} then
          (trunc p.2 k - p.1 • (1 : Matrix (QD.Lib.LatticeSelfAdjoint.ball M k)
            (QD.Lib.LatticeSelfAdjoint.ball M k) ℂ))⁻¹ ⟨a, hk.1⟩ ⟨b, hk.2⟩ else 0 := by
      funext p
      split_ifs with hg
      · exact dite_eq_left ⟨hg, hk⟩
      · exact dite_eq_right fun c => hg c.1
    rw [e]
    exact Measurable.ite (measurable_snd measurableSet_good)
      (QD.Lib.MeasurableFrame.measurable_entry (QD.Lib.MeasurableFrame.measurable_inv hF) _ _) measurable_const
  · have e : (fun p : ℂ × Mat M => truncRes p.1 a b k p.2) = fun _ => 0 :=
      funext fun p => dite_eq_right fun c => hk c.2
    rw [e]
    exact measurable_const

lemma stronglyMeasurable_res_uncurry (a b : Site × Fin M) :
    StronglyMeasurable fun p : ℂ × Mat M => res p.1 a b p.2 :=
  StronglyMeasurable.limUnder fun k => (measurable_truncRes_uncurry a b k).stronglyMeasurable

lemma stronglyMeasurable_res_comp {X : Type*} [MeasurableSpace X] (a b : Site × Fin M) {w : X → ℂ} {A : X → Mat M}
    (hw : Measurable w) (hA : Measurable A) : StronglyMeasurable fun x => res (w x) a b (A x) :=
  (stronglyMeasurable_res_uncurry a b).comp_measurable (g := fun x => (w x, A x)) (hw.prodMk hA)

/-! ### The Helffer–Sjöstrand formula -/

/-- The point `E + δθ + iδb` of the upper or lower half plane. -/
noncomputable def specPt (E δ : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((E + δ * q.1 : ℝ) : ℂ) + ((δ * q.2 : ℝ) : ℂ) * Complex.I

lemma specPt_re (E δ : ℝ) (q : ℝ × ℝ) : (specPt E δ q).re = E + δ * q.1 := by
  simp [specPt]

lemma specPt_im (E δ : ℝ) (q : ℝ × ℝ) : (specPt E δ q).im = δ * q.2 := by
  simp [specPt]

lemma continuous_specPt (E δ : ℝ) : Continuous (specPt E δ) := by
  unfold specPt
  fun_prop

lemma dbarExt_zero (χ : ℝ → ℝ) (k : ℕ) (θ : ℝ) : dbarExt χ k (θ, 0) = 0 := by
  rw [dbarExt, deriv_cutoff_eq_zero_of_lt (by norm_num)]
  simp

/-- What is used of `χ`, `E`, `δ`. -/
structure Window (χ : ℝ → ℝ) (E δ R a b K : ℝ) (k : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : ∀ θ ∈ tsupport χ, |θ| ≤ R
  pos : 0 < δ
  le_one : δ ≤ 1
  mem : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b
  deriv_le : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K

variable {χ : ℝ → ℝ} {E δ R a b K : ℝ} {k : ℕ}

/-- The box outside which `∂̄χ̃` vanishes. -/
def dbarBox (R : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-R) R ×ˢ Set.Icc (-1) 1

lemma measurableSet_dbarBox (R : ℝ) : MeasurableSet (dbarBox R) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma volume_dbarBox (R : ℝ) (hR : 0 ≤ R) : volume (dbarBox R) = ENNReal.ofReal (4 * R) := by
  rw [dbarBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith only [hR])]
  congr 1
  ring

/-- Where `∂̄χ̃ ≠ 0`, the point `specPt` is in the range of the resolvent hypothesis. -/
lemma Window.of_dbarExt_ne_zero (hw : Window χ E δ R a b K k) {q : ℝ × ℝ} (hq : dbarExt χ k q ≠ 0) :
    q ∈ dbarBox R ∧ 0 < |q.2| ∧ (specPt E δ q).re ∈ Set.Icc a b ∧ |(specPt E δ q).im| = δ * |q.2| ∧ δ * |q.2| ≤ 1 := by
  have h1 : q.1 ∈ tsupport χ := by
    by_contra h
    exact hq (dbarExt_eq_zero_of_notMem h)
  have h2 : |q.2| < 1 := by
    by_contra h
    exact hq (dbarExt_eq_zero_of_le (not_lt.1 h))
  have h3 : q.2 ≠ 0 := by
    intro h
    apply hq
    rw [← Prod.mk.eta (p := q), h, dbarExt_zero]
  refine ⟨⟨abs_le.1 (hw.supp _ h1), abs_le.1 h2.le⟩, abs_pos.2 h3, ?_, ?_, ?_⟩
  · rw [specPt_re]
    exact hw.mem _ h1
  · rw [specPt_im, abs_mul, abs_of_pos hw.pos]
  · exact (mul_le_mul hw.le_one h2.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma Window.specPt_im_ne (hw : Window χ E δ R a b K k) {q : ℝ × ℝ} (hq : q.2 ≠ 0) : (specPt E δ q).im ≠ 0 := by
  rw [specPt_im]
  exact mul_ne_zero hw.pos.ne' hq

/-- A function bounded by `B`, times `∂̄χ̃/(δ|b|)`, is integrable. -/
lemma Window.integrable_dbarExt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hw : Window χ E δ R a b K k) {f : ℝ × ℝ → F} (hf : AEStronglyMeasurable f volume) {B : ℝ} (hB : 0 ≤ B)
    (hfb : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ‖f q‖ ≤ B / (δ * |q.2|)) :
    Integrable fun q => dbarExt χ k q • f q := by
  obtain ⟨C, hC, hCb⟩ := norm_dbarExt_le k
  have hK : 0 ≤ K := (abs_nonneg _).trans (hw.deriv_le 0 (Nat.zero_le _) 0)
  have hδ := hw.pos
  have hbox : volume (dbarBox R) < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have h0 : IntegrableOn (fun q => dbarExt χ k q • f q) (dbarBox R) := by
    refine Measure.integrableOn_of_bounded (M := C * K * B / δ) hbox.ne
      ((continuous_dbarExt hw.smooth k).aestronglyMeasurable.smul hf) (ae_of_all _ fun q => ?_)
    rcases eq_or_ne (dbarExt χ k q) 0 with h | h
    · rw [h, zero_smul, norm_zero]
      positivity
    obtain ⟨-, hq0, -, -, -⟩ := hw.of_dbarExt_ne_zero h
    have hq1 : |q.2| ≤ 1 := by
      by_contra hc
      exact h (dbarExt_eq_zero_of_le (not_le.1 hc).le)
    rw [norm_smul]
    refine (mul_le_mul (hCb χ K hw.deriv_le q) (hfb q (abs_pos.1 hq0)) (norm_nonneg _) (by positivity)).trans ?_
    have e : C * K * |q.2| ^ (k + 3) * (B / (δ * |q.2|)) = C * K * B / δ * |q.2| ^ (k + 2) := by
      rw [pow_succ _ (k + 2)]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hq1)
  refine h0.integrable_of_forall_notMem_eq_zero fun q hq => ?_
  rcases eq_or_ne (dbarExt χ k q) 0 with h | h
  · rw [h, zero_smul]
  · exact absurd (hw.of_dbarExt_ne_zero h).1 hq

/-- **Helffer–Sjöstrand** for the quadratic form of a Borel calculus. -/
lemma inner_filter_self {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (hw : Window χ E δ R a b K k) (ψ : Hil M) :
    ⟪ψ, Φ (filterFn χ E δ) ψ⟫_ℂ =
      (δ / π : ℝ) • ∫ q : ℝ × ℝ, dbarExt χ k q • ⟪ψ, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) ψ⟫_ℂ := by
  obtain ⟨-, hψ⟩ := hΦ
  obtain ⟨μ, hμ, hf⟩ := hψ ψ
  have : IsFiniteMeasure μ := hμ.1
  have hδ := hw.pos
  have hK : 0 ≤ K := (abs_nonneg _).trans (hw.deriv_le 0 (Nat.zero_le _) 0)
  have hres : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ∀ s : ℝ, ‖((s : ℂ) - specPt E δ q)⁻¹‖ ≤ 1 / (δ * |q.2|) := by
    intro q hq s
    rw [norm_inv, one_div]
    refine inv_anti₀ (mul_pos hδ (abs_pos.2 hq)) ?_
    have h := Complex.abs_im_le_norm ((s : ℂ) - specPt E δ q)
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, specPt_im, abs_mul, abs_of_pos hδ] at h
  have hmeas : ∀ q : ℝ × ℝ, Measurable fun s : ℝ => ((s : ℂ) - specPt E δ q)⁻¹ := fun q =>
    (Complex.measurable_ofReal.sub_const _).inv
  have hfil : Measurable (filterFn χ E δ) :=
    Complex.measurable_ofReal.comp (hw.smooth.continuous.measurable.comp ((measurable_id.sub_const E).div_const δ))
  have hfilb : ∃ B : ℝ, ∀ s, ‖filterFn χ E δ s‖ ≤ B := by
    refine ⟨K, fun s => ?_⟩
    rw [filterFn, Complex.norm_real, Real.norm_eq_abs]
    have h := hw.deriv_le 0 (Nat.zero_le _) ((s - E) / δ)
    rwa [iteratedDeriv_zero] at h
  have e1 : ∀ q : ℝ × ℝ, dbarExt χ k q • ⟪ψ, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) ψ⟫_ℂ =
      ∫ s, dbarExt χ k q * ((s : ℂ) - specPt E δ q)⁻¹ ∂μ := by
    intro q
    rw [integral_const_mul, smul_eq_mul]
    rcases eq_or_ne q.2 0 with h | h
    · rw [← Prod.mk.eta (p := q), h, dbarExt_zero, zero_mul, zero_mul]
    · rw [hf _ (hmeas q) ⟨_, hres q h⟩]
  have hprod : Integrable (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) =>
      dbarExt χ k q * ((s : ℂ) - specPt E δ q)⁻¹) (volume.prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) =>
        dbarExt χ k q * ((s : ℂ) - specPt E δ q)⁻¹) (volume.prod μ) := by
      refine Measurable.aestronglyMeasurable (Measurable.mul
        ((continuous_dbarExt hw.smooth k).measurable.comp measurable_fst) (Measurable.inv ?_))
      exact (Complex.measurable_ofReal.comp measurable_snd).sub ((continuous_specPt E δ).measurable.comp measurable_fst)
    obtain ⟨C, hC, hCb⟩ := norm_dbarExt_le k
    have hbox : IntegrableOn (fun _ : ℝ × ℝ => C * K / δ) (dbarBox R) :=
      integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => (dbarBox R).indicator (fun _ => C * K / δ) p.1) (volume.prod μ) :=
      (hbox.integrable_indicator (measurableSet_dbarBox R)).comp_fst μ
    refine hdom.mono' hm (ae_of_all _ fun p => ?_)
    rcases eq_or_ne (dbarExt χ k p.1) 0 with h | h
    · rw [Function.uncurry_apply_pair, h, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    obtain ⟨hmem, hq0, -, -, -⟩ := hw.of_dbarExt_ne_zero h
    have hq1 : |p.1.2| ≤ 1 := by
      by_contra hc
      exact h (dbarExt_eq_zero_of_le (not_le.1 hc).le)
    rw [Set.indicator_of_mem hmem, Function.uncurry_apply_pair, norm_mul]
    refine (mul_le_mul (hCb χ K hw.deriv_le p.1) (hres p.1 (abs_pos.1 hq0) p.2) (norm_nonneg _) (by positivity)).trans ?_
    have e : C * K * |p.1.2| ^ (k + 3) * (1 / (δ * |p.1.2|)) = C * K / δ * |p.1.2| ^ (k + 2) := by
      rw [pow_succ _ (k + 2)]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hq1)
  rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap hprod, hf _ hfil hfilb, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have hCG := integral_dbarExt_div hw.smooth hw.supp k ((s - E) / δ)
  have e2 : ∀ q : ℝ × ℝ, dbarExt χ k q * ((s : ℂ) - specPt E δ q)⁻¹ =
      (δ : ℂ)⁻¹ * (dbarExt χ k q / ((((s - E) / δ - q.1 : ℝ) : ℂ) - Complex.I * q.2)) := by
    intro q
    have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    have e3 : (s : ℂ) - specPt E δ q = (δ : ℂ) * ((((s - E) / δ - q.1 : ℝ) : ℂ) - Complex.I * q.2) := by
      rw [specPt]
      push_cast
      field_simp
      ring
    rw [e3, mul_inv, div_eq_mul_inv]
    ring
  dsimp only
  rw [integral_congr_ae (ae_of_all _ e2), integral_const_mul, hCG, filterFn, Complex.real_smul]
  have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  push_cast
  field_simp

/-- **Helffer–Sjöstrand** for the entries of a Borel calculus. -/
lemma inner_filter {h : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (hw : Window χ E δ R a b K k) (x y : Hil M) :
    ⟪x, Φ (filterFn χ E δ) y⟫_ℂ =
      (δ / π : ℝ) • ∫ q : ℝ × ℝ, dbarExt χ k q • ⟪x, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) y⟫_ℂ := by
  have hi : ∀ ψ : Hil M, Integrable fun q : ℝ × ℝ =>
      dbarExt χ k q • ⟪ψ, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) ψ⟫_ℂ := by
    intro ψ
    obtain ⟨-, hψ⟩ := id hΦ
    obtain ⟨μ, hμ, hf⟩ := hψ ψ
    have : IsFiniteMeasure μ := hμ.1
    have hres : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ∀ s : ℝ, ‖((s : ℂ) - specPt E δ q)⁻¹‖ ≤ 1 / (δ * |q.2|) := by
      intro q hq s
      rw [norm_inv, one_div]
      refine inv_anti₀ (mul_pos hw.pos (abs_pos.2 hq)) ?_
      have h := Complex.abs_im_le_norm ((s : ℂ) - specPt E δ q)
      rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, specPt_im, abs_mul, abs_of_pos hw.pos] at h
    have hmeas : ∀ q : ℝ × ℝ, Measurable fun s : ℝ => ((s : ℂ) - specPt E δ q)⁻¹ := fun q =>
      (Complex.measurable_ofReal.sub_const _).inv
    have hae : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 := by
      rw [ae_iff]
      have e : {q : ℝ × ℝ | ¬q.2 ≠ 0} = Set.univ ×ˢ {0} := by
        ext q
        simp
      rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hsm : AEStronglyMeasurable (fun q : ℝ × ℝ => ⟪ψ, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) ψ⟫_ℂ) volume := by
      have h0 : StronglyMeasurable fun q : ℝ × ℝ => ∫ s, ((s : ℂ) - specPt E δ q)⁻¹ ∂μ := by
        refine StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ => ((p.2 : ℂ) - specPt E δ p.1)⁻¹)
          (Measurable.stronglyMeasurable (Measurable.inv ?_))
        exact (Complex.measurable_ofReal.comp measurable_snd).sub
          ((continuous_specPt E δ).measurable.comp measurable_fst)
      refine h0.aestronglyMeasurable.congr (hae.mono fun q hq => ?_)
      exact (hf _ (hmeas q) ⟨_, hres q hq⟩).symm
    refine hw.integrable_dbarExt_smul hsm (B := μ.real Set.univ) measureReal_nonneg fun q hq => ?_
    rw [hf _ (hmeas q) ⟨_, hres q hq⟩]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hres q hq))).trans_eq ?_
    rw [one_div_mul_eq_div]
  have e : ∀ q : ℝ × ℝ, dbarExt χ k q • ⟪x, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) y⟫_ℂ =
      (dbarExt χ k q • ⟪x + y, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) (x + y)⟫_ℂ -
        dbarExt χ k q • ⟪x - y, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) (x - y)⟫_ℂ -
        Complex.I * (dbarExt χ k q •
          ⟪x + Complex.I • y, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) (x + Complex.I • y)⟫_ℂ) +
        Complex.I * (dbarExt χ k q •
          ⟪x - Complex.I • y, Φ (fun s => ((s : ℂ) - specPt E δ q)⁻¹) (x - Complex.I • y)⟫_ℂ)) / 4 := by
    intro q
    rw [QD.Lib.SumPolarization.inner_apply_right_polarization (Φ fun s => ((s : ℂ) - specPt E δ q)⁻¹)]
    simp only [smul_eq_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_div,
    integral_add (((hi _).sub' (hi _)).sub' ((hi _).const_mul _)) ((hi _).const_mul _),
    integral_sub ((hi _).sub' (hi _)) ((hi _).const_mul _), integral_sub (hi _) (hi _), integral_const_mul,
    integral_const_mul,
    QD.Lib.SumPolarization.inner_apply_right_polarization (Φ (filterFn χ E δ)), inner_filter_self hΦ hw, inner_filter_self hΦ hw,
    inner_filter_self hΦ hw, inner_filter_self hΦ hw]
  simp only [Complex.real_smul]
  ring

/-! ### The bound -/

/-- The entry of `F(H)` as a function of the matrix alone. -/
noncomputable def filterEntry (χ : ℝ → ℝ) (E δ : ℝ) (k : ℕ) (u v : Site × Fin M) (h : Mat M) : ℂ :=
  (δ / π : ℝ) • ∫ q : ℝ × ℝ, dbarExt χ k q • res (specPt E δ q) u v h

lemma stronglyMeasurable_filterEntry (hχ : ContDiff ℝ ∞ χ) (u v : Site × Fin M) :
    StronglyMeasurable (filterEntry χ E δ k u v) := by
  refine StronglyMeasurable.const_smul ?_ (δ / π : ℝ)
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : Mat M × (ℝ × ℝ) => dbarExt χ k p.2 • res (specPt E δ p.2) u v p.1) ?_
  refine StronglyMeasurable.smul ((continuous_dbarExt hχ k).comp continuous_snd).stronglyMeasurable ?_
  exact stronglyMeasurable_res_comp u v (w := fun p : Mat M × (ℝ × ℝ) => specPt E δ p.2) (A := fun p => p.1)
    ((continuous_specPt E δ).measurable.comp measurable_snd) measurable_fst

lemma filterEntry_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hw : Window χ E δ R a b K k) (u v : Site × Fin M) :
    ⟪basisVec u.1 u.2, Φ (filterFn χ E δ) (basisVec v.1 v.2)⟫_ℂ = filterEntry χ E δ k u v h := by
  rw [inner_filter hΦ hw, filterEntry]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun q => ?_))
  dsimp only
  rcases eq_or_ne q.2 0 with h0 | h0
  · rw [← Prod.mk.eta (p := q), h0, dbarExt_zero, zero_smul, zero_smul]
  · rw [res_eq g hΦ (hw.specPt_im_ne h0)]

/-- `M⁻¹ ‖F(H)_{x x₀}‖²_HS` as a function of the matrix alone. -/
noncomputable def filterMass (χ : ℝ → ℝ) (E δ : ℝ) (k : ℕ) (x₀ x : Site) (h : Mat M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ o, ∑ o', ‖filterEntry χ E δ k (x, o) (x₀, o') h‖ ^ 2

lemma filterMass_nonneg (x₀ x : Site) (h : Mat M) : 0 ≤ filterMass χ E δ k x₀ x h :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma measurable_filterMass (hχ : ContDiff ℝ ∞ χ) (x₀ x : Site) :
    Measurable (filterMass (M := M) χ E δ k x₀ x) :=
  (Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    ((stronglyMeasurable_filterEntry hχ _ _).measurable.norm.pow_const 2)).const_mul _

/-- The weighted vector of the entries of the columns over the sites of `S`. -/
noncomputable def colVec (wt : Site → ℝ) (x₀ : Site) (S : Finset Site) (f : Site × Fin M → Site × Fin M → ℂ) :
    EuclideanSpace ℂ (S × Fin M × Fin M) :=
  WithLp.toLp 2 fun i => (√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * f (i.1.1, i.2.1) (x₀, i.2.2)

lemma norm_sq_colVec {wt : Site → ℝ} (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site) (S : Finset Site)
    (f : Site × Fin M → Site × Fin M → ℂ) :
    ‖colVec wt x₀ S f‖ ^ 2 = ∑ x ∈ S, wt x * ((M : ℝ)⁻¹ * ∑ o, ∑ o', ‖f (x, o) (x₀, o')‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h0 : 0 ≤ wt x * (M : ℝ)⁻¹ := mul_nonneg (hwt _) (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o' _ => ?_
  change ‖(√(wt x * (M : ℝ)⁻¹) : ℂ) * f (↑x, o) (x₀, o')‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]

/-- The norm of the integral of the column is at most the integral of the norms. -/
lemma sum_filterMass_le_sq (hw : Window χ E δ R a b K k) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {wt : Site → ℝ}
    (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site) (S : Finset Site) :
    ENNReal.ofReal (∑ x ∈ S, wt x * filterMass χ E δ k x₀ x h) ≤
      ENNReal.ofReal ((δ / π) ^ 2) * (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (‖dbarExt χ k q‖ *
        √(∑ x ∈ S, wt x * mass (specPt E δ q) x₀ x h))) ^ 2 := by
  set V : ℝ × ℝ → EuclideanSpace ℂ (S × Fin M × Fin M) := fun q =>
    colVec wt x₀ S fun u v => res (specPt E δ q) u v h with hV
  have hres : ∀ (u v : Site × Fin M), Integrable fun q : ℝ × ℝ => dbarExt χ k q • res (specPt E δ q) u v h := by
    intro u v
    refine hw.integrable_dbarExt_smul ?_ (B := 1) zero_le_one fun q hq => ?_
    · exact (stronglyMeasurable_res_comp u v (w := specPt E δ) (A := fun _ => h) (continuous_specPt E δ).measurable
        measurable_const).aestronglyMeasurable
    · have h1 := sum_norm_sq_res_le g (hw.specPt_im_ne hq) {u} v
      rw [Finset.sum_singleton, specPt_im, abs_mul, abs_of_pos hw.pos] at h1
      rw [one_div]
      exact le_of_pow_le_pow_left₀ two_ne_zero (inv_nonneg.2 (mul_nonneg hw.pos.le (abs_nonneg _))) h1
  have hcomp : ∀ i : S × Fin M × Fin M, Integrable fun q => (dbarExt χ k q • V q) i := by
    intro i
    refine ((hres (i.1.1, i.2.1) (x₀, i.2.2)).const_mul (√(wt i.1 * (M : ℝ)⁻¹) : ℂ)).congr (ae_of_all _ fun q => ?_)
    change (√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * (dbarExt χ k q • res (specPt E δ q) (i.1.1, i.2.1) (x₀, i.2.2) h) =
      dbarExt χ k q * ((√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * res (specPt E δ q) (i.1.1, i.2.1) (x₀, i.2.2) h)
    rw [smul_eq_mul]
    ring
  have hVi : Integrable fun q => dbarExt χ k q • V q := Integrable.of_eval_piLp hcomp
  have hF : colVec wt x₀ S (fun u v => filterEntry χ E δ k u v h) = (δ / π : ℝ) • ∫ q, dbarExt χ k q • V q := by
    refine PiLp.ext fun i => ?_
    rw [PiLp.smul_apply, eval_integral_piLp hcomp]
    change (√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * filterEntry χ E δ k (i.1.1, i.2.1) (x₀, i.2.2) h =
      (δ / π : ℝ) • ∫ q, dbarExt χ k q *
        ((√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * res (specPt E δ q) (i.1.1, i.2.1) (x₀, i.2.2) h)
    have e : ∀ q : ℝ × ℝ, dbarExt χ k q *
        ((√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * res (specPt E δ q) (i.1.1, i.2.1) (x₀, i.2.2) h) =
        (√(wt i.1 * (M : ℝ)⁻¹) : ℂ) * (dbarExt χ k q • res (specPt E δ q) (i.1.1, i.2.1) (x₀, i.2.2) h) := by
      intro q
      rw [smul_eq_mul]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, filterEntry, mul_smul_comm]
  have hδ : 0 ≤ δ / π := div_nonneg hw.pos.le Real.pi_pos.le
  have e1 : ∑ x ∈ S, wt x * filterMass χ E δ k x₀ x h =
      ‖colVec wt x₀ S (fun u v => filterEntry χ E δ k u v h)‖ ^ 2 :=
    (norm_sq_colVec hwt x₀ S fun u v => filterEntry χ E δ k u v h).symm
  have e2 : ∀ q : ℝ × ℝ, ‖dbarExt χ k q • V q‖ =
      ‖dbarExt χ k q‖ * √(∑ x ∈ S, wt x * mass (specPt E δ q) x₀ x h) := by
    intro q
    have h1 : ‖V q‖ ^ 2 = ∑ x ∈ S, wt x * mass (specPt E δ q) x₀ x h :=
      norm_sq_colVec hwt x₀ S fun u v => res (specPt E δ q) u v h
    rw [norm_smul, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖colVec wt x₀ S (fun u v => filterEntry χ E δ k u v h)‖ ≤ δ / π * ∫ q, ‖dbarExt χ k q • V q‖ := by
    rw [hF, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hδ
  have h3 : ENNReal.ofReal (∫ q, ‖dbarExt χ k q • V q‖) = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (‖dbarExt χ k q‖ *
      √(∑ x ∈ S, wt x * mass (specPt E δ q) x₀ x h)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hVi.norm (ae_of_all _ fun _ => norm_nonneg _)]
    exact lintegral_congr fun q => by rw [e2]
  rw [e1, ← h3, ← ENNReal.ofReal_pow (integral_nonneg fun _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-- The hypothesis of this section: the second moment of the weighted columns of the resolvent. -/
def ResolventMoment (μ : Measure (Mat M)) (wt : Site → ℝ) (x₀ : Site) (a b CR p : ℝ) : Prop :=
  ∀ w : ℂ, w.re ∈ Set.Icc a b → 0 < |w.im| → |w.im| ≤ 1 →
    ∫⁻ A, ∑' x, ENNReal.ofReal (wt x * mass w x₀ x A) ∂μ ≤ ENNReal.ofReal (CR * |w.im| ^ (-p))

/-- The second moment of a finite part of the column of `F(H)`. -/
lemma lintegral_sum_filterMass_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdbar : ∀ (χ : ℝ → ℝ) (K : ℝ), (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
      ∀ q : ℝ × ℝ, ‖dbarExt χ k q‖ ≤ C₀ * K * |q.2| ^ (k + 3))
    (hw : Window χ E δ R a b K k) (hR : 0 ≤ R) (μ : Measure (Mat M)) [SFinite μ]
    (hg : ∀ᵐ A ∂μ, QD.Lib.ResolventLimit.Good A) {wt : Site → ℝ} (hwt : ∀ x, 0 ≤ wt x) (x₀ : Site) {CR p : ℝ}
    (hCR : 0 ≤ CR) (hp : p ≤ 2 * ((k : ℝ) + 3)) (hres : ResolventMoment μ wt x₀ a b CR p)
    (S : Finset Site) :
    ∫⁻ A, ENNReal.ofReal (∑ x ∈ S, wt x * filterMass χ E δ k x₀ x A) ∂μ ≤
      ENNReal.ofReal ((4 * C₀ * R / π) ^ 2 * K ^ 2 * CR * δ ^ (2 - p)) := by
  have hδ := hw.pos
  have hK : 0 ≤ K := (abs_nonneg _).trans (hw.deriv_le 0 (Nat.zero_le _) 0)
  set n : Mat M → ℝ × ℝ → ℝ := fun A q => √(∑ x ∈ S, wt x * mass (specPt E δ q) x₀ x A) with hn
  set aa : ℝ × ℝ → ℝ := fun q => √CR * (δ * |q.2|) ^ (-(p / 2)) with haa
  set g : Mat M → ℝ × ℝ → ℝ≥0∞ := fun A q => ENNReal.ofReal (‖dbarExt χ k q‖ * n A q) with hgdef
  set H : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (‖dbarExt χ k q‖ * aa q) with hHdef
  have hnm : Measurable fun z : Mat M × (ℝ × ℝ) => n z.1 z.2 := by
    refine (Finset.measurable_fun_sum _ fun x _ => ?_).sqrt
    refine Measurable.const_mul (Measurable.const_mul
      (Finset.measurable_fun_sum _ fun o _ => Finset.measurable_fun_sum _ fun o' _ => ?_) _) _
    exact ((stronglyMeasurable_res_comp (x, o) (x₀, o') (w := fun z : Mat M × (ℝ × ℝ) => specPt E δ z.2)
      (A := fun z => z.1) ((continuous_specPt E δ).measurable.comp measurable_snd)
      measurable_fst).measurable.norm.pow_const 2)
  have hdm : Measurable fun q => ‖dbarExt χ k q‖ := (continuous_dbarExt hw.smooth k).measurable.norm
  have hgm : Measurable (Function.uncurry g) := ((hdm.comp measurable_snd).mul hnm).ennreal_ofReal
  have hHm : Measurable H := by
    refine (hdm.mul (Measurable.const_mul ?_ _)).ennreal_ofReal
    exact ((continuous_const.mul (continuous_abs.comp continuous_snd)).measurable :
      Measurable fun q : ℝ × ℝ => δ * |q.2|).pow_const _
  have hsq : ∀ q : ℝ × ℝ, dbarExt χ k q ≠ 0 → 0 < aa q ∨ CR = 0 := by
    intro q hq
    rcases hCR.eq_or_lt with h | h
    · exact Or.inr h.symm
    have h2 := (hw.of_dbarExt_ne_zero hq).2.1
    exact Or.inl (mul_pos (Real.sqrt_pos.2 h) (Real.rpow_pos_of_pos (mul_pos hδ h2) _))
  have hn2 : ∀ q : ℝ × ℝ, dbarExt χ k q ≠ 0 → ∫⁻ A, ENNReal.ofReal (n A q ^ 2) ∂μ ≤ ENNReal.ofReal (aa q ^ 2) := by
    intro q hq
    obtain ⟨-, hq0, hre, him, him1⟩ := hw.of_dbarExt_ne_zero hq
    have h1 := hres (specPt E δ q) hre (him ▸ mul_pos hδ hq0) (him ▸ him1)
    have e : aa q ^ 2 = CR * |(specPt E δ q).im| ^ (-p) := by
      rw [haa, him]
      dsimp only
      rw [mul_pow, Real.sq_sqrt hCR, ← Real.rpow_mul_natCast (mul_nonneg hδ.le (abs_nonneg _))]
      congr 2
      push_cast
      ring
    rw [e]
    refine (lintegral_mono fun A => ?_).trans h1
    have h0 : ∀ x, 0 ≤ wt x * mass (specPt E δ q) x₀ x A := fun x => mul_nonneg (hwt x) (mass_nonneg _ _ _ _)
    rw [hn]
    dsimp only
    rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => h0 x), ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x]
    exact ENNReal.sum_le_tsum S
  have hgg : ∀ q q', ∫⁻ A, g A q * g A q' ∂μ ≤ H q * H q' := by
    intro q q'
    rcases eq_or_ne (dbarExt χ k q) 0 with h | h
    · have e : ∀ A, g A q * g A q' = 0 := fun A => by
        rw [hgdef]
        dsimp only
        rw [h, norm_zero, zero_mul, ENNReal.ofReal_zero, zero_mul]
      rw [lintegral_congr e, lintegral_zero]
      exact zero_le
    rcases eq_or_ne (dbarExt χ k q') 0 with h' | h'
    · have e : ∀ A, g A q * g A q' = 0 := fun A => by
        rw [hgdef]
        dsimp only
        rw [h', norm_zero, zero_mul, ENNReal.ofReal_zero, mul_zero]
      rw [lintegral_congr e, lintegral_zero]
      exact zero_le
    have hcorr : ∫⁻ A, ENNReal.ofReal (n A q * n A q') ∂μ ≤ ENNReal.ofReal (aa q * aa q') := by
      have hn0 : ∀ A q, 0 ≤ n A q := fun _ _ => Real.sqrt_nonneg _
      have hmq : ∀ q, Measurable fun A => ENNReal.ofReal (n A q ^ 2) := fun q =>
        ((hnm.comp (measurable_id.prodMk measurable_const)).pow_const 2).ennreal_ofReal
      rcases hCR.eq_or_lt with hc | hc
      · have hz : ∀ q : ℝ × ℝ, dbarExt χ k q ≠ 0 → ∀ᵐ A ∂μ, n A q = 0 := by
          intro q hq
          have h1 := hn2 q hq
          have ha0 : aa q = 0 := by
            rw [haa]
            dsimp only
            rw [← hc, Real.sqrt_zero, zero_mul]
          rw [ha0, zero_pow two_ne_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
            lintegral_eq_zero_iff (hmq q)] at h1
          filter_upwards [h1] with A hA
          rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hA
          exact sq_eq_zero_iff.1 (le_antisymm hA (sq_nonneg _))
        have e : ∀ᵐ A ∂μ, ENNReal.ofReal (n A q * n A q') = 0 := (hz q h).mono fun A hA => by
          rw [hA, zero_mul, ENNReal.ofReal_zero]
        rw [lintegral_congr_ae e, lintegral_zero]
        exact zero_le
      have haq : 0 < aa q := (hsq q h).resolve_right hc.ne'
      have haq' : 0 < aa q' := (hsq q' h').resolve_right hc.ne'
      have ham : ∀ A, ENNReal.ofReal (n A q * n A q') ≤
          ENNReal.ofReal (aa q' / (2 * aa q)) * ENNReal.ofReal (n A q ^ 2) +
            ENNReal.ofReal (aa q / (2 * aa q')) * ENNReal.ofReal (n A q' ^ 2) := by
        intro A
        rw [← ENNReal.ofReal_mul (div_nonneg haq'.le (mul_nonneg zero_le_two haq.le)),
          ← ENNReal.ofReal_mul (div_nonneg haq.le (mul_nonneg zero_le_two haq'.le)),
          ← ENNReal.ofReal_add (mul_nonneg (div_nonneg haq'.le (mul_nonneg zero_le_two haq.le)) (sq_nonneg _))
            (mul_nonneg (div_nonneg haq.le (mul_nonneg zero_le_two haq'.le)) (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : aa q' / (2 * aa q) * n A q ^ 2 + aa q / (2 * aa q') * n A q' ^ 2 - n A q * n A q' =
            (aa q' * n A q - aa q * n A q') ^ 2 / (2 * aa q * aa q') := by
          field_simp
          ring
        have h0 : 0 ≤ (aa q' * n A q - aa q * n A q') ^ 2 / (2 * aa q * aa q') :=
          div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two haq.le) haq'.le)
        linarith only [e, h0]
      refine (lintegral_mono ham).trans ?_
      rw [lintegral_add_left ((hmq q).const_mul _), lintegral_const_mul _ (hmq q), lintegral_const_mul _ (hmq q')]
      refine (add_le_add (mul_le_mul_right (hn2 q h) _) (mul_le_mul_right (hn2 q' h') _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (div_nonneg haq'.le (mul_nonneg zero_le_two haq.le)),
        ← ENNReal.ofReal_mul (div_nonneg haq.le (mul_nonneg zero_le_two haq'.le)),
        ← ENNReal.ofReal_add (mul_nonneg (div_nonneg haq'.le (mul_nonneg zero_le_two haq.le)) (sq_nonneg _))
          (mul_nonneg (div_nonneg haq.le (mul_nonneg zero_le_two haq'.le)) (sq_nonneg _))]
      congr 1
      field_simp
      ring
    have e : ∀ A, g A q * g A q' =
        ENNReal.ofReal (‖dbarExt χ k q‖ * ‖dbarExt χ k q'‖) * ENNReal.ofReal (n A q * n A q') := by
      intro A
      rw [hgdef]
      dsimp only
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      congr 1
      ring
    have hm : Measurable fun A => ENNReal.ofReal (n A q * n A q') :=
      ((hnm.comp (measurable_id.prodMk measurable_const)).mul
        (hnm.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [lintegral_congr e, lintegral_const_mul _ hm]
    refine (mul_le_mul_right hcorr _).trans_eq ?_
    have haq0 : ∀ q, 0 ≤ aa q := fun q =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_nonneg hδ.le (abs_nonneg _)) _)
    rw [hHdef]
    dsimp only
    rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (haq0 _))]
    congr 1
    ring
  have hH : ∫⁻ q, H q ≤ ENNReal.ofReal (C₀ * K * √CR * δ ^ (-(p / 2)) * (4 * R)) := by
    have hb : ∀ q, H q ≤ (dbarBox R).indicator (fun _ => ENNReal.ofReal (C₀ * K * √CR * δ ^ (-(p / 2)))) q := by
      intro q
      rcases eq_or_ne (dbarExt χ k q) 0 with h | h
      · rw [hHdef]
        dsimp only
        rw [h, norm_zero, zero_mul, ENNReal.ofReal_zero]
        exact zero_le
      obtain ⟨hmem, hq0, -, -, -⟩ := hw.of_dbarExt_ne_zero h
      have hq1 : |q.2| ≤ 1 := by
        by_contra hc
        exact h (dbarExt_eq_zero_of_le (not_le.1 hc).le)
      rw [Set.indicator_of_mem hmem, hHdef]
      refine ENNReal.ofReal_le_ofReal ?_
      have haq0 : 0 ≤ aa q :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_nonneg hδ.le (abs_nonneg _)) _)
      refine (mul_le_mul_of_nonneg_right (hdbar χ K hw.deriv_le q) haq0).trans ?_
      have e : C₀ * K * |q.2| ^ (k + 3) * aa q =
          C₀ * K * √CR * δ ^ (-(p / 2)) * (|q.2| ^ (((k + 3 : ℕ) : ℝ) + -(p / 2))) := by
        rw [haa]
        dsimp only
        rw [Real.mul_rpow hδ.le (abs_nonneg _), Real.rpow_add hq0, Real.rpow_natCast]
        ring
      rw [e]
      refine mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hK) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hδ.le _)) (Real.rpow_le_one (abs_nonneg _) hq1 ?_)
      push_cast
      linarith only [hp]
    refine (lintegral_mono hb).trans_eq ?_
    have hc0 : 0 ≤ C₀ * K * √CR * δ ^ (-(p / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₀ hK) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hδ.le _)
    rw [lintegral_indicator_const (measurableSet_dbarBox R), volume_dbarBox R hR, ← ENNReal.ofReal_mul hc0]
  have hM := lintegral_sq_lintegral_le μ volume g hgm H hHm hgg
  have hstep : ∀ᵐ A ∂μ, ENNReal.ofReal (∑ x ∈ S, wt x * filterMass χ E δ k x₀ x A) ≤
      ENNReal.ofReal ((δ / π) ^ 2) * (∫⁻ q, g A q) ^ 2 := hg.mono fun A hA => sum_filterMass_le_sq hw hA hwt x₀ S
  refine (lintegral_mono_ae hstep).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hM.trans (pow_le_pow_left' hH 2)) _).trans_eq ?_
  have hc0 : 0 ≤ C₀ * K * √CR * δ ^ (-(p / 2)) * (4 * R) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hK) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hδ.le _))
      (mul_nonneg zero_le_four hR)
  rw [← ENNReal.ofReal_pow hc0, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have e1 : (δ ^ (-(p / 2))) ^ 2 = δ ^ (-p) := by
    rw [← Real.rpow_mul_natCast hδ.le]
    congr 1
    push_cast
    ring
  have e2 : δ ^ 2 * δ ^ (-p) = δ ^ (2 - p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδ]
    congr 1
  rw [← e2, ← e1]
  have hs : √CR ^ 2 = CR := Real.sq_sqrt hCR
  calc (δ / π) ^ 2 * (C₀ * K * √CR * δ ^ (-(p / 2)) * (4 * R)) ^ 2
      = (4 * C₀ * R / π) ^ 2 * K ^ 2 * √CR ^ 2 * (δ ^ 2 * (δ ^ (-(p / 2))) ^ 2) := by ring
    _ = _ := by rw [hs]

/-- **The second moment of the columns of `F(H)`** (20.5), before the passage to the operator. -/
lemma lintegral_tsum_filterMass_le (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : ℕ) (μ : Measure (Mat M)) [SFinite μ], (∀ᵐ A ∂μ, QD.Lib.ResolventLimit.Good A) →
    ∀ (wt : Site → ℝ), (∀ x, 0 ≤ wt x) → ∀ (x₀ : Site) (a b CR p : ℝ), 0 ≤ CR → p ≤ 2 * ((k : ℝ) + 3) →
    ResolventMoment μ wt x₀ a b CR p → ∀ (χ : ℝ → ℝ) (E δ K : ℝ), Window χ E δ R a b K k →
    ∫⁻ A, ∑' x, ENNReal.ofReal (wt x * filterMass χ E δ k x₀ x A) ∂μ ≤
      ENNReal.ofReal (C * K ^ 2 * CR * δ ^ (2 - p)) := by
  obtain ⟨C₀, hC₀, hdbar⟩ := norm_dbarExt_le k
  refine ⟨(4 * C₀ * R / π) ^ 2, sq_nonneg _,
    fun M μ _ hg wt hwt x₀ a b CR p hCR hp hres χ E δ K hw => ?_⟩
  have hm : ∀ x, Measurable fun A : Mat M => ENNReal.ofReal (wt x * filterMass χ E δ k x₀ x A) := fun x =>
    ((measurable_filterMass hw.smooth x₀ x).const_mul _).ennreal_ofReal
  rw [lintegral_tsum fun x => (hm x).aemeasurable]
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  rw [← lintegral_finsetSum S fun x _ => hm x]
  refine le_of_eq_of_le (lintegral_congr fun A => ?_)
    (lintegral_sum_filterMass_le hC₀ hdbar hw hR μ hg hwt x₀ hCR hp hres S)
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hwt x) (filterMass_nonneg _ _ _)).symm

/-- For a calculus `Φ` of `H`, `‖F(H)_{x x₀}‖²_HS` is read from the matrix. -/
lemma hsNorm_sq_filter {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hw : Window χ E δ R a b K k) (hM : 0 < M) (x₀ x : Site) :
    hsNorm (siteBlock M (Φ (filterFn χ E δ)) x x₀) ^ 2 = (M : ℝ) * filterMass χ E δ k x₀ x h := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), filterMass,
    mul_inv_cancel_left₀ hM']
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
  change ‖⟪basisVec x o, Φ (filterFn χ E δ) (basisVec x₀ o')⟫_ℂ‖ ^ 2 = _
  rw [filterEntry_eq g hΦ hw (x, o) (x₀, o')]

end QD.IncrementsColumns
