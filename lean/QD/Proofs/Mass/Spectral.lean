module

public import QD.Lib.ResolventLimit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Spectral measures of the lattice operator as measurable functions of the matrix

On the good matrices the spectral measure of `e_a + κ e_b` is determined by the resolvent entries (Stieltjes inversion with the
Poisson kernel), hence does not depend on the calculus and is a measurable function of the matrix. The paper leaves this implicit.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QD.Mass

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The height `1/(n+1)`. -/
noncomputable def height (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

lemma height_pos (n : ℕ) : 0 < height n :=
  Nat.one_div_pos_of_nat

lemma tendsto_height : Tendsto height atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The point `s + i η`. -/
noncomputable def uhp (s η : ℝ) : ℂ :=
  (s : ℂ) + (η : ℂ) * Complex.I

lemma uhp_im (s η : ℝ) : (uhp s η).im = η := by
  simp [uhp]

/-- The imaginary part of the Stieltjes kernel is the Poisson kernel. -/
lemma im_inv_sub_uhp (l s η : ℝ) : (((l : ℂ) - uhp s η)⁻¹).im = η / ((l - s) ^ 2 + η ^ 2) := by
  rw [Complex.inv_im]
  simp [uhp, Complex.normSq_apply, sq]

lemma norm_inv_sub_uhp_le (l s : ℝ) {η : ℝ} (hη : 0 < η) : ‖((l : ℂ) - uhp s η)⁻¹‖ ≤ η⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hη ?_
  have h := Complex.abs_im_le_norm ((l : ℂ) - uhp s η)
  simpa [uhp, abs_of_pos hη] using h

lemma measurable_inv_sub (z : ℂ) : Measurable fun l : ℝ => ((l : ℂ) - z)⁻¹ :=
  (Complex.measurable_ofReal.sub_const z).inv

/-- Rescaling the Poisson kernel about its centre. -/
lemma integral_mul_poisson (f : ℝ → ℝ) (l : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ s, f s * (η / ((l - s) ^ 2 + η ^ 2)) = ∫ t, f (l + η * t) * (1 + t ^ 2)⁻¹ := by
  set g : ℝ → ℝ := fun s => f s * (η / ((l - s) ^ 2 + η ^ 2)) with hg
  have h1 : ∫ t, g (l + η * t) = η⁻¹ * ∫ s, g s := by
    have h := Measure.integral_comp_mul_left (fun u => g (l + u)) η
    rw [integral_add_left_eq_self g l, abs_of_pos (inv_pos.2 hη), smul_eq_mul] at h
    exact h
  have h2 : ∀ t, g (l + η * t) = η⁻¹ * (f (l + η * t) * (1 + t ^ 2)⁻¹) := by
    intro t
    have h3 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have h4 : (l - (l + η * t)) ^ 2 + η ^ 2 = η ^ 2 * (1 + t ^ 2) := by ring
    rw [hg]
    dsimp only
    rw [h4]
    field_simp
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  exact (mul_left_cancel₀ (inv_ne_zero hη.ne') h1).symm

/-- **The Poisson approximation**: the smoothed pairings of a finite measure converge. -/
lemma tendsto_integral_poisson (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ s, f s * (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂μ).im) atTop (𝓝 (Real.pi * ∫ l, f l ∂μ)) := by
  have hinner : ∀ n s, f s * (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂μ).im =
      ∫ l, f s * (height n / ((l - s) ^ 2 + height n ^ 2)) ∂μ := by
    intro n s
    have hint : Integrable (fun l : ℝ => ((l : ℂ) - uhp s (height n))⁻¹) μ :=
      .of_bound (measurable_inv_sub _).aestronglyMeasurable _
        (ae_of_all _ fun l => norm_inv_sub_uhp_le l s (height_pos n))
    have h : (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂μ).im = ∫ l, (((l : ℂ) - uhp s (height n))⁻¹).im ∂μ :=
      (integral_im hint).symm
    rw [h, ← integral_const_mul]
    simp only [im_inv_sub_uhp]
  have hker : ∀ n (l s : ℝ), ‖f s * (height n / ((l - s) ^ 2 + height n ^ 2))‖ ≤ ‖f s‖ * (height n)⁻¹ := by
    intro n l s
    have hη := height_pos n
    have h1 : 0 < (l - s) ^ 2 + height n ^ 2 := by positivity
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg hη.le h1.le)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ hη, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hswap : ∀ n, ∫ s, f s * (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂μ).im =
      ∫ l, ∫ t, f (l + height n * t) * (1 + t ^ 2)⁻¹ ∂volume ∂μ := by
    intro n
    simp only [hinner]
    have hprod : Integrable (Function.uncurry fun s l => f s * (height n / ((l - s) ^ 2 + height n ^ 2)))
        (volume.prod μ) := by
      refine Integrable.mono' (g := fun p : ℝ × ℝ => ‖f p.1‖ * (height n)⁻¹)
        ((hi.norm.mul_const _).comp_fst μ) ?_ (ae_of_all _ fun p => hker n p.2 p.1)
      exact ((hf.measurable.comp measurable_fst).mul (measurable_const.div
        (((measurable_snd.sub measurable_fst).pow_const 2).add_const _))).aestronglyMeasurable
    rw [integral_integral_swap hprod]
    exact integral_congr_ae (ae_of_all _ fun l => integral_mul_poisson f l (height_pos n))
  simp only [hswap]
  rw [← integral_const_mul]
  have hlim : ∀ l : ℝ, Tendsto (fun n => ∫ t, f (l + height n * t) * (1 + t ^ 2)⁻¹) atTop (𝓝 (Real.pi * f l)) := by
    intro l
    have e : Real.pi * f l = ∫ t, f l * (1 + t ^ 2)⁻¹ := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun t => C * (1 + t ^ 2)⁻¹) (fun n => ?_)
      (integrable_inv_one_add_sq.const_mul C) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · exact ((hf.measurable.comp ((measurable_id.const_mul _).const_add _)).mul
        ((measurable_id.pow_const 2).const_add 1).inv).aestronglyMeasurable
    · have h0 : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hC _) h0
    · have h : Tendsto (fun n => l + height n * t) atTop (𝓝 l) := by
        simpa using (tendsto_height.mul_const t).const_add l
      exact ((hf.tendsto l).comp h).mul_const _
  refine tendsto_integral_of_dominated_convergence (fun _ => C * Real.pi) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun l => ?_) (ae_of_all _ hlim)
  · have h : StronglyMeasurable (Function.uncurry fun l t : ℝ => f (l + height n * t) * (1 + t ^ 2)⁻¹) :=
      ((hf.measurable.comp (measurable_fst.add (measurable_snd.const_mul _))).mul
        ((measurable_snd.pow_const 2).const_add 1).inv).stronglyMeasurable
    exact h.integral_prod_right.aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ fun t => ?_)).trans_eq ?_
    · have h0 : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hC _) h0
    · rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- **Stieltjes uniqueness** for finite measures on `ℝ`. -/
lemma measure_eq_of_stieltjes {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, z.im ≠ 0 → ∫ l, ((l : ℂ) - z)⁻¹ ∂μ = ∫ l, ((l : ℂ) - z)⁻¹ ∂ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf : Continuous f := f.continuous
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous hf
  have hi : Integrable f := hf.integrable_of_hasCompactSupport f.hasCompactSupport
  have h1 := tendsto_integral_poisson μ hf hi hC
  have h2 := tendsto_integral_poisson ν hf hi hC
  have e : (fun n => ∫ s, f s * (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂μ).im) =
      fun n => ∫ s, f s * (∫ l, ((l : ℂ) - uhp s (height n))⁻¹ ∂ν).im := by
    funext n
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change f s * _ = f s * _
    rw [h _ (by rw [uhp_im]; exact (height_pos n).ne')]
  rw [e] at h1
  exact mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique h1 h2)

/-- The vector `e_a + κ e_b`. -/
noncomputable def psi (a b : Site × Fin M) (κ : ℂ) : Hil M :=
  basisVec a.1 a.2 + κ • basisVec b.1 b.2

/-- The quadratic form of the resolvent at `psi a b κ`, as a function of the matrix alone. -/
noncomputable def quadRes (a b : Site × Fin M) (κ z : ℂ) (h : Mat M) : ℂ :=
  res z a a h + κ * res z a b h + conj κ * res z b a h + conj κ * κ * res z b b h

lemma quadRes_eq {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {z : ℂ} (hz : z.im ≠ 0) (a b : Site × Fin M) (κ : ℂ) :
    ⟪psi a b κ, Φ (fun s => ((s : ℂ) - z)⁻¹) (psi a b κ)⟫_ℂ = quadRes a b κ z h := by
  simp only [quadRes, res_eq g hΦ hz, psi, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  ring

/-- The spectral measure of `ψ` for the operator of a good matrix (zero off the good matrices). -/
noncomputable def specMeas (ψ : Hil M) (h : Mat M) : Measure ℝ :=
  open Classical in
  if g : QD.Lib.ResolventLimit.Good h then Classical.choose ((Classical.choose_spec g.exists_calculus).2 ψ) else 0

instance isFiniteMeasure_specMeas (ψ : Hil M) (h : Mat M) : IsFiniteMeasure (specMeas ψ h) := by
  unfold specMeas
  split_ifs with g
  · exact (Classical.choose_spec ((Classical.choose_spec g.exists_calculus).2 ψ)).1.1
  · infer_instance

/-- **The spectral measure does not depend on the calculus** (at the vectors `e_a + κ e_b`). -/
lemma inner_calculus_eq_integral {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (a b : Site × Fin M) (κ : ℂ) {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) :
    ⟪psi a b κ, Φ f (psi a b κ)⟫_ℂ = ∫ s, f s ∂(specMeas (psi a b κ) h) := by
  obtain ⟨μ, hμ, hμf⟩ := hΦ.2 (psi a b κ)
  have hΦ0 := Classical.choose_spec g.exists_calculus
  have hsp := Classical.choose_spec (hΦ0.2 (psi a b κ))
  have e : specMeas (psi a b κ) h = Classical.choose (hΦ0.2 (psi a b κ)) := dite_eq_left g
  have : IsFiniteMeasure μ := hμ.1
  have : IsFiniteMeasure (Classical.choose (hΦ0.2 (psi a b κ))) := hsp.1.1
  have hμσ : μ = specMeas (psi a b κ) h := by
    rw [e]
    refine measure_eq_of_stieltjes fun z hz => ?_
    have hb' : ∃ C : ℝ, ∀ l : ℝ, ‖((l : ℂ) - z)⁻¹‖ ≤ C := by
      refine ⟨|z.im|⁻¹, fun l => ?_⟩
      rw [norm_inv]
      refine inv_anti₀ (abs_pos.2 hz) ?_
      simpa using Complex.abs_im_le_norm ((l : ℂ) - z)
    rw [← hμf _ (measurable_inv_sub z) hb', ← hsp.2 _ (measurable_inv_sub z) hb', quadRes_eq g hΦ hz,
      quadRes_eq g hΦ0 hz]
  rw [hμf f hf hb, hμσ]

lemma integral_inv_specMeas {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (a b : Site × Fin M) (κ : ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ l, ((l : ℂ) - z)⁻¹ ∂(specMeas (psi a b κ) h) = quadRes a b κ z h := by
  have hΦ := Classical.choose_spec g.exists_calculus
  have hb : ∃ C : ℝ, ∀ l : ℝ, ‖((l : ℂ) - z)⁻¹‖ ≤ C := by
    refine ⟨|z.im|⁻¹, fun l => ?_⟩
    rw [norm_inv]
    refine inv_anti₀ (abs_pos.2 hz) ?_
    simpa using Complex.abs_im_le_norm ((l : ℂ) - z)
  rw [← inner_calculus_eq_integral g hΦ a b κ (measurable_inv_sub z) hb, quadRes_eq g hΦ hz]

/-- The resolvent entries are jointly measurable in the matrix and the energy. -/
lemma measurable_res_uhp {η : ℝ} (hη : η ≠ 0) (a b : Site × Fin M) :
    Measurable fun p : Mat M × ℝ => res (uhp p.2 η) a b p.1 := by
  have hz : ∀ s, (uhp s η).im ≠ 0 := fun s => by rwa [uhp_im]
  have htr : ∀ k, Measurable fun p : Mat M × ℝ => truncRes (uhp p.2 η) a b k p.1 := by
    intro k
    classical
    by_cases hk : a ∈ QD.Lib.LatticeSelfAdjoint.ball M k ∧ b ∈ QD.Lib.LatticeSelfAdjoint.ball M k
    · have hF : Measurable fun p : Mat M × ℝ => trunc p.1 k - uhp p.2 η •
          (1 : Matrix (QD.Lib.LatticeSelfAdjoint.ball M k) (QD.Lib.LatticeSelfAdjoint.ball M k) ℂ) := by
        refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
        have h1 : Measurable fun p : Mat M × ℝ => p.1 i.1 j.1 :=
          QD.Lib.MeasurableFrame.measurable_entry measurable_fst i.1 j.1
        have h2 : Measurable fun p : Mat M × ℝ => uhp p.2 η :=
          (Complex.measurable_ofReal.comp measurable_snd).add_const _
        exact h1.sub (h2.mul_const _)
      have e : (fun p : Mat M × ℝ => truncRes (uhp p.2 η) a b k p.1) = fun p =>
          if p ∈ Prod.fst ⁻¹' {h : Mat M | QD.Lib.ResolventLimit.Good h} then
            (trunc p.1 k - uhp p.2 η •
              (1 : Matrix (QD.Lib.LatticeSelfAdjoint.ball M k) (QD.Lib.LatticeSelfAdjoint.ball M k) ℂ))⁻¹
              ⟨a, hk.1⟩ ⟨b, hk.2⟩ else 0 := by
        funext p
        by_cases hg : QD.Lib.ResolventLimit.Good p.1
        · rw [truncRes, dite_eq_left ⟨hg, hk⟩, ite_eq_left (show p ∈ Prod.fst ⁻¹' {h : Mat M | QD.Lib.ResolventLimit.Good h} from hg)]
        · rw [truncRes, dite_eq_right (fun c => hg c.1),
            ite_eq_right (show p ∉ Prod.fst ⁻¹' {h : Mat M | QD.Lib.ResolventLimit.Good h} from hg)]
      rw [e]
      exact Measurable.ite (measurable_fst measurableSet_good)
        (QD.Lib.MeasurableFrame.measurable_entry (QD.Lib.MeasurableFrame.measurable_inv hF) _ _) measurable_const
    · have e : (fun p : Mat M × ℝ => truncRes (uhp p.2 η) a b k p.1) = fun _ => 0 :=
        funext fun p => dite_eq_right fun c => hk c.2
      rw [e]
      exact measurable_const
  have key : ∀ p : Mat M × ℝ,
      Tendsto (fun k => truncRes (uhp p.2 η) a b k p.1) atTop (𝓝 (res (uhp p.2 η) a b p.1)) := by
    intro p
    by_cases g : QD.Lib.ResolventLimit.Good p.1
    · obtain ⟨Φ, hΦ⟩ := g.exists_calculus
      rw [res_eq g hΦ (hz _)]
      exact tendsto_truncRes g hΦ (hz _) a b
    · have e : (fun k => truncRes (uhp p.2 η) a b k p.1) = fun _ => (0 : ℂ) :=
        funext fun k => dite_eq_right fun c => g c.1
      rw [res, e, tendsto_const_nhds.limUnder_eq]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable htr (tendsto_pi_nhds.2 key)

lemma measurable_quadRes_uhp {η : ℝ} (hη : η ≠ 0) (a b : Site × Fin M) (κ : ℂ) :
    Measurable fun p : Mat M × ℝ => quadRes a b κ (uhp p.2 η) p.1 :=
  (((measurable_res_uhp hη a a).add ((measurable_res_uhp hη a b).const_mul _)).add
    ((measurable_res_uhp hη b a).const_mul _)).add ((measurable_res_uhp hη b b).const_mul _)

/-- Pairings of the spectral measure with integrable continuous functions are measurable in the matrix. -/
lemma measurable_integral_specMeas (a b : Site × Fin M) (κ : ℂ) {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Measurable fun h => ∫ l, f l ∂(specMeas (psi a b κ) h) := by
  classical
  set F : ℕ → Mat M → ℝ := fun n h => ∫ s, f s * (quadRes a b κ (uhp s (height n)) h).im with hF
  have hFm : ∀ n, Measurable (F n) := by
    intro n
    have h : StronglyMeasurable
        (Function.uncurry fun (h : Mat M) (s : ℝ) => f s * (quadRes a b κ (uhp s (height n)) h).im) :=
      ((hf.measurable.comp measurable_snd).mul (Complex.measurable_im.comp
        (measurable_quadRes_uhp (height_pos n).ne' a b κ))).stronglyMeasurable
    exact h.integral_prod_right.measurable
  have key : ∀ h : Mat M, Tendsto (fun n => if QD.Lib.ResolventLimit.Good h then Real.pi⁻¹ * F n h else 0) atTop
      (𝓝 (∫ l, f l ∂(specMeas (psi a b κ) h))) := by
    intro h
    by_cases g : QD.Lib.ResolventLimit.Good h
    · simp only [ite_eq_left g]
      have h1 := (tendsto_integral_poisson (specMeas (psi a b κ) h) hf hi hC).const_mul Real.pi⁻¹
      rw [inv_mul_cancel_left₀ Real.pi_ne_zero] at h1
      refine h1.congr fun n => ?_
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      change f s * _ = f s * _
      rw [integral_inv_specMeas g a b κ (by rw [uhp_im]; exact (height_pos n).ne')]
    · have e : specMeas (psi a b κ) h = 0 := dite_eq_right g
      simp only [ite_eq_right g, e, integral_zero_measure]
      exact tendsto_const_nhds
  refine measurable_of_tendsto_metrizable (f := fun n h => if QD.Lib.ResolventLimit.Good h then Real.pi⁻¹ * F n h else 0) (fun n => ?_)
    (tendsto_pi_nhds.2 key)
  exact Measurable.ite measurableSet_good ((hFm n).const_mul _) measurable_const

/-- **The spectral measure is a measurable function of the matrix.** -/
lemma measurable_specMeas (a b : Site × Fin M) (κ : ℂ) : Measurable fun h => specMeas (psi a b κ) h := by
  have hIcc : ∀ u v : ℝ, Measurable fun h => specMeas (psi a b κ) h (Set.Icc u v) := by
    intro u v
    set δ : ℕ → ℝ := height with hδ
    have hδ0 : ∀ n, 0 < δ n := height_pos
    set f : ℕ → ℝ → ℝ := fun n x => (thickenedIndicator (hδ0 n) (Set.Icc u v) x : ℝ) with hf
    have hfc : ∀ n, Continuous (f n) := fun n =>
      NNReal.continuous_coe.comp (thickenedIndicator (hδ0 n) (Set.Icc u v)).continuous
    have hf1 : ∀ n x, ‖f n x‖ ≤ 1 := fun n x => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ0 n) (Set.Icc u v) x
    have hfi : ∀ n, Integrable (f n) := by
      intro n
      refine (hfc n).integrable_of_hasCompactSupport (HasCompactSupport.intro
        (K := Set.Icc (u - δ n) (v + δ n)) isCompact_Icc fun x hx => ?_)
      have h : x ∉ Metric.thickening (δ n) (Set.Icc u v) := by
        intro hmem
        obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hmem
        rw [Real.dist_eq, abs_lt] at hxy
        exact hx ⟨by linarith only [hy.1, hxy.1], by linarith only [hy.2, hxy.2]⟩
      rw [hf]
      simp [thickenedIndicator_zero (hδ0 n) (Set.Icc u v) h]
    have hm : ∀ n, Measurable fun h => ENNReal.ofReal (∫ l, f n l ∂(specMeas (psi a b κ) h)) := fun n =>
      (measurable_integral_specMeas a b κ (hfc n) (hfi n) (hf1 n)).ennreal_ofReal
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun h => ?_)
    have ht := tendsto_lintegral_thickenedIndicator_of_isClosed (specMeas (psi a b κ) h)
      (isClosed_Icc : IsClosed (Set.Icc u v)) hδ0 tendsto_height
    refine ht.congr fun n => ?_
    have hint : Integrable (f n) (specMeas (psi a b κ) h) :=
      .of_bound (hfc n).aestronglyMeasurable 1 (ae_of_all _ (hf1 n))
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => NNReal.coe_nonneg _)]
    exact lintegral_congr fun x => (ENNReal.ofReal_coe_nnreal).symm
  have huniv : Measurable fun h => specMeas (psi a b κ) h Set.univ := by
    have e : ∀ h : Mat M, specMeas (psi a b κ) h Set.univ =
        ⨆ k : ℕ, specMeas (psi a b κ) h (Set.Icc (-(k : ℝ)) k) := by
      intro h
      have hmono : Monotone fun k : ℕ => Set.Icc (-(k : ℝ)) k := fun i j hij =>
        Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij)
      rw [← hmono.measure_iUnion]
      congr 1
      refine (Set.eq_univ_of_forall fun x => ?_).symm
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      exact Set.mem_iUnion.2 ⟨k, abs_le.1 hk⟩
    simp only [e]
    exact Measurable.iSup fun k => hIcc _ _
  refine Measurable.measure_of_isPiSystem (S := {S : Set ℝ | ∃ l u, l ≤ u ∧ Set.Icc l u = S})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)) (isPiSystem_Icc id id) ?_ huniv
  rintro S ⟨u, v, -, rfl⟩
  exact hIcc u v

end QD.Mass
