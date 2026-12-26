module

public import QD.Proofs.ItoIntegralExists.UniqueChar

/-!
# The real Itô integral: uniqueness, invariance, linearity and stopping

From the existence (`isItoIntegralReal_Yint`) and the uniqueness (`eq_Yint`) of the characterized integral: invariance under
indistinguishable changes of the integral and almost everywhere changes of the integrand, linearity
(`Yint (a b + a' b') = a Yint b + a' Yint b'`) and stopping (`Yint (b 1_{[0,τ]}) = (Yint b)^τ`), both proved on the localizing times,
where the glued integrals are `H²` integrals.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem ae_tpm_of_ae [SFinite P] {p : ℝ × Ω → Prop} {S : Set ℝ} (h : ∀ᵐ ω ∂P, ∀ s, p (s, ω)) :
    ∀ᵐ q ∂(tpm P S), p q := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := Set.univ ×ˢ {ω | ¬ ∀ s, p (s, ω)})
    (fun q hq ↦ ⟨Set.mem_univ _, fun h' ↦ hq (h' q.1)⟩) ?_
  rw [tpm, Measure.prod_prod, h, mul_zero]

theorem indist_of_local {Z Z' : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ρ n ω) atTop (𝓝 ⊤))
    (h : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω = Z' (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω := by
  filter_upwards [ae_all_iff.mpr h, hρ] with ω hω hlim t
  obtain ⟨k, hk⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hlim t).exists
  have e : min (t : WithTop ℝ≥0) (ρ k ω) = t := min_eq_left hk.le
  have := hω k t
  rwa [e, untopA_coe] at this

theorem untopA_min_assoc (t : ℝ≥0) (x y : WithTop ℝ≥0) :
    (min (((min (t : WithTop ℝ≥0) x).untopA : ℝ≥0) : WithTop ℝ≥0) y).untopA = (min (t : WithTop ℝ≥0) (min x y)).untopA := by
  rw [coe_untopA_min, min_assoc]

theorem intervalIntegrable_sq_of_le {f g : ℝ → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) (hg : Measurable g)
    (hle : ∀ s, g s ^ 2 ≤ f s) : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 t := by
  refine hf.mono_fun (hg.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g s))]
  exact (hle s).trans (le_abs_self _)

variable [Fintype κ]

/-! ### Invariance -/

theorem charR_congr_I {b : κ → ℝ≥0 → Ω → ℝ} {I I' : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegralReal P ℱ W b I)
    (hI'a : StronglyAdapted ℱ I') (h : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω) : IsItoIntegralReal P ℱ W b I' := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hI
  refine ⟨h1, h2, hI'a, ?_, clm_congr h5 h, clm_congr h6 ?_, fun i ↦ clm_congr (h7 i) ?_⟩
  · filter_upwards [h4, h] with ω e0 e
    rw [← e 0, e0]
  · filter_upwards [h] with ω e t
    rw [e t]
  · filter_upwards [h] with ω e t
    rw [e t]

theorem charR_congr_b {b b' : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegralReal P ℱ W b' I)
    (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    (hae : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → b i s.toNNReal ω = b' i s.toNNReal ω) :
    IsItoIntegralReal P ℱ W b I := by
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := hI
  refine ⟨hb, hint, h3, h4, h5, clm_congr h6 ?_, fun i ↦ clm_congr (h7 i) ?_⟩
  · filter_upwards [hae] with ω e t
    simp only [timeIntegral_zero_eq]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr e] with s hs hmem
    have h0 : 0 ≤ s := by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hmem
      exact hmem.1.le
    simp only [fun i ↦ hs i h0]
  · filter_upwards [hae] with ω e t
    simp only [timeIntegral_zero_eq]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [e i] with s hs hmem
    have h0 : 0 ≤ s := by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hmem
      exact hmem.1.le
    rw [hs h0]

/-- Uniqueness of the real integral. -/
theorem charR_unique (hW : IsBrownianFamily P ℱ W) {b : κ → ℝ≥0 → Ω → ℝ} {I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegralReal P ℱ W b I) (hI' : IsItoIntegralReal P ℱ W b I') : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω := by
  filter_upwards [eq_Yint hW hI.1 hI.2.1 hI, eq_Yint hW hI.1 hI.2.1 hI'] with ω h1 h2 t
  rw [h1 t, h2 t]

/-! ### Linearity -/

omit [Fintype κ] in
theorem good_lin {b b' : κ → ℝ≥0 → Ω → ℝ} (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hb' : ∀ i, IsStronglyProgressive ℱ (b' i)) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    (hg' : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b' i s.toNNReal ω ^ 2) volume 0 t) (a a' : ℝ) :
    ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ (a * b i s.toNNReal ω + a' * b' i s.toNNReal ω) ^ 2) volume 0 t := by
  intro i t
  refine intervalIntegrable_sq_of_le (((hg i t).const_mul (2 * a ^ 2)).add ((hg' i t).const_mul (2 * a' ^ 2)))
    (((measurable_section (hb i) ω).const_mul a).add ((measurable_section (hb' i) ω).const_mul a')) fun s ↦ ?_
  have := sq_nonneg (a * b i s.toNNReal ω - a' * b' i s.toNNReal ω)
  nlinarith [this]

theorem Yint_lin (hW : IsBrownianFamily P ℱ W) {b b' : κ → ℝ≥0 → Ω → ℝ} (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hb' : ∀ i, IsStronglyProgressive ℱ (b' i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    (hint' : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b' i s.toNNReal ω ^ 2) volume 0 t) (a a' : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, Yint hW (fun i ↦ progressive_lin (hb i) (hb' i) a a') t ω =
      a * Yint hW hb t ω + a' * Yint hW hb' t ω := by
  have := bm_prob hW
  set c : κ → ℝ≥0 → Ω → ℝ := fun i t ω ↦ a * b i t ω + a' * b' i t ω with hcdef
  have hc : ∀ i, IsStronglyProgressive ℱ (c i) := fun i ↦ progressive_lin (hb i) (hb' i) a a'
  have hintc : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ c i s.toNNReal ω ^ 2) volume 0 t := by
    filter_upwards [hint, hint'] with ω h1 h2 using good_lin hb hb' h1 h2 a a'
  have hθb := isLocalizingSequence_theta hb hint
  have hθb' := isLocalizingSequence_theta hb' hint'
  have hθc := isLocalizingSequence_theta hc hintc
  refine indist_of_local (ρ := fun n ω ↦ min (theta b n ω) (min (theta b' n ω) (theta c n ω)))
    (hθb.min (hθb'.min hθc)).tendsto_top fun n ↦ ?_
  set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (theta b n ω) (min (theta b' n ω) (theta c n ω)) with hρdef
  have hρ : IsStoppingTime ℱ ρ :=
    (hθb.isStoppingTime n).min ((hθb'.isStoppingTime n).min (hθc.isStoppingTime n))
  have l1 : ∀ ω, ρ ω ≤ theta b n ω := fun ω ↦ min_le_left _ _
  have l2 : ∀ ω, ρ ω ≤ theta b' n ω := fun ω ↦ (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ∀ ω, ρ ω ≤ theta c n ω := fun ω ↦ (min_le_right _ _).trans (min_le_right _ _)
  have f1 : IsH2 ℱ P (stopF ρ (trunc b)) ((n : ℝ≥0) + 1) := by
    rw [← stopF_gloc_of_le l1]; exact IsH2.stop (isH2_gloc hW hb n) hρ
  have f2 : IsH2 ℱ P (stopF ρ (trunc b')) ((n : ℝ≥0) + 1) := by
    rw [← stopF_gloc_of_le l2]; exact IsH2.stop (isH2_gloc hW hb' n) hρ
  have f3 : IsH2 ℱ P (stopF ρ (trunc c)) ((n : ℝ≥0) + 1) := by
    rw [← stopF_gloc_of_le l3]; exact IsH2.stop (isH2_gloc hW hc n) hρ
  obtain ⟨J1, hJ1⟩ := exists_isH2Int hW f1
  obtain ⟨J2, hJ2⟩ := exists_isH2Int hW f2
  obtain ⟨J3, hJ3⟩ := exists_isH2Int hW f3
  have hL := (IsH2Int.lin hW hJ1 hJ2 f1 f2 a a').congr_integrand (g := stopF ρ (trunc c)) (by
    refine ae_tpm_of_ae ?_
    filter_upwards [hint, hint', hintc] with ω g1 g2 g3 s
    simp only [vecOf]
    congr 1
    funext i
    simp only [stopF, Set.indicator_apply, Set.mem_ofPred_eq, trunc_eq_of_good g1, trunc_eq_of_good g2,
      trunc_eq_of_good g3]
    simp only [hcdef]
    split_ifs <;> ring)
  filter_upwards [IsH2Int.unique hJ3 hL f3, Yint_stop_gen hW hb hint hρ l1 hJ1, Yint_stop_gen hW hb' hint' hρ l2 hJ2,
    Yint_stop_gen hW hc hintc hρ l3 hJ3] with ω e e1 e2 e3 t
  have h1 := e1 t
  have h2 := e2 t
  have h3 := e3 t
  simp only [stoppedProcess] at h1 h2 h3
  rw [h1, h2, h3, e t]

/-- Linearity of the real integral. -/
theorem charR_lin (hW : IsBrownianFamily P ℱ W) {b b' : κ → ℝ≥0 → Ω → ℝ} {I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegralReal P ℱ W b I) (hI' : IsItoIntegralReal P ℱ W b' I') (a a' : ℝ) :
    IsItoIntegralReal P ℱ W (fun i t ω ↦ a * b i t ω + a' * b' i t ω) (fun t ω ↦ a * I t ω + a' * I' t ω) := by
  have hc : ∀ i, IsStronglyProgressive ℱ fun t ω ↦ a * b i t ω + a' * b' i t ω := fun i ↦
    progressive_lin (hI.1 i) (hI'.1 i) a a'
  have hintc : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ (a * b i s.toNNReal ω + a' * b' i s.toNNReal ω) ^ 2) volume 0 t := by
    filter_upwards [hI.2.1, hI'.2.1] with ω h1 h2 using good_lin hI.1 hI'.1 h1 h2 a a'
  refine charR_congr_I (isItoIntegralReal_Yint hW hc hintc)
    (fun t ↦ ((hI.2.2.1 t).const_mul a).add ((hI'.2.2.1 t).const_mul a')) ?_
  filter_upwards [Yint_lin hW hI.1 hI'.1 hI.2.1 hI'.2.1 a a', eq_Yint hW hI.1 hI.2.1 hI,
    eq_Yint hW hI'.1 hI'.2.1 hI'] with ω e1 e2 e3 t
  rw [e1 t, e2 t, e3 t]

/-! ### Stopping -/

omit [Fintype κ] in
theorem good_stop {b : κ → ℝ≥0 → Ω → ℝ} (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ stopF τ b i s.toNNReal ω ^ 2) volume 0 t := fun i t ↦
  intervalIntegrable_sq_of_le (hg i t) (measurable_section (isStronglyProgressive_stop (hb i) hτ) ω)
    fun _ ↦ sq_indicator_le ω

theorem Yint_stop (hW : IsBrownianFamily P ℱ W) {b : κ → ℝ≥0 → Ω → ℝ} (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂P, ∀ t, Yint hW (fun i ↦ isStronglyProgressive_stop (hb i) hτ) t ω = stoppedProcess (Yint hW hb) τ t ω := by
  have := bm_prob hW
  have hbτ : ∀ i, IsStronglyProgressive ℱ (stopF τ b i) := fun i ↦ isStronglyProgressive_stop (hb i) hτ
  have hintτ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ stopF τ b i s.toNNReal ω ^ 2) volume 0 t := by
    filter_upwards [hint] with ω h using good_stop hb hτ h
  have hθb := isLocalizingSequence_theta hb hint
  have hθτ := isLocalizingSequence_theta hbτ hintτ
  refine indist_of_local (ρ := fun n ω ↦ min (theta b n ω) (theta (stopF τ b) n ω)) (hθb.min hθτ).tendsto_top
    fun n ↦ ?_
  set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (theta b n ω) (theta (stopF τ b) n ω) with hρdef
  have hρ : IsStoppingTime ℱ ρ := (hθb.isStoppingTime n).min (hθτ.isStoppingTime n)
  have hσ : IsStoppingTime ℱ fun ω ↦ min (ρ ω) (τ ω) := hρ.min hτ
  have l1 : ∀ ω, ρ ω ≤ theta (stopF τ b) n ω := fun ω ↦ min_le_right _ _
  have l2 : ∀ ω, min (ρ ω) (τ ω) ≤ theta b n ω := fun ω ↦ (min_le_left _ _).trans (min_le_left _ _)
  have f1 : IsH2 ℱ P (stopF ρ (trunc (stopF τ b))) ((n : ℝ≥0) + 1) := by
    rw [← stopF_gloc_of_le l1]; exact IsH2.stop (isH2_gloc hW hbτ n) hρ
  have f2 : IsH2 ℱ P (stopF (fun ω ↦ min (ρ ω) (τ ω)) (trunc b)) ((n : ℝ≥0) + 1) := by
    rw [← stopF_gloc_of_le l2]; exact IsH2.stop (isH2_gloc hW hb n) hσ
  obtain ⟨J1, hJ1⟩ := exists_isH2Int hW f1
  obtain ⟨J2, hJ2⟩ := exists_isH2Int hW f2
  have hL := hJ2.congr_integrand (g := stopF ρ (trunc (stopF τ b))) (by
    refine ae_tpm_of_ae ?_
    filter_upwards [hint, hintτ] with ω g1 g2 s
    simp only [vecOf]
    congr 1
    funext i
    simp only [stopF, Set.indicator_apply, Set.mem_ofPred_eq, trunc_eq_of_good g1, trunc_eq_of_good g2, le_min_iff]
    split_ifs <;> simp_all)
  filter_upwards [IsH2Int.unique hJ1 hL f1, Yint_stop_gen hW hbτ hintτ hρ l1 hJ1, Yint_stop_gen hW hb hint hσ l2 hJ2]
    with ω e e1 e2 t
  have h1 := e1 t
  have h2 := e2 t
  simp only [stoppedProcess] at h1 h2 ⊢
  exact h1.trans ((e t).trans (h2.symm.trans (by rw [untopA_min_assoc])))

/-- Stopping the real integral. -/
theorem charR_stop (hW : IsBrownianFamily P ℱ W) {b : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegralReal P ℱ W b I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsItoIntegralReal P ℱ W (fun i t ω ↦ {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (b i t) ω) J ∧
      ∀ᵐ ω ∂P, ∀ t, J t ω = stoppedProcess I τ t ω := by
  have hbτ : ∀ i, IsStronglyProgressive ℱ (stopF τ b i) := fun i ↦ isStronglyProgressive_stop (hI.1 i) hτ
  have hintτ : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ stopF τ b i s.toNNReal ω ^ 2) volume 0 t := by
    filter_upwards [hI.2.1] with ω h using good_stop hI.1 hτ h
  refine ⟨Yint hW hbτ, isItoIntegralReal_Yint hW hbτ hintτ, ?_⟩
  filter_upwards [Yint_stop hW hI.1 hI.2.1 hτ, eq_Yint hW hI.1 hI.2.1 hI] with ω e1 e2 t
  exact (e1 t).trans (by simp only [stoppedProcess, e2])

end QD.ItoIntegralExists
