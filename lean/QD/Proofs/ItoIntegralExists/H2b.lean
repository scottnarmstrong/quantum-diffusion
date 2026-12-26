module

public import QD.Proofs.ItoIntegralExists.H2

/-!
# Linearity and brackets of `H²` integrals

`IsH2Int.lin`: `a I + b J` is the integral of `a f + b g`. `IsH2Int.bracket`: `I J - ∫₀ᵗ ∑ᵢ fᵢ gᵢ` is a martingale (limits in
`L¹` of the brackets of simple integrals).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem vecOf_lin_sub [Fintype κ] (a b : ℝ) (φ χ f g : κ → ℝ≥0 → Ω → ℝ) :
    vecOf ((fun i s ω ↦ a * φ i s ω + b * χ i s ω) - fun i s ω ↦ a * f i s ω + b * g i s ω) =
      a • vecOf (φ - f) + b • vecOf (χ - g) := by
  funext p
  ext i
  simp [vecOf]
  ring

theorem eLpNorm_lin_le {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : ℝ) (u v : α → E) :
    eLpNorm (a • u + b • v) 2 μ ≤ ‖a‖ₑ * eLpNorm u 2 μ + ‖b‖ₑ * eLpNorm v 2 μ := by
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]

theorem progressive_lin {u v : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u)
    (hv : IsStronglyProgressive ℱ v) (a b : ℝ) : IsStronglyProgressive ℱ fun t ω ↦ a * u t ω + b * v t ω :=
  fun t ↦ ((hu t).const_mul a).add ((hv t).const_mul b)

/-- Linearity of the `H²` integral. -/
theorem IsH2Int.lin [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f g : κ → ℝ≥0 → Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    {T T' : ℝ≥0} (hI : IsH2Int P ℱ W f I) (hJ : IsH2Int P ℱ W g J) (hf : IsH2 ℱ P f T) (hg : IsH2 ℱ P g T')
    (a b : ℝ) : IsH2Int P ℱ W (fun i s ω ↦ a * f i s ω + b * g i s ω) (fun t ω ↦ a * I t ω + b * J t ω) where
  prog := progressive_lin hI.prog hJ.prog a b
  cont := by
    filter_upwards [hI.cont, hJ.cont] with ω h1 h2 using (continuous_const.mul h1).add (continuous_const.mul h2)
  approx := by
    have := bm_prob hW
    intro ψ Y hY t
    obtain ⟨φ, X, hX, hd⟩ := exists_seq_simple (W := W) hf
    obtain ⟨χ, Z, hZ, hd'⟩ := exists_seq_simple (W := W) hg
    set e : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ (j + 1))
    set D := eLpNorm (vecOf ((fun i s ω ↦ a * f i s ω + b * g i s ω) - ψ)) 2 (tpm P (Set.Icc 0 t))
    have hbound : ∀ j, eLpNorm (fun ω ↦ (a * I t ω + b * J t ω) - Y t ω) 2 P ≤
        (‖a‖ₑ * e j + ‖b‖ₑ * e j) + ((‖a‖ₑ * e j + ‖b‖ₑ * e j) + D) := by
      intro j
      have hs := (hX j).lin (hZ j) a b
      have h1 : eLpNorm (fun ω ↦ (a * I t ω + b * J t ω) - (a * X j t ω + b * Z j t ω)) 2 P ≤
          ‖a‖ₑ * e j + ‖b‖ₑ * e j := by
        have heq : (fun ω ↦ (a * I t ω + b * J t ω) - (a * X j t ω + b * Z j t ω)) =
            a • (fun ω ↦ I t ω - X j t ω) + b • (fun ω ↦ J t ω - Z j t ω) := by
          funext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]
        refine (eLpNorm_lin_le a b _ _).trans (add_le_add ?_ ?_)
        · gcongr
          exact (hI.approx _ _ (hX j) t).trans ((eLpNorm_tpm_Icc_le _ t).trans (hd j).le)
        · gcongr
          exact (hJ.approx _ _ (hZ j) t).trans ((eLpNorm_tpm_Icc_le _ t).trans (hd' j).le)
      have h2 : eLpNorm (fun ω ↦ (a * X j t ω + b * Z j t ω) - Y t ω) 2 P ≤ (‖a‖ₑ * e j + ‖b‖ₑ * e j) + D := by
        refine ((hs.sub hY).isometry hW t).trans_le ?_
        refine (eLpNorm_vecOf_sub_le (g := fun i s ω ↦ a * f i s ω + b * g i s ω)).trans (add_le_add ?_ le_rfl)
        rw [vecOf_lin_sub]
        refine (eLpNorm_lin_le a b _ _).trans (add_le_add ?_ ?_)
        · gcongr
          rw [eLpNorm_vecOf_comm]
          exact (eLpNorm_tpm_Icc_le _ t).trans (hd j).le
        · gcongr
          rw [eLpNorm_vecOf_comm]
          exact (eLpNorm_tpm_Icc_le _ t).trans (hd' j).le
      exact eLpNorm_sub_le3.trans (add_le_add h1 h2)
    have he : Tendsto (fun j ↦ ‖a‖ₑ * e j + ‖b‖ₑ * e j) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) tendsto_ofReal_quarter (Or.inr enorm_ne_top)).add
        (ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) tendsto_ofReal_quarter (Or.inr enorm_ne_top))
      simpa only [mul_zero, add_zero] using this
    have hlim : Tendsto (fun j ↦ (‖a‖ₑ * e j + ‖b‖ₑ * e j) + ((‖a‖ₑ * e j + ‖b‖ₑ * e j) + D)) atTop (𝓝 D) := by
      simpa using he.add (he.add_const D)
    exact ge_of_tendsto' hlim hbound

/-- Pathwise square integrability from finite energy. -/
theorem ae_memLp_of_eLpNorm [Fintype κ] [SFinite P] {h : κ → ℝ≥0 → Ω → ℝ} {S : Set ℝ} (hm : Measurable (vecOf h))
    (hfin : eLpNorm (vecOf h) 2 (tpm P S) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ i, MemLp (fun s : ℝ ↦ h i s.toNNReal ω) 2 (volume.restrict S) := by
  have hmi : ∀ i, Measurable fun p : ℝ × Ω ↦ h i p.1.toNNReal p.2 := fun i ↦ by
    have := (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (κ → ℝ)).comp hm)
    exact this
  have hF : Measurable fun p : ℝ × Ω ↦ ENNReal.ofReal (∑ i, h i p.1.toNNReal p.2 ^ 2) :=
    (Finset.measurable_sum _ fun i _ ↦ (hmi i).pow_const 2).ennreal_ofReal
  have hen : en P S h ≠ ∞ := by
    rw [en_eq_sq hm.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hfin
  rw [en, tpm, lintegral_prod_symm' _ hF] at hen
  filter_upwards [ae_lt_top hF.lintegral_prod_left' hen] with ω hω i
  have hmeas : Measurable fun s : ℝ ↦ h i s.toNNReal ω := (hmi i).comp (measurable_id.prodMk measurable_const)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
  refine (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hω)
  rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i ↦ h i s.toNNReal ω ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem inner_vecOf [Fintype κ] (φ χ : κ → ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) :
    ⟪vecOf φ p, vecOf χ p⟫_ℝ = ∑ i, φ i p.1.toNNReal p.2 * χ i p.1.toNNReal p.2 := by
  simp [vecOf, PiLp.inner_apply, mul_comm]

theorem real_inner_eq_mul' (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [mul_comm]

/-- The bracket of two `H²` integrals. -/
theorem IsH2Int.bracket [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f g : κ → ℝ≥0 → Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    {T T' : ℝ≥0} (hI : IsH2Int P ℱ W f I) (hJ : IsH2Int P ℱ W g J) (hf : IsH2 ℱ P f T) (hg : IsH2 ℱ P g T') :
    Martingale (fun t ω ↦ I t ω * J t ω - ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω) ℱ P := by
  have := bm_prob hW
  obtain ⟨φ, X, hX, hd⟩ := exists_seq_simple (W := W) hf
  obtain ⟨χ, Z, hZ, hd'⟩ := exists_seq_simple (W := W) hg
  have hu : IsStronglyProgressive ℱ fun s ω ↦ ∑ i, f i s ω * g i s ω := fun t ↦
    (Finset.measurable_sum _ fun i _ ↦ ((hf.prog i t).measurable.mul (hg.prog i t).measurable)).stronglyMeasurable
  have hadp : StronglyAdapted ℱ (fun t ω ↦ I t ω * J t ω -
      ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω) := fun t ↦
    ((hI.prog.stronglyAdapted t).mul (hJ.prog.stronglyAdapted t)).sub
      (measurable_integral_progressive hu (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  refine martingale_of_tendsto_L1 (fun j ↦ (hX j).bracket hW (hZ j)) hadp fun t ↦ ?_
  -- the product term
  have hIm : AEStronglyMeasurable (I t) P := (hI.memLp hf t).aestronglyMeasurable
  have hJm : AEStronglyMeasurable (J t) P := (hJ.memLp hg t).aestronglyMeasurable
  have hXt : Tendsto (fun j ↦ eLpNorm (X j t - I t) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter (fun _ ↦ bot_le)
      fun j ↦ ?_
    rw [eLpNorm_sub_comm]
    exact (hI.approx _ _ (hX j) t).trans ((eLpNorm_tpm_Icc_le _ t).trans (hd j).le)
  have hZt : Tendsto (fun j ↦ eLpNorm (Z j t - J t) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter (fun _ ↦ bot_le)
      fun j ↦ ?_
    rw [eLpNorm_sub_comm]
    exact (hJ.approx _ _ (hZ j) t).trans ((eLpNorm_tpm_Icc_le _ t).trans (hd' j).le)
  have hA := tendsto_lintegral_inner (μ := P) (E := ℝ) (F := fun j ↦ X j t) (G := fun j ↦ Z j t)
    (fun j ↦ ((hX j).memLp hW t).aestronglyMeasurable) (fun j ↦ ((hZ j).memLp hW t).aestronglyMeasurable)
    hIm hJm hXt hZt (hI.memLp hf t).ne (hJ.memLp hg t).ne
  simp only [real_inner_eq_mul'] at hA
  -- the time integral term
  set S := Set.Icc (0 : ℝ) t
  have hvm : ∀ {h : κ → ℝ≥0 → Ω → ℝ}, (∀ i, Measurable fun p : ℝ × Ω ↦ h i p.1.toNNReal p.2) →
      Measurable (vecOf h) := fun hh ↦ measurable_vecOf hh
  have hfm := hvm (measurable_uncurry_toNNReal hf.prog)
  have hgm := hvm (measurable_uncurry_toNNReal hg.prog)
  have hφm : ∀ j, Measurable (vecOf (φ j)) := fun j ↦ hvm ((hX j).measurable)
  have hχm : ∀ j, Measurable (vecOf (χ j)) := fun j ↦ hvm ((hZ j).measurable)
  have hfin : ∀ {h : κ → ℝ≥0 → Ω → ℝ} {T₀ : ℝ≥0}, IsH2 ℱ P h T₀ → eLpNorm (vecOf h) 2 (tpm P S) ≠ ∞ :=
    fun hh ↦ ne_top_of_le_ne_top hh.eLpNorm_ne_top (eLpNorm_tpm_Icc_le _ t)
  have hφfin : ∀ j, eLpNorm (vecOf (φ j)) 2 (tpm P S) ≠ ∞ := fun j ↦ by
    rw [← (hX j).isometry hW t]; exact ((hX j).memLp hW t).ne
  have hχfin : ∀ j, eLpNorm (vecOf (χ j)) 2 (tpm P S) ≠ ∞ := fun j ↦ by
    rw [← (hZ j).isometry hW t]; exact ((hZ j).memLp hW t).ne
  have hB := tendsto_lintegral_inner (μ := tpm P S) (F := fun j ↦ vecOf (φ j)) (G := fun j ↦ vecOf (χ j))
    (fun j ↦ (hφm j).aestronglyMeasurable) (fun j ↦ (hχm j).aestronglyMeasurable) hfm.aestronglyMeasurable
    hgm.aestronglyMeasurable
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter (fun _ ↦ bot_le)
      fun j ↦ by rw [← vecOf_sub, eLpNorm_vecOf_comm]; exact (eLpNorm_tpm_Icc_le _ t).trans (hd j).le)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_quarter (fun _ ↦ bot_le)
      fun j ↦ by rw [← vecOf_sub, eLpNorm_vecOf_comm]; exact (eLpNorm_tpm_Icc_le _ t).trans (hd' j).le)
    (hfin hf) (hfin hg)
  simp only [inner_vecOf] at hB
  -- pathwise integrability
  have hae : ∀ᵐ ω ∂P, (∀ i, MemLp (fun s : ℝ ↦ f i s.toNNReal ω) 2 (volume.restrict S)) ∧
      (∀ i, MemLp (fun s : ℝ ↦ g i s.toNNReal ω) 2 (volume.restrict S)) ∧
      (∀ j i, MemLp (fun s : ℝ ↦ φ j i s.toNNReal ω) 2 (volume.restrict S)) ∧
      (∀ j i, MemLp (fun s : ℝ ↦ χ j i s.toNNReal ω) 2 (volume.restrict S)) := by
    filter_upwards [ae_memLp_of_eLpNorm hfm (hfin hf), ae_memLp_of_eLpNorm hgm (hfin hg),
      ae_all_iff.mpr fun j ↦ ae_memLp_of_eLpNorm (hφm j) (hφfin j),
      ae_all_iff.mpr fun j ↦ ae_memLp_of_eLpNorm (hχm j) (hχfin j)] with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hint : ∀ {u v : κ → ℝ≥0 → Ω → ℝ} {ω : Ω}, (∀ i, MemLp (fun s : ℝ ↦ u i s.toNNReal ω) 2 (volume.restrict S)) →
      (∀ i, MemLp (fun s : ℝ ↦ v i s.toNNReal ω) 2 (volume.restrict S)) →
      IntegrableOn (fun s : ℝ ↦ ∑ i, u i s.toNNReal ω * v i s.toNNReal ω) S := by
    intro u v ω hu hv
    exact integrable_finsetSum _ fun i _ ↦ (hu i).integrable_mul (hv i)
  have hpath : ∀ j, ∀ᵐ ω ∂P, ‖(∫ s in (0 : ℝ)..t, ∑ i, φ j i s.toNNReal ω * χ j i s.toNNReal ω) -
      ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω‖ₑ ≤
      ∫⁻ s in S, ‖(∑ i, φ j i s.toNNReal ω * χ j i s.toNNReal ω) - ∑ i, f i s.toNNReal ω * g i s.toNNReal ω‖ₑ := by
    intro j
    filter_upwards [hae] with ω ⟨h1, h2, h3, h4⟩
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_sub (hint (h3 j) (h4 j)) (hint h1 h2)]
    exact enorm_integral_le_lintegral_enorm _
  -- combine
  have hBω : ∀ j, ∫⁻ ω, ‖(∫ s in (0 : ℝ)..t, ∑ i, φ j i s.toNNReal ω * χ j i s.toNNReal ω) -
      ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω‖ₑ ∂P ≤
      ∫⁻ p, ‖(∑ i, φ j i p.1.toNNReal p.2 * χ j i p.1.toNNReal p.2) -
        ∑ i, f i p.1.toNNReal p.2 * g i p.1.toNNReal p.2‖ₑ ∂(tpm P S) := by
    intro j
    refine (lintegral_mono_ae (hpath j)).trans_eq ?_
    rw [tpm, lintegral_prod_symm']
    refine (Measurable.enorm ?_)
    refine (Finset.measurable_sum _ fun i _ ↦ ((hX j).measurable i).mul ((hZ j).measurable i)).sub
      (Finset.measurable_sum _ fun i _ ↦ ((measurable_uncurry_toNNReal hf.prog i).mul
        (measurable_uncurry_toNNReal hg.prog i)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hA.add hB)
    (fun _ ↦ bot_le) fun j ↦ ?_
  have hAm : AEMeasurable (fun ω ↦ ‖X j t ω * Z j t ω - I t ω * J t ω‖ₑ) P :=
    ((((hX j).memLp hW t).aestronglyMeasurable.mul ((hZ j).memLp hW t).aestronglyMeasurable).sub
      (hIm.mul hJm)).enorm
  refine (lintegral_mono fun ω ↦ ?_).trans ((lintegral_add_left' hAm _).le.trans (add_le_add le_rfl (hBω j)))
  have e : ∀ a b c d : ℝ, (a - c) - (b - d) = (a - b) - (c - d) := fun a b c d ↦ by ring
  rw [e]
  exact enorm_sub_le

end QD.ItoIntegralExists
