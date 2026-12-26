module

public import QD.Statements.Background.GaussianIsoperimetry
public import QD.Proofs.GaussianIsoperimetry.StandardSetInequality
public import QD.Proofs.GaussianIsoperimetry.BallTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proof of the Gaussian isoperimetric inequality

Ehrhard's inequality (`standard_set_ehrhard`, ported from an earlier formalization) with weights `1 - ε, ε`,
a compact `K ⊆ A` of almost full mass, and the Euclidean ball of radius `ρ = s/ε`: the combination
`(1-ε)K + εB_ρ` lies in the open `r`-neighbourhood of `A` once `ε` is small, and `Φ⁻¹(γ(B_ρ)) ≥ (1-δ)ρ` for large
`ρ` (`eventually_gaussianCDF_le_ball`). Letting the losses go to zero gives `Φ(a + r) ≤ γ(A_r)` on `Fin n → ℝ`;
the reindexing `κ ≃ Fin n` gives the statement. The paper's instance follows from `Φ(-1) ≤ 1/4` and the Chernoff
bound `1 - Φ(t) ≤ e^{-t²/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open QD.GaussianIsoperimetry.Gaussian (standardGaussianMeasure)
open scoped Topology Pointwise

namespace QD.GaussianIsoperimetry

/-- `euclNorm` is the norm of `EuclideanSpace`. -/
theorem euclNorm_eq_norm {n : ℕ} (x : Fin n → ℝ) : euclNorm x = ‖WithLp.toLp 2 x‖ := by
  simp [euclNorm, EuclideanSpace.norm_eq]

/-- The isoperimetric inequality on `Fin n → ℝ`, with a loss `g ∈ (0, r)`. -/
theorem fin_isoperimetry_sub {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : NullMeasurableSet A (standardGaussianMeasure n)) {a r g : ℝ} (hr : 0 < r)
    (hg : 0 < g) (hgr : g < r) (ha : gaussianCDF a ≤ (standardGaussianMeasure n A).toReal) :
    gaussianCDF (a + r - g) ≤
      (standardGaussianMeasure n {x | ∃ y ∈ A, euclNorm (x - y) < r}).toReal := by
  obtain ⟨K, hKA, hK, hKne, hKmass⟩ := exists_compact_gaussian_mass hA (gaussianCDF_pos (a - g / 4)).le
    ((strictMono_gaussianCDF (by linarith : a - g / 4 < a)).trans_le ha)
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_euclNorm n).continuousOn
  set δ := min (1 / 2) (g / (8 * r))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set s := r - g / 2
  have hs : 0 < s := by simp only [s]; linarith
  have hδs : δ * s ≤ g / 8 := by
    calc δ * s ≤ g / (8 * r) * r :=
          mul_le_mul (min_le_right _ _) (by simp only [s]; linarith) hs.le (by positivity)
      _ = g / 8 := by field_simp
  -- Choose `ε` small.
  have hball := (tendsto_inv_nhdsGT_zero.const_mul_atTop hs).eventually
    (eventually_gaussianCDF_le_ball n hδ0 hδ1)
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := hε0.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * |a - g / 4| < g / 8 :=
    (hε0.mul_const |a - g / 4|).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * R < g / 2 :=
    (hε0.mul_const R).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  obtain ⟨ε, ⟨⟨⟨hρ, hε1⟩, hεa⟩, hεR⟩, hεpos⟩ :=
    ((((hball.and h1).and h2).and h3).and self_mem_nhdsWithin).exists
  change 0 < ε at hεpos
  set ρ := s * ε⁻¹
  have hερ : ε * ρ = s := by simp only [ρ]; field_simp
  have hKmeas : NullMeasurableSet K (standardGaussianMeasure n) := hK.isClosed.measurableSet.nullMeasurableSet
  have hBmeas : NullMeasurableSet {x : Fin n → ℝ | euclNorm x ≤ ρ} (standardGaussianMeasure n) :=
    (measurableSet_le (continuous_euclNorm n).measurable measurable_const).nullMeasurableSet
  have hE := standard_set_ehrhard hKmeas hBmeas (by linarith : 0 < 1 - ε) hεpos (by ring)
    hKmass.le (by rwa [measureReal_def] at hρ)
  have hsub : (1 - ε) • K + ε • {x : Fin n → ℝ | euclNorm x ≤ ρ} ⊆
      {x | ∃ y ∈ A, euclNorm (x - y) < r} := by
    rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨k, hKA hk, ?_⟩
    have hkR : euclNorm k ≤ R := hR (mem_image_of_mem _ hk)
    have hb' : euclNorm b ≤ ρ := hb
    have heq : (1 - ε) • k + ε • b - k = ε • b - ε • k := by
      rw [sub_smul, one_smul]; abel
    rw [heq, euclNorm_eq_norm]
    rw [euclNorm_eq_norm] at hkR hb'
    calc ‖WithLp.toLp 2 (ε • b - ε • k)‖ = ‖ε • WithLp.toLp 2 b - ε • WithLp.toLp 2 k‖ := rfl
      _ ≤ ‖ε • WithLp.toLp 2 b‖ + ‖ε • WithLp.toLp 2 k‖ := norm_sub_le _ _
      _ = ε * ‖WithLp.toLp 2 b‖ + ε * ‖WithLp.toLp 2 k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hεpos.le]
      _ ≤ ε * ρ + ε * R := by gcongr
      _ < r := by rw [hερ]; simp only [s]; linarith
  have harg : a + r - g ≤ (1 - ε) * (a - g / 4) + ε * ((1 - δ) * ρ) := by
    have h4 : ε * (a - g / 4) ≤ g / 8 := (mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le).trans hεa.le
    have h5 : ε * ((1 - δ) * ρ) = s - δ * s := by rw [← hερ]; ring
    rw [h5]
    simp only [s] at hδs ⊢
    nlinarith
  exact ((strictMono_gaussianCDF.monotone harg).trans hE).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))

/-- The isoperimetric inequality on `Fin n → ℝ`. -/
theorem fin_isoperimetry {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : NullMeasurableSet A (standardGaussianMeasure n)) {a r : ℝ} (hr : 0 < r)
    (ha : gaussianCDF a ≤ (standardGaussianMeasure n A).toReal) :
    gaussianCDF (a + r) ≤ (standardGaussianMeasure n {x | ∃ y ∈ A, euclNorm (x - y) < r}).toReal := by
  have hlim : Tendsto (fun g => gaussianCDF (a + r - g)) (𝓝[>] 0) (𝓝 (gaussianCDF (a + r))) := by
    have hc : Continuous (fun g : ℝ => gaussianCDF (a + r - g)) :=
      continuous_gaussianCDF.comp (continuous_const.sub continuous_id)
    have h := hc.tendsto 0
    simp only [sub_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with g hg
  exact fin_isoperimetry_sub hA hr hg.1 hg.2 ha

/-- The first conjunct: Gaussian isoperimetry on `κ → ℝ`. -/
theorem isoperimetry (κ : Type) [Fintype κ] (A : Set (κ → ℝ)) (hA : NullMeasurableSet A (stdGaussianVec κ))
    (a r : ℝ) (hr : 0 < r) (ha : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ stdGaussianVec κ A) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤
      stdGaussianVec κ {x : κ → ℝ | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < r} := by
  set n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let T : (κ → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T (stdGaussianVec κ) (standardGaussianMeasure n) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e
  have hTapp : ∀ (x : κ → ℝ) (i : κ), T x (e i) = x i := fun x i => by
    simp only [T, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x i
  have hdist : ∀ x y : κ → ℝ, euclNorm (T x - T y) = √(∑ i, (x i - y i) ^ 2) := fun x y => by
    simp only [euclNorm, Pi.sub_apply]
    rw [← e.sum_comp]
    simp only [hTapp]
  set A' := T.symm ⁻¹' A
  have hA' : NullMeasurableSet A' (standardGaussianMeasure n) := hA.preimage hT.symm.quasiMeasurePreserving
  have hmass : standardGaussianMeasure n A' = stdGaussianVec κ A := hT.symm.measure_preimage_equiv A
  rw [← hmass] at ha
  have hfin := fin_isoperimetry hA' hr ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ha)
  have hset : {x : κ → ℝ | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < r} =
      T ⁻¹' {x | ∃ y ∈ A', euclNorm (x - y) < r} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨T y, by simpa [A'] using hy, ?_⟩
      rwa [hdist]
    · rintro ⟨y', hy', hxy⟩
      refine ⟨T.symm y', hy', ?_⟩
      rwa [← hdist, T.apply_symm_apply]
  rw [hset, hT.measure_preimage_equiv]
  exact ENNReal.ofReal_le_of_le_toReal hfin

/-- The paper's instance: `γ(A) > 1/4` gives `γ(A_{1+√(8u)}) ≥ 1 - e^{-4u}`. -/
theorem paper_instance (κ : Type) [Fintype κ] (A : Set (κ → ℝ)) (hA : NullMeasurableSet A (stdGaussianVec κ))
    (hA4 : ENNReal.ofReal (1 / 4) < stdGaussianVec κ A) (u : ℝ) (hu : 0 ≤ u) :
    ENNReal.ofReal (1 - Real.exp (-(4 * u))) ≤
      stdGaussianVec κ {x : κ → ℝ | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < 1 + √(8 * u)} := by
  have h := isoperimetry κ A hA (-1) (1 + √(8 * u)) (by positivity)
    ((ENNReal.ofReal_le_ofReal gaussianCDF_neg_one_le).trans hA4.le)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hsq : √(8 * u) ^ 2 = 8 * u := Real.sq_sqrt (by positivity)
  have ht := one_sub_gaussianCDF_le (Real.sqrt_nonneg (8 * u))
  rw [hsq] at ht
  have harg : -1 + (1 + √(8 * u)) = √(8 * u) := by ring
  change 1 - Real.exp (-(4 * u)) ≤ gaussianCDF (-1 + (1 + √(8 * u)))
  rw [harg]
  have h8 : -(8 * u / 2) = -(4 * u) := by ring
  rw [h8] at ht
  linarith

/-- **Gaussian isoperimetry** (Borell; Sudakov–Tsirelson), with the paper's instance. -/
theorem proof : QD.GaussianIsoperimetry.Stmt :=
  ⟨fun κ _ A hA a r hr ha => isoperimetry κ A hA a r hr ha,
    fun κ _ A hA hA4 u hu => paper_instance κ A hA hA4 u hu⟩

end QD.GaussianIsoperimetry
