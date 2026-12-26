module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The energy `𝔼 ∫_S ∑ᵢ fᵢ(s)² ds` of an integrand

For `f : κ → ℝ≥0 → Ω → ℝ` and `S ⊆ ℝ`, `en P S f = ∫⁻_{S × Ω} ∑ᵢ fᵢ(s)² d(s ⊗ P)` (time `s ∈ ℝ` read through
`Real.toNNReal`, as `QD.timeIntegral` does). It is the square of the `L²` norm of `vecOf f : ℝ × Ω → EuclideanSpace ℝ κ`
(`en_eq_sq`), which gives the triangle inequality. Progressive processes are jointly measurable
(`measurable_uncurry_of_progressive`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A progressive process is jointly measurable. -/
theorem measurable_uncurry_of_progressive {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive ℱ u) : Measurable fun p : ℝ≥0 × Ω ↦ u p.1 p.2 := by
  let F : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦
    u ((⟨min p.1 n, min_le_right _ _⟩ : Set.Iic (n : ℝ≥0)) : ℝ≥0) p.2
  have hF : ∀ n, Measurable (F n) := by
    intro n
    have hmap : Measurable[_, Subtype.instMeasurableSpace.prod (ℱ (n : ℝ≥0))]
        fun p : ℝ≥0 × Ω ↦ ((⟨min p.1 n, min_le_right _ _⟩ : Set.Iic (n : ℝ≥0)), p.2) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_fst.min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (ℱ.le _)
    exact (hu (n : ℝ≥0)).measurable.comp hmap
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr fun p ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (p.1 : ℝ≥0)
  filter_upwards [eventually_ge_atTop N] with n hn
  have : min p.1 (n : ℝ≥0) = p.1 := min_eq_left (hN.trans (by exact_mod_cast hn))
  simp only [F, this]

theorem measurable_toNNReal_uncurry {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive ℱ u) : Measurable fun p : ℝ × Ω ↦ u p.1.toNNReal p.2 :=
  (measurable_uncurry_of_progressive hu).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)

/-- The integrand as a vector-valued function of `(s, ω) ∈ ℝ × Ω`. -/
noncomputable def vecOf [Fintype κ] (f : κ → ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun i ↦ f i p.1.toNNReal p.2

/-- Lebesgue measure on `S` times `P`. -/
noncomputable def tpm (P : Measure Ω) (S : Set ℝ) : Measure (ℝ × Ω) := (volume.restrict S).prod P

/-- The energy `𝔼 ∫_S ∑ᵢ fᵢ(s)² ds`. -/
noncomputable def en [Fintype κ] (P : Measure Ω) (S : Set ℝ) (f : κ → ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (∑ i, f i p.1.toNNReal p.2 ^ 2) ∂tpm P S

theorem vecOf_sub [Fintype κ] (f g : κ → ℝ≥0 → Ω → ℝ) : vecOf (f - g) = vecOf f - vecOf g := by
  funext p
  rfl

theorem measurable_vecOf [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i, Measurable fun p : ℝ × Ω ↦ f i p.1.toNNReal p.2) : Measurable (vecOf f) :=
  (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.mpr hf)

theorem measurable_vecOf_of_progressive [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {f : κ → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i, IsStronglyProgressive ℱ (f i)) : Measurable (vecOf f) :=
  measurable_vecOf fun i ↦ measurable_toNNReal_uncurry (hf i)

theorem enorm_rpow_two_vecOf [Fintype κ] (f : κ → ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) :
    ‖vecOf f p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ i, f i p.1.toNNReal p.2 ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, EuclideanSpace.norm_sq_eq]
  simp [vecOf, Real.norm_eq_abs, sq_abs]

/-- The energy is the square of the `L²` norm of `vecOf f`. -/
theorem en_eq_sq [Fintype κ] {S : Set ℝ} {f : κ → ℝ≥0 → Ω → ℝ}
    (hf : AEStronglyMeasurable (vecOf f) (tpm P S)) : en P S f = eLpNorm (vecOf f) 2 (tpm P S) ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, en]
  simp only [enorm_rpow_two_vecOf]

/-- The square root of the energy satisfies the triangle inequality. -/
theorem eLpNorm_vecOf_sub_le [Fintype κ] {S : Set ℝ} {f g h : κ → ℝ≥0 → Ω → ℝ} :
    eLpNorm (vecOf (f - h)) 2 (tpm P S) ≤
      eLpNorm (vecOf (f - g)) 2 (tpm P S) + eLpNorm (vecOf (g - h)) 2 (tpm P S) := by
  have : vecOf (f - h) = vecOf (f - g) + vecOf (g - h) := by
    rw [vecOf_sub, vecOf_sub, vecOf_sub]; abel
  rw [this]
  exact eLpNorm_add_le (by norm_num)


/-- The square of the `L²(P)` norm of a real random variable. -/
theorem sq_eLpNorm_two {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    eLpNorm X 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  funext ω
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

theorem sq_eLpNorm_two_eq_integral {X : Ω → ℝ} (hX : MemLp X 2 P) :
    eLpNorm X 2 P ^ 2 = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  rw [sq_eLpNorm_two hX.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
    (Eventually.of_forall fun ω ↦ sq_nonneg _)]

end QD.ItoIntegralExists
