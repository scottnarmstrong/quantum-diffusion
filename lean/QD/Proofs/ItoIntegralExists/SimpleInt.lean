module

public import QD.Proofs.ItoIntegralExists.Simple
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Simple integrands and their integrals, representation-free

`IsSimpleInt ℱ W φ X`: `φ` is a dyadic simple integrand and `X` its integral against `W`. These pairs form a vector space
(`IsSimpleInt.lin`); `X` is a martingale with almost surely continuous paths, the isometry `‖X t‖₂ = ‖φ‖_{L²([0,t] × Ω)}` holds,
and `X Y - ∫₀ᵗ ⟪φ, ψ⟫` is a martingale (`IsSimpleInt.bracket`).

We also record two `L²` facts used for limits: `sq_inj_ennreal` and `tendsto_lintegral_inner` (products of `L²`-convergent
sequences converge in `L¹`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-! ### Two `L²` facts -/

theorem sq_inj_ennreal {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (ENNReal.pow_lt_pow_left two_ne_zero hab).ne
  · exact hab
  · exact absurd h (ENNReal.pow_lt_pow_left two_ne_zero hab).ne'

theorem lintegral_mul_le_eLpNorm {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {u v : α → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    ∫⁻ x, ‖u x * v x‖ₑ ∂μ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) (fun x y : ℝ ↦ x * y) 1
    continuous_mul hu hv (Eventually.of_forall fun x ↦ by simp [nnnorm_mul])
  rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_one, one_mul] at this
  exacts [this, hu.mul hv]

/-- Products of `L²`-convergent sequences converge in `L¹`. -/
theorem tendsto_lintegral_inner {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F G : ℕ → α → E} {F0 G0 : α → E} (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hGm : ∀ j, AEStronglyMeasurable (G j) μ) (hF0m : AEStronglyMeasurable F0 μ) (hG0m : AEStronglyMeasurable G0 μ)
    (hF : Tendsto (fun j ↦ eLpNorm (F j - F0) 2 μ) atTop (𝓝 0))
    (hG : Tendsto (fun j ↦ eLpNorm (G j - G0) 2 μ) atTop (𝓝 0))
    (hF0 : eLpNorm F0 2 μ ≠ ∞) (hG0 : eLpNorm G0 2 μ ≠ ∞) :
    Tendsto (fun j ↦ ∫⁻ x, ‖⟪F j x, G j x⟫_ℝ - ⟪F0 x, G0 x⟫_ℝ‖ₑ ∂μ) atTop (𝓝 0) := by
  have hpt : ∀ j x, ‖⟪F j x, G j x⟫_ℝ - ⟪F0 x, G0 x⟫_ℝ‖ₑ ≤
      ‖‖F j x - F0 x‖ * ‖G j x - G0 x‖‖ₑ + ‖‖F j x - F0 x‖ * ‖G0 x‖‖ₑ + ‖‖F0 x‖ * ‖G j x - G0 x‖‖ₑ := by
    intro j x
    have heq : ⟪F j x, G j x⟫_ℝ - ⟪F0 x, G0 x⟫_ℝ =
        ⟪F j x - F0 x, G j x - G0 x⟫_ℝ + ⟪F j x - F0 x, G0 x⟫_ℝ + ⟪F0 x, G j x - G0 x⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [heq]
    have hcs : ∀ a b : E, ‖⟪a, b⟫_ℝ‖ₑ ≤ ‖‖a‖ * ‖b‖‖ₑ := fun a b ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
      exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
    exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (hcs _ _) (hcs _ _)))
      (hcs _ _))
  have hsm : ∀ {u v : α → E}, AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      ∫⁻ x, ‖‖u x‖ * ‖v x‖‖ₑ ∂μ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
    intro u v hu hv
    have := lintegral_mul_le_eLpNorm hu.norm hv.norm
    rwa [eLpNorm_norm, eLpNorm_norm] at this
  have hbound : ∀ j, ∫⁻ x, ‖⟪F j x, G j x⟫_ℝ - ⟪F0 x, G0 x⟫_ℝ‖ₑ ∂μ ≤
      eLpNorm (F j - F0) 2 μ * eLpNorm (G j - G0) 2 μ + eLpNorm (F j - F0) 2 μ * eLpNorm G0 2 μ +
        eLpNorm F0 2 μ * eLpNorm (G j - G0) 2 μ := by
    intro j
    have h1 := (hFm j).sub hF0m
    have h2 := (hGm j).sub hG0m
    calc ∫⁻ x, ‖⟪F j x, G j x⟫_ℝ - ⟪F0 x, G0 x⟫_ℝ‖ₑ ∂μ
        ≤ ∫⁻ x, (‖‖F j x - F0 x‖ * ‖G j x - G0 x‖‖ₑ + ‖‖F j x - F0 x‖ * ‖G0 x‖‖ₑ +
            ‖‖F0 x‖ * ‖G j x - G0 x‖‖ₑ) ∂μ := lintegral_mono (hpt j)
      _ = ∫⁻ x, ‖‖F j x - F0 x‖ * ‖G j x - G0 x‖‖ₑ ∂μ + ∫⁻ x, ‖‖F j x - F0 x‖ * ‖G0 x‖‖ₑ ∂μ +
            ∫⁻ x, ‖‖F0 x‖ * ‖G j x - G0 x‖‖ₑ ∂μ := by
          have hA : AEMeasurable (fun x ↦ ‖‖F j x - F0 x‖ * ‖G j x - G0 x‖‖ₑ) μ := (h1.norm.mul h2.norm).enorm
          have hB : AEMeasurable (fun x ↦ ‖‖F j x - F0 x‖ * ‖G0 x‖‖ₑ) μ := (h1.norm.mul hG0m.norm).enorm
          rw [lintegral_add_left' (f := fun x ↦ ‖‖F j x - F0 x‖ * ‖G j x - G0 x‖‖ₑ +
            ‖‖F j x - F0 x‖ * ‖G0 x‖‖ₑ) (hA.add hB), lintegral_add_left' hA]
      _ ≤ _ := add_le_add (add_le_add (hsm h1 h2) (hsm h1 hG0m)) (hsm hF0m h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
  have h1 := ENNReal.Tendsto.mul hF (Or.inr ENNReal.zero_ne_top) hG (Or.inr ENNReal.zero_ne_top)
  have h2 := ENNReal.Tendsto.mul_const hF (Or.inr hG0)
  have h3 := ENNReal.Tendsto.const_mul hG (Or.inr hF0)
  simpa using (h1.add h2).add h3

/-! ### Simple integrals -/

/-- `φ` is a dyadic simple integrand and `X` its integral against `W`. -/
def IsSimpleInt [Fintype κ] (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (φ : κ → ℝ≥0 → Ω → ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ m N ξ, IsSimple ℱ m N ξ ∧ stepProc m ξ = φ ∧ cellInt (dyadicGrid m) N ξ W = X

theorem IsSimple.refine' {m N d L : ℕ} {ξ : ℕ → κ → Ω → ℝ} (h : IsSimple ℱ m N ξ) (hL : m + d = L) :
    IsSimple ℱ L (N * 2 ^ d) (refineCoeff d ξ) := by
  subst hL; exact h.refine d

theorem stepProc_refine' {m d L : ℕ} (hL : m + d = L) (ξ : ℕ → κ → Ω → ℝ) :
    stepProc L (refineCoeff d ξ) = stepProc m ξ := by
  subst hL; exact stepProc_refine m d ξ

theorem cellInt_refine' [Fintype κ] {m d L : ℕ} (hL : m + d = L) (N : ℕ) (ξ : ℕ → κ → Ω → ℝ)
    (B : κ → ℝ≥0 → Ω → ℝ) : cellInt (dyadicGrid L) (N * 2 ^ d) (refineCoeff d ξ) B = cellInt (dyadicGrid m) N ξ B := by
  subst hL; funext t ω; exact cellInt_refine m d N ξ B t ω

/-- Two simple integrals have representations with a common level and number of cells. -/
theorem IsSimpleInt.common [Fintype κ] {φ ψ : κ → ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ} (h1 : IsSimpleInt ℱ W φ X)
    (h2 : IsSimpleInt ℱ W ψ Y) : ∃ m N ξ η, IsSimple ℱ m N ξ ∧ IsSimple ℱ m N η ∧ stepProc m ξ = φ ∧
      stepProc m η = ψ ∧ cellInt (dyadicGrid m) N ξ W = X ∧ cellInt (dyadicGrid m) N η W = Y := by
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h1
  obtain ⟨m', N', η, hη, rfl, rfl⟩ := h2
  have hL' : m' + m = m + m' := Nat.add_comm _ _
  set K := max (N * 2 ^ m') (N' * 2 ^ m)
  refine ⟨m + m', K, refineCoeff m' ξ, refineCoeff m η, (hξ.refine' rfl).mono (le_max_left _ _),
    (hη.refine' hL').mono (le_max_right _ _), stepProc_refine' rfl ξ, stepProc_refine' hL' η, ?_, ?_⟩
  · rw [cellInt_extend (hξ.refine' rfl) (le_max_left _ _), cellInt_refine' rfl]
  · rw [cellInt_extend (hη.refine' hL') (le_max_right _ _), cellInt_refine' hL']

theorem IsSimpleInt.lin [Fintype κ] {φ ψ : κ → ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ} (h1 : IsSimpleInt ℱ W φ X)
    (h2 : IsSimpleInt ℱ W ψ Y) (a b : ℝ) :
    IsSimpleInt ℱ W (fun i s ω ↦ a * φ i s ω + b * ψ i s ω) (fun t ω ↦ a * X t ω + b * Y t ω) := by
  obtain ⟨m, N, ξ, η, hξ, hη, rfl, rfl, rfl, rfl⟩ := h1.common h2
  exact ⟨m, N, _, hξ.lin hη a b, stepProc_lin m ξ η a b, funext fun t ↦ funext fun ω ↦ cellInt_lin _ N ξ η W a b t ω⟩

theorem IsSimpleInt.sub [Fintype κ] {φ ψ : κ → ℝ≥0 → Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ} (h1 : IsSimpleInt ℱ W φ X)
    (h2 : IsSimpleInt ℱ W ψ Y) : IsSimpleInt ℱ W (φ - ψ) (fun t ω ↦ X t ω - Y t ω) := by
  have := h1.lin h2 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
  exact this

theorem isSimpleInt_zero [Fintype κ] : IsSimpleInt ℱ W (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
  ⟨0, 0, fun _ _ _ ↦ 0, ⟨⟨fun _ _ ↦ measurable_const, 0, fun _ _ _ ↦ by simp⟩, fun _ _ _ _ ↦ rfl⟩, rfl,
    by funext t ω; simp [cellInt]⟩

theorem IsSimpleInt.martingale [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ : κ → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} (h : IsSimpleInt ℱ W φ X) : Martingale X ℱ P := by
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h
  exact martingale_cellInt hW (dyadicGrid_mono m) N hξ.1

theorem IsSimpleInt.memLp [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ : κ → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} (h : IsSimpleInt ℱ W φ X) (t : ℝ≥0) : MemLp (X t) 2 P := by
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h
  exact memLp_cellInt hW N hξ.1 t

theorem continuous_cellInt [Fintype κ] (g : ℕ → ℝ≥0) (N : ℕ) (ξ : ℕ → κ → Ω → ℝ) {B : κ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : ∀ i, Continuous fun t ↦ B i t ω) : Continuous fun t ↦ cellInt g N ξ B t ω := by
  unfold cellInt
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  exact ((hB i).comp (continuous_id.min continuous_const)).sub ((hB i).comp (continuous_id.min continuous_const))

theorem bm_ae_continuous [Fintype κ] (hW : IsBrownianFamily P ℱ W) :
    ∀ᵐ ω ∂P, ∀ i, Continuous fun t ↦ W i t ω :=
  ae_all_iff.mpr fun i ↦ (bm_brownian hW i).cont

theorem IsSimpleInt.cont [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ : κ → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} (h : IsSimpleInt ℱ W φ X) : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h
  filter_upwards [bm_ae_continuous hW] with ω hω using continuous_cellInt _ N ξ hω

theorem IsSimpleInt.measurable [Fintype κ] {φ : κ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} (h : IsSimpleInt ℱ W φ X)
    (i : κ) : Measurable fun p : ℝ × Ω ↦ φ i p.1.toNNReal p.2 := by
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h
  exact measurable_stepProc_uncurry (fun k i ↦ (hξ.1.1 k i).mono (ℱ.le _) le_rfl) i

/-- The `L²` isometry for simple integrals. -/
theorem IsSimpleInt.isometry [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ : κ → ℝ≥0 → Ω → ℝ}
    {X : ℝ≥0 → Ω → ℝ} (h : IsSimpleInt ℱ W φ X) (t : ℝ≥0) :
    eLpNorm (X t) 2 P = eLpNorm (vecOf φ) 2 (tpm P (Set.Icc 0 t)) := by
  classical
  have hm := h.measurable
  obtain ⟨m, N, ξ, hξ, rfl, rfl⟩ := h
  refine sq_inj_ennreal ?_
  rw [eLpNorm_cellInt_sq hW hξ t, en_eq_sq (measurable_vecOf hm).aestronglyMeasurable]

/-- The bracket of two simple integrals. -/
theorem IsSimpleInt.bracket [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ ψ : κ → ℝ≥0 → Ω → ℝ}
    {X Y : ℝ≥0 → Ω → ℝ} (h1 : IsSimpleInt ℱ W φ X) (h2 : IsSimpleInt ℱ W ψ Y) :
    Martingale (fun t ω ↦ X t ω * Y t ω - ∫ s in (0 : ℝ)..t, ∑ i, φ i s.toNNReal ω * ψ i s.toNNReal ω) ℱ P := by
  classical
  obtain ⟨m, N, ξ, η, hξ, hη, rfl, rfl, rfl, rfl⟩ := h1.common h2
  have := martingale_cellInt_mul hW (dyadicGrid_mono m) N hξ.1 hη.1
  have heq : (fun t ω ↦ cellInt (dyadicGrid m) N ξ W t ω * cellInt (dyadicGrid m) N η W t ω -
      cellQV (dyadicGrid m) N ξ η t ω) = fun t ω ↦ cellInt (dyadicGrid m) N ξ W t ω *
      cellInt (dyadicGrid m) N η W t ω - ∫ s in (0 : ℝ)..t, ∑ i, stepProc m ξ i s.toNNReal ω *
        stepProc m η i s.toNNReal ω := by
    funext t ω
    rw [cellQV_eq_integral hξ.2]
  rwa [heq] at this

end QD.ItoIntegralExists
