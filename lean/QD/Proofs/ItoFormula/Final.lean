module

public import QD.Proofs.ItoFormula.Assemble
public import QD.Statements.Background.ItoFormula
public import QD.Lib.ItoStart

/-!
# The vector Itô formula from the real one

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.coord_identity`: the real Itô formula for `ℓ ∘ φ` rewritten as the `ℓ`-image of the vector formula.
* `QD.ItoFormula.main`: the Itô formula, from `QD.ItoIntegralExists.Stmt`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal
open QD.Lib.ItoStart

namespace QD.ItoFormula

section Coord

variable {Ω : Type*} {κ : Type*} [Fintype κ] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fintype κ] in
lemma intervalIntegral_congr_Icc {f g : ℝ → ℝ} {s₀ t : ℝ≥0} (hst : s₀ ≤ t)
    (h : ∀ s : ℝ, (s₀ : ℝ) ≤ s → s ≤ t → f s = g s) : ∫ s in (s₀ : ℝ)..t, f s = ∫ s in (s₀ : ℝ)..t, g s := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hs
  exact h s hs.1 hs.2

/-- The real formula for `ℓ ∘ φ` is the `ℓ`-image of the vector formula. -/
lemma coord_identity {U : Set E} {φ : E → F} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (ℓ : F →L[ℝ] ℝ)
    {X D : ℝ≥0 → Ω → E} {σ : κ → ℝ≥0 → Ω → E} {J : ℝ≥0 → Ω → ℝ} {s₀ t : ℝ≥0} {ω : Ω} (hst : s₀ ≤ t)
    (hXU : ∀ u : ℝ≥0, s₀ ≤ u → u ≤ t → X u ω ∈ U)
    (hi1 : IntervalIntegrable (fun s : ℝ => fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω)) volume s₀ t)
    (hi2 : IntervalIntegrable (fun s : ℝ => ∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω)
      (σ i s.toNNReal ω)) volume s₀ t)
    (hΔ : Delta (fun x => ℓ (φ x)) X D σ J s₀ t ω = 0) :
    ℓ (φ (X t ω)) = ℓ (φ (X s₀ ω)) + (J t ω - J s₀ ω) + ∫ s in (s₀ : ℝ)..t,
      ℓ (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω) (σ i s.toNNReal ω)) := by
  have hmem : ∀ s : ℝ, (s₀ : ℝ) ≤ s → s ≤ t → X s.toNNReal ω ∈ U := fun s h1 h2 =>
    hXU _ (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans h1)]; exact h1)
      (Real.toNNReal_le_iff_le_coe.2 h2)
  have e1 : ∫ s in (s₀ : ℝ)..t, fderiv ℝ (fun x => ℓ (φ x)) (X s.toNNReal ω) (D s.toNNReal ω) =
      ∫ s in (s₀ : ℝ)..t, ℓ (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω)) :=
    intervalIntegral_congr_Icc hst fun s h1 h2 => by
      rw [fderiv_clm_comp hU hφ ℓ (hmem s h1 h2)]
      rfl
  have e2 : ∫ s in (s₀ : ℝ)..t, ∑ i, fderiv ℝ (fderiv ℝ fun x => ℓ (φ x)) (X s.toNNReal ω) (σ i s.toNNReal ω)
      (σ i s.toNNReal ω) = ∫ s in (s₀ : ℝ)..t, ℓ (∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω)
        (σ i s.toNNReal ω)) :=
    intervalIntegral_congr_Icc hst fun s h1 h2 => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => fderiv2_clm_comp hU hφ ℓ (hmem s h1 h2) _ _
  have e3 : ∫ s in (s₀ : ℝ)..t, ℓ (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω) (σ i s.toNNReal ω)) =
      (∫ s in (s₀ : ℝ)..t, ℓ (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω))) +
        (1 / 2) * ∫ s in (s₀ : ℝ)..t, ℓ (∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω)
          (σ i s.toNNReal ω)) := by
    simp only [map_add, map_smul, smul_eq_mul]
    have j1 : IntervalIntegrable (fun s : ℝ => ℓ (fderiv ℝ φ (X s.toNNReal ω) (D s.toNNReal ω))) volume s₀ t :=
      ⟨ℓ.integrable_comp hi1.1, ℓ.integrable_comp hi1.2⟩
    have j2 : IntervalIntegrable (fun s : ℝ => ℓ (∑ i, fderiv ℝ (fderiv ℝ φ) (X s.toNNReal ω) (σ i s.toNNReal ω)
        (σ i s.toNNReal ω))) volume s₀ t := ⟨ℓ.integrable_comp hi2.1, ℓ.integrable_comp hi2.2⟩
    rw [intervalIntegral.integral_add j1 (j2.const_mul _), intervalIntegral.integral_const_mul]
  rw [e3]
  simp only [Delta] at hΔ
  rw [e1, e2] at hΔ
  linarith

end Coord

/-- **Itô's formula**, from the existence and calculus of the Itô integral. -/
theorem main (hIE : QD.ItoIntegralExists.Stmt) : QD.ItoFormula.Stmt := by
  intro Ω mΩ P ℱ κ _ W hW E _ _ _ F _ _ _ U φ hU hφ s₀ τ hτ X σ N D hX hN hD hrep
  have _ : IsProbabilityMeasure P := hW.1
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  -- the integrand of `φ(X)`
  let Bφ : κ → ℝ≥0 → Ω → F := fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
    (fun ω' => fderiv ℝ φ (X s ω') (σ i s ω')) ω
  have hσprog : ∀ i, IsStronglyProgressive ℱ (σ i) := fun i =>
    isStronglyProgressive_of_coord bE fun j => (hN (bE.coord j)).1 i
  have hprog : ∀ i, IsStronglyProgressive ℱ (Bφ i) := fun i =>
    isStronglyProgressive_indicator (isStronglyProgressive_fderiv_apply φ hX (hσprog i)) s₀ hτ
  -- the path of `X` is continuous and in `U` on `[s₀, τ]`
  have hrep' : ∀ᵐ ω ∂P, ∀ u ∈ tset s₀ (τ ω),
      X u ω = X s₀ ω + (N u ω - N s₀ ω) + (∫ s in (s₀ : ℝ)..u, D s.toNNReal ω) ∧ X u ω ∈ U := by
    filter_upwards [hrep] with ω hω u hu
    exact hω u hu.1 hu.2
  have hXc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (tset s₀ (τ ω)) ∧ ∀ v ∈ tset s₀ (τ ω), X v ω ∈ U := by
    filter_upwards [QD.Lib.Ito.ae_continuous_of_isItoIntegral hN, hD, hrep'] with ω hNc hDω hω
    exact ⟨continuousOn_of_rep (Df := fun s => D s ω) hNc hDω fun u hu => (hω u hu).1,
      fun v hv => (hω v hv).2⟩
  have hsq : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => ‖Bφ i s.toNNReal ω‖ ^ 2) volume 0 t := by
    filter_upwards [hXc, ae_all_iff.2 fun j => (hN (bE.coord j)).2.1] with ω hω hσω i T
    exact intervalIntegrable_sq_integrand bE (continuousOn_fderiv_of_open hU hφ) i (hprog i) hω.1 hω.2
      (fun j T' => hσω j i T') T
  obtain ⟨Nφ, hNφ⟩ := (hIE Ω mΩ P ℱ κ W hW F).1 Bφ hprog hsq
  refine ⟨Nφ, hNφ, ?_⟩
  have h0 : ∀ᵐ ω ∂P, Nφ s₀ ω = 0 := ae_eq_zero_at_start hIE hW hNφ fun i s ω hs =>
    indicator_of_notMem (show ω ∉ {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from fun h => absurd h.1 (not_le.2 hs)) _
  -- the real formula for each coordinate of `φ`
  have hS : ∀ l, Setting P ℱ W bE U (fun x => (LinearMap.toContinuousLinearMap (bF.coord l)) (φ x)) s₀ τ X N D σ
      (bOf bE (LinearMap.toContinuousLinearMap (bF.coord l)).toLinearMap σ Bφ)
      (MOf bE (LinearMap.toContinuousLinearMap (bF.coord l)).toLinearMap N Nφ) := fun l =>
    { hU := hU
      hψ := (LinearMap.toContinuousLinearMap (bF.coord l)).contDiff.comp_contDiffOn hφ
      hτ := hτ
      hX := hX
      hJ := jointIto_of hIE hW bE _ hN hNφ
      hb := fun _ _ _ _ => rfl
      hM := fun _ _ _ => rfl
      hbJ := by
        filter_upwards [hXc] with ω hω i s h1 h2
        change (LinearMap.toContinuousLinearMap (bF.coord l)) (Bφ i s ω) = _
        rw [fderiv_clm_comp hU hφ _ (hω.2 s ⟨h1, h2⟩)]
        simp only [Bφ]
        rw [indicator_of_mem (show ω ∈ {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from ⟨h1, h2⟩)]
        rfl
      hD := hD
      hrep := hrep' }
  have hform := ae_all_iff.2 fun l => (hS l).ae_formula
  have hBrk : ∀ᵐ ω ∂P, BrkPath (bOf bE (0 : F →ₗ[ℝ] ℝ) σ Bφ) ω := (jointIto_of hIE hW bE 0 hN hNφ).ae_brk_eq
  filter_upwards [hform, h0, hXc, hD, hBrk] with ω hω hω0 hXω hDω hBω t hst htτ
  have hσω : ∀ i j j', IntervalIntegrable (fun s : ℝ => bE.coord j (σ i s.toNNReal ω) *
      bE.coord j' (σ i s.toNNReal ω)) volume s₀ t := fun i j j' =>
    hBω.intervalIntegrable (some j) (some j') i s₀ t
  have hIcc : ∀ u ∈ Icc s₀ t, u ∈ tset s₀ (τ ω) := fun u hu =>
    ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans htτ⟩
  have hx : ContinuousOn (fun u => X u ω) (Icc s₀ t) := hXω.1.mono fun u hu => hIcc u hu
  have hxU : ∀ u ∈ Icc s₀ t, X u ω ∈ U := fun u hu => hXω.2 u (hIcc u hu)
  obtain ⟨hi1, hi2⟩ := integrable_drift bE hU hφ (x := fun u => X u ω) hst hx hxU
    (Df := fun u => D u ω) (hDω t) (σf := fun i u => σ i u ω) hσω
  simp only [QD.timeIntegral]
  refine vector_of_coord bF (IntervalIntegrable.add hi1 (IntervalIntegrable.smul hi2 (1 / 2 : ℝ))) fun l => ?_
  have hl := coord_identity hU hφ (LinearMap.toContinuousLinearMap (bF.coord l)) hst
    (fun u h1 h2 => hxU u ⟨h1, h2⟩) hi1 hi2 (hω l t hst htτ)
  simp only [MOf, Option.elim, ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', hω0, map_zero,
    sub_zero] at hl
  exact hl

end QD.ItoFormula
