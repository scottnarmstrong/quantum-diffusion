module

public import QD.Lib.CoordSymmetry
public import QD.Lib.SiteFacts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 14.22, Step 1: the probabilistic reduction to Lemma 14.13

proof of Lemma 14.22: the difference `Δf`, built from the positive branches, is a function of the coordinates. It is
set to zero outside the good set `B ∩ σ⁻¹B` (`σ` conjugates the input), has both sums zero and norm at most `μ`; conjugation
invariance of the Gaussian law makes its mean transpose-symmetric, the deterministic tails localize the mean, and the changes
under independent replacement are localized. Lemma 14.13 then bounds `‖Δf‖_Φ` on the event.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.CoordLaw QD.Lib.CoordSymmetry
open scoped Matrix NNReal ENNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of Lemma 14.13 for one cube, one partition into groups and one set of constants. -/
def RelativeAt {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (w : Ω → CubeDirection Λ M → ℝ) (Φ : Matrix Λ Λ ℂ)
    (Pgrp : Finpartition Λ) (n : ℕ) (R r Cμ Cl c₁₀₀ C D' Dout : ℝ) : Prop :=
  ∀ (Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (μ : ℝ), 0 ≤ μ → μ ≤ Cμ →
    (∀ x y, Measurable fun v => Y v x y) →
    (∀ v, Y v *ᵥ (fun _ => 1) = 0 ∧ (Y v)ᵀ *ᵥ (fun _ => 1) = 0 ∧ matOpNorm (Y v) ≤ μ) →
    (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, IsLocalizedWithin (enlargeSites Λ Q r)
        (Cl * (n : ℝ) ^ (-100 : ℝ)) (Y (w ωω.1) - Y (replaceCoords Q (w ωω.1) (w ωω.2)))} ≤
      ENNReal.ofReal (Cl * (n : ℝ) ^ (c₁₀₀ - D')) →
    let EY : Matrix Λ Λ ℂ := Matrix.of fun x y => ∫ ω, Y (w ω) x y ∂P
    let Good1 : Ω → Prop := fun ω =>
      relNorm Φ (Y (w ω) - EY) ≤ ENNReal.ofReal (C * μ + (n : ℝ) ^ (-10 : ℝ))
    P {ω | ¬ Good1 ω} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) ∧
    (EYᵀ = EY → (∀ x y : Λ, R < supDist x.1 y.1 → ‖EY x y‖ ≤ (n : ℝ) ^ (-100 : ℝ)) →
      P {ω | ¬ (Good1 ω ∧
          relNorm Φ (Y (w ω)) ≤ ENNReal.ofReal (C * μ + 2 * (n : ℝ) ^ (-10 : ℝ)))} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-Dout)))

/-- The properties of the difference on the good set of coordinates. -/
structure GoodDiff (B : Set (CubeDirection Λ M → ℝ)) (Δf : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ) (n : ℕ) (R μ : ℝ) :
    Prop where
  meas : MeasurableSet B
  measΔ : ∀ x y, Measurable fun v => Δf v x y
  zero : ∀ v ∈ B, Δf v *ᵥ (fun _ => 1) = 0 ∧ (Δf v)ᵀ *ᵥ (fun _ => 1) = 0
  norm : ∀ v ∈ B, matOpNorm (Δf v) ≤ μ
  tail : ∀ v ∈ B, ∀ x y : Λ, R < supDist x.1 y.1 → ‖Δf v x y‖ ≤ (n : ℝ) ^ (-100 : ℝ)
  conj : ∀ v ∈ B, sigma v ∈ B → Δf (sigma v) = (Δf v)ᵀ

/-- The number of parts of a partition of a cube of side `n` is at most `n³`. -/
lemma card_parts_le_cube {n : ℕ} (hΛ : IsCubeOfSide Λ n) (Pgrp : Finpartition Λ) : Pgrp.parts.card ≤ n ^ 3 :=
  Pgrp.card_parts_le_card.trans_eq ((Fintype.card_coe Λ).symm.trans (QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ))

/-- **Step 1.** The difference is bounded in the relative norm on every event on which the input and its conjugate are good. -/
theorem step1 {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → CubeDirection Λ M → ℝ} {t : ℝ≥0} (hw : Measurable w) (hmap : P.map w = coordLaw Λ M t)
    {Φ : Matrix Λ Λ ℂ} {Pgrp : Finpartition Λ} {n : ℕ} (hn : 1 ≤ n) (hΛ : IsCubeOfSide Λ n)
    {R r Cμ c₁₀₀ C D' Dout μ : ℝ} (hRel : RelativeAt P w Φ Pgrp n R r Cμ 7 c₁₀₀ C D' Dout)
    {B : Set (CubeDirection Λ M → ℝ)} {Δf : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ} (hG : GoodDiff B Δf n R μ)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ Cμ) (hc : 3 ≤ c₁₀₀)
    (Ev : Set Ω) (hEv : ∀ ω ∈ Ev, w ω ∈ B ∧ sigma (w ω) ∈ B) (hPEv : P Evᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')))
    (hloc : (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, w ωω.1 ∈ B → replaceCoords Q (w ωω.1) (w ωω.2) ∈ B →
        IsLocalizedWithin (enlargeSites Λ Q r) (7 * (n : ℝ) ^ (-100 : ℝ))
          (Δf (w ωω.1) - Δf (replaceCoords Q (w ωω.1) (w ωω.2)))} ≤
      ENNReal.ofReal (4 * (n : ℝ) ^ (c₁₀₀ - D'))) :
    P {ω | ω ∈ Ev ∧ ¬ relNorm Φ (Δf (w ω)) ≤ ENNReal.ofReal (C * μ + 2 * (n : ℝ) ^ (-10 : ℝ))} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  classical
  set ν := coordLaw Λ M t with hν
  set Bs : Set (CubeDirection Λ M → ℝ) := B ∩ sigma ⁻¹' B with hBs
  have hσ : Measurable (sigma (Λ := Λ) (M := M)) := (measurePreserving_sigma t).measurable
  have hBsm : MeasurableSet Bs := hG.meas.inter (hσ hG.meas)
  set Y : (CubeDirection Λ M → ℝ) → Matrix Λ Λ ℂ := fun v => if v ∈ Bs then Δf v else 0 with hY
  have hYB : ∀ v ∈ Bs, Y v = Δf v := fun v hv => ite_eq_left hv
  have hYm : ∀ x y, Measurable fun v => Y v x y := fun x y => by
    have e : (fun v => Y v x y) = fun v => if v ∈ Bs then Δf v x y else 0 := by
      funext v
      simp only [hY]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hBsm (hG.measΔ x y) measurable_const
  have hYb : ∀ v, Y v *ᵥ (fun _ => 1) = 0 ∧ (Y v)ᵀ *ᵥ (fun _ => 1) = 0 ∧ matOpNorm (Y v) ≤ μ := fun v => by
    by_cases hv : v ∈ Bs
    · rw [hYB v hv]
      exact ⟨(hG.zero v hv.1).1, (hG.zero v hv.1).2, hG.norm v hv.1⟩
    · have e : Y v = 0 := ite_eq_right hv
      rw [e]
      refine ⟨zero_mulVec _, by rw [transpose_zero]; exact zero_mulVec _, ?_⟩
      rw [matOpNorm, map_zero, norm_zero]
      exact hμ0
  -- the law of the coordinates outside the good set
  set bad := ENNReal.ofReal ((n : ℝ) ^ (-D')) with hbad
  have hbadν : ν Bsᶜ ≤ bad := by
    rw [← hmap, Measure.map_apply hw hBsm.compl]
    have hsub : w ⁻¹' Bsᶜ ⊆ Evᶜ := fun ω h hω => h (hEv ω hω)
    exact (measure_mono hsub).trans hPEv
  have hfst : (P.prod P) {ωω : Ω × Ω | w ωω.1 ∉ Bs} ≤ bad := by
    have e : {ωω : Ω × Ω | w ωω.1 ∉ Bs} = (w ⁻¹' Bsᶜ) ×ˢ Set.univ := by
      ext z
      simp
    rw [e, Measure.prod_prod, measure_univ, mul_one, ← Measure.map_apply hw hBsm.compl, hmap]
    exact hbadν
  have hsnd : (P.prod P) {ωω : Ω × Ω | w ωω.2 ∉ Bs} ≤ bad := by
    have e : {ωω : Ω × Ω | w ωω.2 ∉ Bs} = Set.univ ×ˢ (w ⁻¹' Bsᶜ) := by
      ext z
      simp
    rw [e, Measure.prod_prod, measure_univ, one_mul, ← Measure.map_apply hw hBsm.compl, hmap]
    exact hbadν
  have hrep : ∀ Q : Finset (Fin 3 → ℤ),
      (P.prod P) {ωω : Ω × Ω | replaceCoords Q (w ωω.1) (w ωω.2) ∉ Bs} ≤ bad := fun Q => by
    have hmp : MeasurePreserving (Prod.map w w) (P.prod P) (ν.prod ν) :=
      (show MeasurePreserving w P ν from ⟨hw, hmap⟩).prod ⟨hw, hmap⟩
    have h := (measurePreserving_replaceCoords (Λ := Λ) (M := M) Q t).comp hmp
    exact ((h.measure_preimage hBsm.compl.nullMeasurableSet).le).trans hbadν
  -- localization of the changes of `Y`
  have hlocY : (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, IsLocalizedWithin (enlargeSites Λ Q r)
        (7 * (n : ℝ) ^ (-100 : ℝ)) (Y (w ωω.1) - Y (replaceCoords Q (w ωω.1) (w ωω.2)))} ≤
      ENNReal.ofReal (7 * (n : ℝ) ^ (c₁₀₀ - D')) := by
    set L : Set (Ω × Ω) := {ωω | ¬ ∀ Q ∈ Pgrp.parts, w ωω.1 ∈ B → replaceCoords Q (w ωω.1) (w ωω.2) ∈ B →
        IsLocalizedWithin (enlargeSites Λ Q r) (7 * (n : ℝ) ^ (-100 : ℝ))
          (Δf (w ωω.1) - Δf (replaceCoords Q (w ωω.1) (w ωω.2)))} with hL
    have hsub : {ωω : Ω × Ω | ¬ ∀ Q ∈ Pgrp.parts, IsLocalizedWithin (enlargeSites Λ Q r)
          (7 * (n : ℝ) ^ (-100 : ℝ)) (Y (w ωω.1) - Y (replaceCoords Q (w ωω.1) (w ωω.2)))} ⊆
        L ∪ {ωω | w ωω.1 ∉ Bs} ∪ {ωω | w ωω.2 ∉ Bs} ∪
          ⋃ Q ∈ Pgrp.parts, {ωω | replaceCoords Q (w ωω.1) (w ωω.2) ∉ Bs} := by
      intro z hz
      by_contra h
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h
      obtain ⟨⟨⟨hzL, h1⟩, -⟩, h3⟩ := h
      refine hz fun Q hQ => ?_
      have h1' : w z.1 ∈ Bs := not_not.1 h1
      have h3' : replaceCoords Q (w z.1) (w z.2) ∈ Bs := not_not.1 (h3 Q hQ)
      rw [hYB _ h1', hYB _ h3']
      exact not_not.1 hzL Q hQ h1'.1 h3'.1
    have hU : (P.prod P) (⋃ Q ∈ Pgrp.parts, {ωω : Ω × Ω | replaceCoords Q (w ωω.1) (w ωω.2) ∉ Bs}) ≤
        (n ^ 3 : ℕ) * bad := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ bad fun Q _ => hrep Q).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact card_parts_le_cube hΛ Pgrp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hb1 : (n : ℝ) ^ (-D') ≤ (n : ℝ) ^ (c₁₀₀ - D') := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hb3 : (n : ℝ) ^ 3 * (n : ℝ) ^ (-D') ≤ (n : ℝ) ^ (c₁₀₀ - D') := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    have hb0 : (0 : ℝ) ≤ (n : ℝ) ^ (-D') := by positivity
    have hc0 : (0 : ℝ) ≤ (n : ℝ) ^ (c₁₀₀ - D') := by positivity
    have hU' : ((n ^ 3 : ℕ) : ℝ≥0∞) * bad = ENNReal.ofReal ((n : ℝ) ^ 3 * (n : ℝ) ^ (-D')) := by
      rw [ENNReal.ofReal_mul (by positivity), hbad]
      congr 1
      rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
    calc (P.prod P) _ ≤ (P.prod P) (L ∪ {ωω | w ωω.1 ∉ Bs} ∪ {ωω | w ωω.2 ∉ Bs} ∪
          ⋃ Q ∈ Pgrp.parts, {ωω | replaceCoords Q (w ωω.1) (w ωω.2) ∉ Bs}) := measure_mono hsub
      _ ≤ (P.prod P) L + (P.prod P) {ωω | w ωω.1 ∉ Bs} + (P.prod P) {ωω | w ωω.2 ∉ Bs} +
          (P.prod P) (⋃ Q ∈ Pgrp.parts, {ωω | replaceCoords Q (w ωω.1) (w ωω.2) ∉ Bs}) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
      _ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ (c₁₀₀ - D')) + ENNReal.ofReal ((n : ℝ) ^ (c₁₀₀ - D')) +
          ENNReal.ofReal ((n : ℝ) ^ (c₁₀₀ - D')) + ENNReal.ofReal ((n : ℝ) ^ (c₁₀₀ - D')) := by
        refine add_le_add (add_le_add (add_le_add hloc ?_) ?_) ?_
        · exact hfst.trans (ENNReal.ofReal_le_ofReal hb1)
        · exact hsnd.trans (ENNReal.ofReal_le_ofReal hb1)
        · exact hU.trans (hU'.le.trans (ENNReal.ofReal_le_ofReal hb3))
      _ = ENNReal.ofReal (7 * (n : ℝ) ^ (c₁₀₀ - D')) := by
        rw [← ENNReal.ofReal_add (by positivity) hc0, ← ENNReal.ofReal_add (by positivity) hc0,
          ← ENNReal.ofReal_add (by positivity) hc0]
        congr 1
        ring
  have h := hRel Y μ hμ0 hμ hYm hYb hlocY
  -- the mean is transpose-symmetric and has small tails
  set EY : Matrix Λ Λ ℂ := Matrix.of fun x y => ∫ ω, Y (w ω) x y ∂P with hEY
  have hEYν : ∀ x y, EY x y = ∫ v, Y v x y ∂ν := fun x y => by
    change ∫ ω, Y (w ω) x y ∂P = ∫ v, Y v x y ∂ν
    rw [← hmap, integral_map hw.aemeasurable (hYm x y).aestronglyMeasurable]
  have hBsσ : ∀ v, sigma v ∈ Bs ↔ v ∈ Bs := fun v => by
    simp only [hBs, Set.mem_inter_iff, Set.mem_preimage, sigma_sigma]
    exact and_comm
  have hYσ : ∀ v, Y (sigma v) = (Y v)ᵀ := fun v => by
    by_cases hv : v ∈ Bs
    · rw [hYB v hv, hYB _ ((hBsσ v).2 hv)]
      exact hG.conj v hv.1 hv.2
    · have e : Y v = 0 := ite_eq_right hv
      have e' : Y (sigma v) = 0 := ite_eq_right (mt (hBsσ v).1 hv)
      rw [e, e', transpose_zero]
  have hsym : EYᵀ = EY := by
    ext x y
    rw [transpose_apply, hEYν, hEYν]
    have hmp : MeasurePreserving (sigma (Λ := Λ) (M := M)) ν ν := measurePreserving_sigma t
    conv_rhs => rw [← hmp.map_eq, integral_map hσ.aemeasurable (hYm x y).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    change Y v y x = Y (sigma v) x y
    rw [hYσ, transpose_apply]
  have htail : ∀ x y : Λ, R < supDist x.1 y.1 → ‖EY x y‖ ≤ (n : ℝ) ^ (-100 : ℝ) := fun x y hxy => by
    rw [hEYν]
    refine (norm_integral_le_of_norm_le_const (C := (n : ℝ) ^ (-100 : ℝ))
      (Filter.Eventually.of_forall fun v => ?_)).trans_eq (by simp [hν])
    by_cases hv : v ∈ Bs
    · rw [hYB v hv]
      exact hG.tail v hv.1 x y hxy
    · have e : Y v = 0 := ite_eq_right hv
      rw [e, Matrix.zero_apply, norm_zero]
      positivity
  refine (measure_mono fun ω hω => ?_).trans (h.2 hsym htail)
  rintro ⟨-, h2⟩
  have e : Y (w ω) = Δf (w ω) := hYB _ (hEv ω hω.1)
  rw [e] at h2
  exact hω.2 h2

end QD.M9Realrelative
