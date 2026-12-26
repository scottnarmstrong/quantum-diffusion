module

public import QD.Proofs.M6Moment.NearPoint
public import QD.Proofs.M6Moment.Smooth
public import QD.Proofs.M6Moment.FarPoint
public import QD.Lib.BlockRunNear
public import QD.Lib.BlockRunScalar

/-!
# Lemma 10.9: the near interval

From the end `T_f` of the far interval, the Schatten norm Itô inequality (6.23) (exponent eight, Lemma 6.7 (iii))
gives `Y_t ≤ Y_{T_f} + M^{-1/8} N_t + ∫ M^{-1/8}(DF(Z)D + bound)`. The drift is bounded at each near time by
`near_point_drift` and integrated with (10.37) (at most `C_mom f_t/8`); outside the event that the scaled martingale (which
starts at zero and moves only after `T_f`) reaches `C_mom c_q/(4(1 + ℓ))`, whose probability `scalar_maximal` bounds with the
bracket density `near_point_noise`, `Y_t < C_mom f_t/2` if `Y_{T_f} ≤ C_mom f_{T_f}/16` (`near_run`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {M : ℕ}

/-- `Y = M^{-1/8} F(Z)`. -/
lemma normMoment_eq (Z : Fin M → Fin M → ℂ) :
    normMoment Z = (M : ℝ) ^ (-(1 / 8 : ℝ)) * QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 Z := by
  have e : (2 * ((8 : ℕ) : ℝ)) = 16 := by norm_num
  simp only [normMoment, QD.M2Schatten.sqSchatten, e]

/-- A density cut off before `T_f`: its time integral is the integral from `T_f`. -/
lemma cut_time_integral {g : ℝ → ℝ} {Tf T : ℝ≥0} (hTfT : Tf ≤ T) (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntervalIntegrable (fun r : ℝ => (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) r.toNNReal) volume ((0 : ℝ≥0) : ℝ) T ∧
      timeIntegral (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) 0 T = ∫ s in (Tf : ℝ)..T, g s := by
  set G : ℝ → ℝ := Set.indicator (Set.Ici (Tf : ℝ)) g with hG
  have heq : Set.EqOn (fun r : ℝ => (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) r.toNNReal) G (Set.uIcc 0 T) := by
    intro r hr
    rw [Set.uIcc_of_le T.coe_nonneg] at hr
    have hc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
    by_cases h : (Tf : ℝ) ≤ r
    · have h' : Tf ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, hc]; exact h
      simp only [h', ↓reduceIte, hc, hG, Set.indicator_of_mem (Set.mem_Ici.2 h)]
    · have h' : ¬ Tf ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, hc]; exact h
      simp only [h', ↓reduceIte, hG, Set.indicator_of_notMem (fun hm => h (Set.mem_Ici.1 hm))]
  have hGi : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).2
      ((hg.integrableOn_Icc).indicator measurableSet_Ici)
  have hsub1 : Set.uIcc (0 : ℝ) Tf ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨Tf.coe_nonneg, NNReal.coe_le_coe.2 hTfT⟩))
  have hsub2 : Set.uIcc (Tf : ℝ) T ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨Tf.coe_nonneg, NNReal.coe_le_coe.2 hTfT⟩)) Set.right_mem_uIcc
  have h1 := hGi.mono_set hsub1
  have h2 := hGi.mono_set hsub2
  refine ⟨?_, ?_⟩
  · rw [NNReal.coe_zero]
    exact hGi.congr fun r hr => (heq (Set.uIoc_subset_uIcc hr)).symm
  · unfold timeIntegral
    rw [NNReal.coe_zero, intervalIntegral.integral_congr heq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hz : ∫ s in (0 : ℝ)..Tf, G s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      filter_upwards [(Set.countable_singleton (Tf : ℝ)).ae_notMem volume] with r hr hmem
      rw [Set.uIoc_of_le Tf.coe_nonneg] at hmem
      have hlt : r < Tf := lt_of_le_of_ne hmem.2 hr
      exact Set.indicator_of_notMem (fun hm => (not_le.2 hlt) (Set.mem_Ici.1 hm)) _
    rw [hz, zero_add]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hTfT)] at hr
    exact Set.indicator_of_mem (Set.mem_Ici.2 hr.1) _

/-- The profile and the length are continuous where the base is positive. -/
lemma continuousOn_profAt_mul {Cpr q η : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) {T : ℝ} (hT : 0 < 1 - T + η)
    (k : ℝ) : ContinuousOn (fun s => k * (profAt Cpr q η x y s * heightLength (1 - s) η)) (Set.Icc 0 T) := by
  intro s hs
  have hb : 0 < 1 - s + η := by linarith [hs.2]
  exact (continuousAt_const.mul ((contDiffAt_profAt x y hCq hb).continuousAt.mul
    (contDiffAt_heightLength hb).continuousAt)).continuousWithinAt

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The near interval.** -/
theorem near_run (hMax : QD.M6MaximumClaim.Stmt) (hW : IsBrownianFamily P ℱ W) (hM : 0 < M)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {CS : ℝ}
    (h3 : ∀ (s₀ : ℝ≥0) (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ →
      ∀ (Z N DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ)) (B : κ → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ),
      IsStronglyProgressive ℱ Z → IsItoIntegral P ℱ W (fun i t ω => (B i t ω : Fin M → Fin M → ℂ)) N →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        Z t ω = Z s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => DZ s ω) s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => CS * ((8 : ℕ) : ℝ) *
        max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i s.toNNReal ω)ᴴ * B i s.toNNReal ω))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i s.toNNReal ω * (B i s.toNNReal ω)ᴴ))) volume s₀ t) ∧
      ∃ NF : ℝ≥0 → Ω → ℝ,
        IsItoIntegral P ℱ W
          (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
            (fun ω' => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) (Z s ω')
              (B i s ω' : Fin M → Fin M → ℂ)) ω) NF ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
          IntervalIntegrable (fun s : ℝ => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)
            (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t ∧
          QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 (Z t ω) ≤
            QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 (Z s₀ ω) + NF t ω +
            timeIntegral (fun s => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) (Z s ω) (DZ s ω) +
              CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i s ω)ᴴ * B i s ω))
                (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i s ω * (B i s ω)ᴴ))) s₀ t)
    {Cm Cpr q η CB A Wn cq CqN ℓ : ℝ} {x y : Fin 3 → ℤ}
    (hCS : 0 ≤ CS) (hCm : 0 < Cm) (hCq : 0 < Cpr * q) (hq : 0 ≤ q) (hA : 0 ≤ A) (hCB : 0 ≤ CB) (hWn : 0 < Wn)
    (hcq : 0 < cq) (hℓ : 0 ≤ ℓ)
    {Z NZ DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ)} {BZ : κ → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ}
    (hZ : IsStronglyProgressive ℱ Z) (hNZ : IsItoIntegral P ℱ W (fun i t ω => (BZ i t ω : Fin M → Fin M → ℂ)) NZ)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume ((0 : ℝ≥0) : ℝ) t)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {T Tf : ℝ≥0} (hρT : ∀ ω, ρ ω ≤ T)
    (hT : 0 < 1 - (T : ℝ) + η) (hTfT : Tf ≤ T)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t)
    (hpt : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → Tf ≤ s →
      normMoment (Z s ω) ≤ Cm * profAt Cpr q η x y s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤ Wn * heightLength (1 - s) η) ∧
      (Tf < s →
        ‖Matrix.of (DZ s ω)‖ ≤ A * heightLength (1 - s) η ^ (3 / 2 : ℝ) ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω) ≤
          CB * Cm ^ (3 / 4 : ℝ) * heightLength (1 - s) η ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ) ≤
          CB * Cm ^ (3 / 4 : ℝ) * heightLength (1 - s) η))
    (hnear : ∀ s : ℝ, (Tf : ℝ) < s → s ≤ T →
      cq / (1 + ℓ) ≤ profAt Cpr q η x y s ∧ profAt Cpr q η x y s ≤ 1 / (1 + ℓ))
    {N : Set ℝ} (hNm : MeasurableSet N) (hsub : Set.Ioc (Tf : ℝ) T ⊆ N)
    (hFi : IntegrableOn (fun s => heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s)) N)
    (hFb : ∫ s in N, (heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s)) ≤ CqN)
    (hF0 : ∀ s ∈ N, 0 ≤ heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s))
    (hsmall : (2 * √Cm * A + 8 * CS * CB * Cm ^ (3 / 4 : ℝ)) / cq * CqN ≤ Cm / 8) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (2 * Real.exp (-((Cm * cq / (4 * (1 + ℓ))) ^ 2 /
        (4 * Cm * Wn * CqN / (1 + ℓ) ^ 2)) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → Tf < t →
        normMoment (Z Tf ω) ≤ Cm * profAt Cpr q η x y Tf / 16 →
        normMoment (Z t ω) < Cm * profAt Cpr q η x y t / 2 := by
  set k : ℝ := (M : ℝ) ^ (-(1 / 8 : ℝ)) with hk
  have hk0 : 0 ≤ k := Real.rpow_nonneg (Nat.cast_nonneg M) _
  set F := QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 with hFdef
  set Fn : ℝ → ℝ := fun s => heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s) with hFn
  have hbase : ∀ s : ℝ, s ≤ T → 0 < 1 - s + η := fun s hs => by linarith
  have hℓ1 : 0 < 1 + ℓ := by linarith
  -- the Itô inequality from `T_f`
  have hD' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume Tf t := by
    filter_upwards [hD] with ω hω t
    exact (hω Tf).symm.trans (hω t)
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tf ≤ t → (t : WithTop ℝ≥0) ≤ ρ ω →
      Z t ω = Z Tf ω + (NZ t ω - NZ Tf ω) + timeIntegral (fun s => DZ s ω) Tf t := by
    filter_upwards [hdec, hD] with ω hω hi t h1 h2
    have hTfρ : (Tf : WithTop ℝ≥0) ≤ ρ ω := (WithTop.coe_le_coe.2 h1).trans h2
    rw [hω t h2, hω Tf hTfρ]
    unfold timeIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi Tf) ((hi Tf).symm.trans (hi t))]
    abel
  obtain ⟨hbi, NF, hNF, hineq⟩ := h3 Tf ρ hρ Z NZ DZ BZ hZ hNZ hD' hdec'
  have hNF0 : ∀ᵐ ω ∂P, NF 0 ω = 0 := by
    have h := (hNF LinearMap.id).2.2.2.1
    simpa using h
  have hN' := QD.Lib.Ito.isItoIntegral_linearMap hNF (k • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  -- the bracket density
  set g : ℝ → ℝ := fun s => 4 * Cm * Wn * (profAt Cpr q η x y s * heightLength (1 - s) η) with hg
  have hgc : ContinuousOn g (Set.Icc 0 T) := continuousOn_profAt_mul x y hCq hT _
  obtain ⟨hai, haeq⟩ := cut_time_integral hTfT hgc
  set v : ℝ := Cm * cq / (4 * (1 + ℓ)) with hv
  have hv0 : 0 < v := by positivity
  set E : Set Ω := {ω | Tf < T ∧ ∃ s ∈ Set.Icc 0 T, v ≤ |(k • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (NF s ω) -
    (k • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (NF 0 ω)|} with hE
  refine ⟨E, ?_, ?_⟩
  · by_cases hTT : Tf < T
    swap
    · have e : E = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hTT hω.1
      rw [e, measure_empty]
      exact zero_le
    have hTT' : (Tf : ℝ) < T := NNReal.coe_lt_coe.2 hTT
    have hfpos : ∀ s : ℝ, s ≤ T → 0 < profAt Cpr q η x y s := fun s hs => profAt_pos x y hCq (hbase s hs)
    have hhpos : ∀ s : ℝ, s ≤ T → 0 < heightLength (1 - s) η := fun s hs => heightLength_pos' (hbase s hs)
    have hgi : IntervalIntegrable g volume Tf T :=
      (hgc.mono (Set.Icc_subset_Icc_left Tf.coe_nonneg)).intervalIntegrable_of_Icc hTT'.le
    have hpos : 0 < timeIntegral (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) 0 T := by
      rw [haeq]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hgi (fun s hs => ?_) hTT'
      have := hfpos s hs.2.le
      have := hhpos s hs.2.le
      simp only [hg]
      positivity
    have hFint : IntervalIntegrable Fn volume Tf T := intervalIntegrable_of_near hTT'.le hsub hFi
    have hbound : timeIntegral (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) 0 T ≤ 4 * Cm * Wn * CqN / (1 + ℓ) ^ 2 := by
      rw [haeq]
      have h1 : ∫ s in (Tf : ℝ)..T, g s ≤ ∫ s in (Tf : ℝ)..T, 4 * Cm * Wn / (1 + ℓ) ^ 2 * Fn s := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hTT'.le hgi (hFint.const_mul _) fun s hs => ?_
        obtain ⟨-, hf1⟩ := hnear s hs.1 hs.2.le
        have hf := hfpos s hs.2.le
        have hh := hhpos s hs.2.le
        have hsq : profAt Cpr q η x y s ^ 2 ≤ 1 / (1 + ℓ) ^ 2 := by
          rw [one_div, ← inv_pow, ← one_div]
          exact pow_le_pow_left₀ hf.le hf1 2
        have hextra : 0 ≤ heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s) :=
          div_nonneg (Real.rpow_nonneg hh.le _) (Real.sqrt_nonneg _)
        have e : profAt Cpr q η x y s * heightLength (1 - s) η =
            profAt Cpr q η x y s ^ 2 * (heightLength (1 - s) η / profAt Cpr q η x y s) := by
          field_simp
        simp only [hg, hFn]
        rw [e]
        have h4 : profAt Cpr q η x y s ^ 2 * (heightLength (1 - s) η / profAt Cpr q η x y s) ≤
            1 / (1 + ℓ) ^ 2 * (heightLength (1 - s) η / profAt Cpr q η x y s +
              heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s)) :=
          mul_le_mul hsq (le_add_of_nonneg_right hextra) (div_nonneg hh.le hf.le) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * Cm * Wn by positivity)
        refine h5.trans_eq ?_
        ring
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul]
      have h2 := intervalIntegral_le_near hTT'.le hsub hNm hFi hF0
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hFb) (show 0 ≤ 4 * Cm * Wn / (1 + ℓ) ^ 2 by positivity)
      refine h3.trans_eq ?_
      ring
    have hba : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → s ≤ T → ∑ i, ((k • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        ({ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'}.indicator
          (fun ω' => fderiv ℝ F (Z s ω') (BZ i s ω' : Fin M → Fin M → ℂ)) ω)) ^ 2 ≤
            (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) s := by
      filter_upwards [hpt] with ω hω s _ hs
      have hsT : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 hs
      by_cases hl : Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω
      · have hmem : ω ∈ {ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'} := hl
        simp only [Set.indicator_of_mem hmem, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        simp only [hl.1, ↓reduceIte]
        obtain ⟨hmom, hsc, -⟩ := hω s hl.2 hl.1
        have hV0 : 0 ≤ Wn * heightLength (1 - s) η := mul_nonneg hWn.le (hhpos s hsT).le
        refine (near_point_noise (B := fun i => BZ i s ω) hM (hF1 (Z s ω)) hmom hV0 hsc).trans_eq ?_
        simp only [hg]
        ring
      · have hnot : ω ∉ {ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'} := hl
        simp only [Set.indicator_of_notMem hnot, map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]
        split_ifs
        · have := hfpos s hsT
          have := hhpos s hsT
          simp only [hg]
          positivity
        · exact le_rfl
    have h1 := scalar_maximal hMax hW hN' zero_le hai hpos hba hv0
    refine (measure_mono fun ω hω => hω.2).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h2 : v ^ 2 / (4 * Cm * Wn * CqN / (1 + ℓ) ^ 2) ≤
        v ^ 2 / timeIntegral (fun s : ℝ≥0 => if Tf ≤ s then g s else 0) 0 T :=
      div_le_div_of_nonneg_left (sq_nonneg _) hpos hbound
    linarith
  · filter_upwards [hineq, hNF0, hpt, hbi] with ω hω hN0 hpω hbω hEω t ht htf h0
    have htT : t ≤ T := WithTop.coe_le_coe.1 (ht.trans (hρT ω))
    have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 htT
    have htf' : (Tf : ℝ) < t := NNReal.coe_lt_coe.2 htf
    obtain ⟨hint, hle⟩ := hω t htf.le ht
    have hft := profAt_pos x y hCq (η := η) (t := t) (hbase t htT')
    obtain ⟨hcqt, -⟩ := hnear t htf' htT'
    -- the noise
    have hnoise : k * NF t ω < v := by
      by_contra hc'
      refine hEω ⟨lt_of_lt_of_le htf htT, t, ⟨zero_le, htT⟩, ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hN0, mul_zero, sub_zero]
      exact (not_lt.1 hc').trans (le_abs_self _)
    -- the drift
    have hdr : k * timeIntegral (fun s => fderiv ℝ F (Z s ω) (DZ s ω) +
        CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ))) Tf t ≤
        (2 * √Cm * A + 8 * CS * CB * Cm ^ (3 / 4 : ℝ)) / cq * profAt Cpr q η x y t * CqN := by
      unfold timeIntegral
      rw [← intervalIntegral.integral_const_mul]
      have hFt : IntervalIntegrable Fn volume Tf t :=
        intervalIntegrable_of_near htf'.le ((Set.Ioc_subset_Ioc_right htT').trans hsub) hFi
      have h1 := intervalIntegral.integral_mono_on_of_le_Ioo htf'.le ((hint.add (hbω t)).const_mul k)
        (hFt.const_mul ((2 * √Cm * A + 8 * CS * CB * Cm ^ (3 / 4 : ℝ)) / cq * profAt Cpr q η x y t))
        fun r hr => by
          have hr0 : 0 ≤ r := Tf.coe_nonneg.trans hr.1.le
          have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
          have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2.le
          have hrf : Tf < r.toNNReal := by rw [← NNReal.coe_lt_coe, hrc]; exact hr.1
          have hrT : r ≤ T := hr.2.le.trans htT'
          obtain ⟨hmom, -, hfb⟩ := hpω r.toNNReal ((WithTop.coe_le_coe.2 hrt).trans ht) hrf.le
          obtain ⟨hdz, hx, hy⟩ := hfb hrf
          obtain ⟨-, hfr⟩ := hnear r hr.1 hrT
          have hfr0 := profAt_pos x y hCq (η := η) (t := r) (hbase r hrT)
          have hcf : cq * profAt Cpr q η x y r ≤ profAt Cpr q η x y t := by
            refine le_trans ?_ hcqt
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hfr hcq.le
          rw [hrc] at hmom hdz hx hy
          have h2 := near_point_drift (B := fun i => BZ i r.toNNReal ω) (DZ := Matrix.of (DZ r.toNNReal ω)) hM
            (hF1 (Z r.toNNReal ω)) hCm hfr0 hA hCS hCB (heightLength_pos' (hbase r hrT)).le hmom hdz hx hy hcq hcf
          refine h2.trans_eq ?_
          simp only [hFn]
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul]
      have h2 := intervalIntegral_le_near htf'.le ((Set.Ioc_subset_Ioc_right htT').trans hsub) hNm hFi hF0
      refine mul_le_mul_of_nonneg_left (h2.trans hFb) ?_
      exact mul_nonneg (div_nonneg (by positivity) hcq.le) hft.le
    -- the start of the near interval
    have hmono : profAt Cpr q η x y Tf ≤ profAt Cpr q η x y t :=
      sqProfile_mono x y hCq hq (heightLength_pos' (hbase Tf (NNReal.coe_le_coe.2 hTfT)))
        (QD.Lib.DoublingScales.heightLength_le htf'.le (hbase t htT'))
    have hsum : normMoment (Z t ω) ≤ normMoment (Z Tf ω) + k * NF t ω + k * timeIntegral (fun s =>
        fderiv ℝ F (Z s ω) (DZ s ω) + CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ))) Tf t := by
      have e1 := normMoment_eq (Z t ω)
      have e2 := normMoment_eq (Z Tf ω)
      rw [← hk, ← hFdef] at e1 e2
      have := mul_le_mul_of_nonneg_left hle hk0
      rw [e1, e2]
      linarith
    have hv' : v ≤ Cm * profAt Cpr q η x y t / 4 := by
      rw [hv]
      have := mul_le_mul_of_nonneg_left hcqt hCm.le
      rw [show Cm * (cq / (1 + ℓ)) = Cm * cq / (1 + ℓ) by ring] at this
      rw [show Cm * cq / (4 * (1 + ℓ)) = Cm * cq / (1 + ℓ) / 4 by rw [div_div, mul_comm (1 + ℓ) 4]]
      linarith
    have hdr' : (2 * √Cm * A + 8 * CS * CB * Cm ^ (3 / 4 : ℝ)) / cq * profAt Cpr q η x y t * CqN ≤
        Cm / 8 * profAt Cpr q η x y t := by
      have := mul_le_mul_of_nonneg_right hsmall hft.le
      linarith
    have h16 : Cm * profAt Cpr q η x y Tf / 16 ≤ Cm * profAt Cpr q η x y t / 16 := by
      have := mul_le_mul_of_nonneg_left hmono hCm.le
      linarith
    have hpos : 0 < Cm * profAt Cpr q η x y t := mul_pos hCm hft
    have hall := hsum.trans_lt (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h0 hnoise) hdr)
    linarith

end QD.M6Moment
